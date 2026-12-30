"""Upper coupled members with a small prescribed negative mass.

Each half interval uses unit length, unit positive endpoint mass and
negative mass rho.  Multiply both levels by 4*n*n for the original
normalization with positive mass one.  The limiting laws are local.
The numerical comparisons do not certify the size of that neighborhood.
"""

from dataclasses import dataclass
from math import acosh, cos, cosh, pi, sinh, tanh

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root


@dataclass
class Cell:
    n: int
    a: float
    ratio: bool

    def __post_init__(self):
        self.h = h = self.a / (2 * self.n)
        self.sig = theta = np.array(
            [0 if self.n % 2 else pi / self.n, pi * (self.n - 1) / self.n]
        )
        self.base = t = h * (cosh(2 * h) - np.cos(theta)) / sinh(2 * h)
        self.c = (t[1] / t[0]) ** int(self.ratio)
        self.R = np.cos(theta / 2) / cosh(h)
        self.I = h * np.sin(theta / 2) / sinh(h)
        self.end = np.exp(-0.5j * theta)
        self.b = self.R**2
        self.H = t[1] ** 2 * self.b[1] - self.c * t[0] ** 2 * self.b[0]
        self.L = 2 * h * (t[1] ** 2 - self.c * t[0] ** 2) / sinh(2 * h)
        self.K = (5 - int(self.ratio)) * t[1] ** 2 * self.b[1] * (self.b[0] - self.b[1])

    def atom(self, rho):
        z = rho * tanh(self.h) / self.h
        t = self.base
        B = 1 - rho * self.b - z * t
        lam = 2 * t / (B + np.sqrt(B * B + 4 * z * t))
        mid = self.b / (1 + z * lam) ** 2
        coeff = (
            (lam[1] / lam[0]) ** int(self.ratio)
            * (1 - rho * mid[1])
            / (1 - rho * mid[0])
        )
        result = lam[1] ** 2 * mid[1] - coeff * lam[0] ** 2 * mid[0]
        return lam, result

    def solve(self, rho):
        """Propagate in mass and enforce the two half-arc column matches."""
        h = self.h

        def run(par, details=False):
            lam = par[4:6]
            k = par[-1]

            def ode(_, w):
                Z = w[1:3]
                V = w[3:5]
                b = abs(Z) ** 2
                L = lam * (abs(V) ** 2 + h * h * b)
                H = lam * lam * b
                dx = -rho * (H[1] - k * H[0]) / (L[1] - k * L[0])
                return np.r_[dx, dx * V, (h * h * dx + rho * lam) * Z, b]

            sol = solve_ivp(
                ode,
                (0, 1),
                np.r_[0, par[:2], 1j * par[2:4], 0.0, 0.0],
                method="DOP853",
                rtol=3e-12,
                atol=3e-14,
                dense_output=details,
            )
            assert sol.success
            y = sol.y[:, -1]
            d = y[0].real
            C = cosh(h * (1 - d))
            S = sinh(h * (1 - d)) / h
            val = (C * y[1:3] + S * y[3:5]) * self.end
            deriv = (h * h * S * y[1:3] + C * y[3:5]) * self.end
            den = 1 - rho * y[5:].real
            mismatch = np.r_[
                val.real - 1,
                val.imag,
                deriv.real - lam,
                k - (lam[1] / lam[0]) ** int(self.ratio) * den[1] / den[0],
            ]
            if details:
                assert max(abs(mismatch)) < 5e-11
                assert 0 < d < 1 and min(den) > 0
                return lam, d, sol.sol
            return mismatch

        start = np.r_[self.R, self.I, self.base, self.c]
        ans = root(run, start, tol=1e-11)
        return run(ans.x, True)

    def transfer(self, rho, lam, solution=None):
        """Approximate the distribution by equal, separate point masses.
        Compare the arc energy of both Bloch columns.  This uses no
        derivative of the solutions from the mass-coordinate integration.
        """
        h = self.h

        def free(d):
            v = h * d
            return np.array([[cosh(v), sinh(v) / h], [h * sinh(v), cosh(v)]])

        if solution is None:
            sites = np.zeros(1)
        else:
            t = (np.arange(600) + 0.5) / 600
            x = solution(t)[0].real
            assert x[0] > 0 and x[-1] < 1 and min(np.diff(x)) > 0
            sites = np.r_[-x[::-1], x]
        steps = [free(d) for d in np.diff(np.r_[-1.0, sites, 1.0])]
        errors = []
        for wave, theta in zip(lam, self.sig):
            z = steps[0].copy()
            for T in steps[1:]:
                z[1, :] += 2 * wave * rho / len(sites) * z[0, :]
                z = T @ z
            residual = (z.trace() - 2 * cos(theta)) / (2 * z[0, 1]) - wave
            errors.append(abs(residual) / wave)
        return max(errors)


def critical(n, ratio):
    if ratio and n % 2 == 0:
        raise ValueError("No positive threshold for this pair")
    a = 1 if n % 2 else cos(pi / n)
    b = -cos(pi / n)
    R = ((1 + a) / (1 + b)) ** (1 / (2 - int(ratio)))
    return n * acosh((R * a - b) / (R - 1))


def verify():
    largest = 0
    counts = np.zeros(3, dtype=int)
    worst_width = 0
    worst_extrap = 0
    for n in (3, 4, 5, 6):
        for ratio in (False, True):
            if n % 2 == 0 and ratio:
                cases = [(0.5, 1), (2.0, 1)]
            else:
                a0 = critical(n, ratio)
                delta = 1e-5 * a0
                grad = (Cell(n, a0 + delta, ratio).H - Cell(n, a0 - delta, ratio).H) / (
                    2 * delta
                )
                initial = Cell(n, a0, ratio)
                slope = initial.K / grad
                assert slope < 0
                rho = 1e-5
                cut = brentq(
                    lambda a, n=n, ratio=ratio, rho=rho: Cell(n, a, ratio).atom(rho)[1],
                    a0 * 0.8,
                    a0 * 1.1,
                    xtol=1e-14,
                )
                shift = (cut - a0) / rho
                print("threshold", n, ratio, a0, shift / slope - 1)
                assert abs(shift / slope - 1) < 0.001
                cases = [(0.5, 0), (a0, 2), (a0 + 0.5, 1)]
            for a, kind in cases:
                P = Cell(n, a, ratio)
                if kind == 2:
                    assert abs(P.H) < 1e-12
                errors = []
                for rho in (
                    0.01,
                    0.005,
                    0.0025,
                    0.00125,
                    0.000625,
                    0.0003125,
                    0.00015625,
                ):
                    lam, H = P.atom(rho)
                    if kind == 0:
                        assert H > 0
                        err = P.transfer(rho, lam)
                    else:
                        assert H < 0
                        lam, d, sol = P.solve(rho)
                        err = P.transfer(rho, lam, sol)
                        expected = -rho * P.H / P.L if kind == 1 else rho**2 * P.K / P.L
                        errors.append(d / expected - 1)
                    counts[kind] += 1
                    largest = max(largest, err)
                if errors:
                    print("widths", n, ratio, round(a, 6), kind, np.round(errors, 6))
                    worst_width = max(worst_width, abs(errors[-1]))
                    worst_extrap = max(worst_extrap, abs(2 * errors[-1] - errors[-2]))
                    assert abs(errors[-1]) < 0.03 * abs(errors[0])
    print("Upper member profiles, atoms, intervals, critical", counts)
    print(
        "Largest transfer discrepancy",
        largest,
        "largest final width error",
        worst_width,
    )
    print("Two-scale relative width error", worst_extrap)
    assert largest < 2e-9 and worst_width < 0.03 and worst_extrap < 5e-5


if __name__ == "__main__":
    verify()
