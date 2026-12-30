"""Ratio thresholds under both signs of the coupled boundary condition.

Compare the leading constants with a direct transfer on a symmetric
cell. Retain a contracted negative arc from the singular distribution.
Near the peak put an atom for total variation, or two constant pieces
for higher exponents. Fit their strength to the prescribed mass only. No
eigenvalue is used in the fit. The approximate optimizers in this file
are trials, independently of the perturbations in the proof.
"""

from dataclasses import dataclass
from math import cos, cosh, exp, inf, pi, sin, sinh, sqrt

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import roots_legendre

from angles import Ends, coupled_parameters
from pole import solve
from threshold_cost import angular_cost

X, W = roots_legendre(224)


def quadrature(start, end):
    return (start + end + (end - start) * X) / 2, W * ((end - start) / 2)


def cap():
    q = brentq(lambda t: 2 * t**3 - t**2 - 2 * t - 1, 1.0, 2.0, xtol=1e-14)
    b = (2 * q**3 - 1) ** 0.25
    H = (b + b**-3) / 2
    # In the first integral take v=u^3. In the second take 2H-v=u^3.
    u, wt = quadrature(0, H ** (1 / 3))
    slack = 3 * (wt @ ((1 - u**4) ** 2))
    u, wt = quadrature(1 / b, H ** (1 / 3))
    slack += 3 * (wt @ ((1 - u * (2 * H - u**3)) ** 2))
    assert abs(slack - 2.13452569545) < 1e-10
    return b, H, slack


B_END, H_TOP, SLACK = cap()


def cap_derivative(e):
    """The sup norm profile used as a trial also at finite e.

    At finite e, v in the half-line substitution is the sup norm
    tent to the power m/3, followed by the exact t^(-m) tail.
    """
    if e == inf:
        return 1.0
    m = 3 - 2 / e
    core = (m / 3) ** e * 3 * (2 * H_TOP ** (1 / 3) - 1 / B_END)
    tail = m**e / (4 * e - 3) * B_END ** (3 - 4 * e)
    return (core + tail) ** (1 / e)


@dataclass
class Pair:
    a: float
    q: int
    n: int

    def __post_init__(self):
        a, q, n = self.a, self.q, self.n
        r, y, x, L = coupled_parameters(a, q, n, 224)
        self.r, self.y, self.x = r, y, x
        self.T = (1 + x) / (1 + L)
        self.factor = a * a * y * (1 + r) / (1 + x)
        phi, wt = quadrature(0.0, pi / 2)
        dl, _ = self.arc(phi)
        t = np.sin(phi) ** 2
        eta = x * (1 + x + y) * (r - x) / (1 + x)
        k2 = a * a * eta / (t + x) ** 2
        p2 = a * a * t * (1 + y - t) * (r + t) / ((1 - t) * (t + x) ** 2)
        assert abs(2 * n * (wt @ dl) - 1) < 3e-13
        assert abs(2 * n * (wt @ (dl * (p2 - k2))) - a * a) < 2e-10
        I = 2 * n * (wt @ (dl * (a * a + k2 + p2) * (x + t)))
        self.d = (x - L) / I
        self.B = self.T * self.d
        self.C = self.B * self.factor / (1 + x) ** 2

    def arc(self, phi):
        # The parameter runs from the trough towards the peak.
        c, s = np.cos(phi) ** 2, np.sin(phi) ** 2
        return c / (self.a * np.sqrt((self.r + s) * (self.y + c))), -self.factor / c**2

    def prediction(self, e):
        xi = 4 / 3 - 1 / e
        universal = 2 / 3 ** (1 / 3) if e == 1 else SLACK**xi * cap_derivative(e) / (3 - 2 / e)
        R = universal * self.C**xi * (self.C / self.B) ** (1 / 3)
        K = (2 * self.n) ** (4 / 3) * R
        mass = (self.d * K / xi**xi) ** (1 / (1 + xi)) / self.d
        shift = self.T * (1 + xi) * self.d * mass
        return mass, shift

    def profile(self, e):
        # Lengths in the stretched coordinate. The matched quantity
        # at the outer join is the flux, so the old and new lengths
        # of the replaced half-arc may differ.
        m, _ = self.prediction(e)
        k = self.C / self.B
        if e == 1:
            amplitude = m / (4 * self.n)
            core = k / amplitude**3
            return core / 3, core, core
        unit = cap_derivative(e) / (3 - 2 / e) * (2 * self.n) ** (1 / e) * k ** (1 / e - 1)
        amplitude = (m / unit) ** (1 / (4 - 3 / e))
        scale = k / amplitude**3
        old = scale * B_END**3 / 3
        first = 3 * scale * H_TOP ** (1 / 3)
        end = 2 * first - 3 * scale / B_END
        return old, first, end

    def trial(self, e, angle):
        a, n = self.a, self.n
        cut = pi / 2 - angle
        phi, wt = quadrature(cut, pi / 2)
        old, first, end = self.profile(e)
        eps = (wt @ self.arc(phi)[0]) / old
        mass, shift = self.prediction(e)
        first *= eps
        end *= eps
        length = 0.5 / n
        scale = (length - end) / (length - old * eps)
        assert 0 < first <= end < length and scale > 0
        phi, wt = quadrature(0, cut)
        dl, potential = self.arc(phi)
        dl *= scale
        assert abs(wt @ dl + end - length) < 3e-13
        negative = wt @ (dl * (-potential))
        core_mass = negative + mass * eps * length
        if e == 1:
            # Half of the positive atom appears at the right end.
            peak = 0
            atom = core_mass
            cost = 2 * n * (negative + core_mass)
        else:
            peak = core_mass / (2 * first - end)
            atom = 0
            assert peak > -self.arc(cut)[1] > 0
            if e == inf:
                cost = peak
            else:
                cost = (2 * n * (peak**e * end + wt @ (dl * (-potential) ** e))) ** (1 / e)
        budget = cost / (mass * eps)

        def transfer(lam, theta):
            def equation(phi, state):
                dl, potential = self.arc(phi)
                u, v, w, z = state
                gamma = a * a - lam * potential
                return np.array([v, gamma * u, z, gamma * w]) * (dl * scale)

            solution = solve_ivp(
                equation,
                (0, cut),
                [1.0, 0.0, 0.0, 1.0],
                method="DOP853",
                rtol=1.2e-13,
                atol=1e-14,
            )
            assert solution.success
            N, V, D, Z = solution.y[:, -1]
            for width, value in [(end - first, -peak), (first, peak)]:
                gamma = a * a - lam * value
                r = sqrt(abs(gamma))
                x = r * width
                if gamma < 0:
                    assert x < pi / 2
                    c, s = cos(x), sin(x) / r
                elif gamma > 0:
                    c, s = cosh(x), sinh(x) / r
                else:
                    c, s = 1.0, width
                N, V = c * N + s * V, c * V + gamma * s * N
                D, Z = c * D + s * Z, c * Z + gamma * s * D
            assert abs(N * Z - D * V - 1) < 3e-9
            assert N > 0 and D > 0
            return cos(theta / 2) ** 2 * V / N + sin(theta / 2) ** 2 * Z / D - lam * atom

        def root(reference, theta):
            return brentq(
                transfer,
                0.82 * reference,
                1.18 * reference,
                args=(theta,),
                xtol=1e-14,
                rtol=2e-14,
            )

        ground = root(1.0, (self.q % 2) * pi / n)
        target = root(self.T, self.q * pi / n)
        assert target / ground > self.T
        relative = (target / ground - self.T) * budget ** (1 / (7 / 3 - 1 / e)) / shift - 1
        return relative, ground * eps * budget ** (1 / (7 / 3 - 1 / e)) - 1


def main():
    angles = (0.18, 0.09, 0.045, 0.0225)
    worst = np.zeros((len(angles), 2))
    count = 0
    for e in (2.0, 4.0):
        trial = SLACK ** (4 / 3 - 1 / e) * cap_derivative(e) / (3 - 2 / e)
        optimum = solve(e, 12.0, exp((3.6 if e == 2 else 4.0) / e), 2e-6)[0]
        excess = (trial / optimum) ** (1 / (7 / 3 - 1 / e)) - 1
        assert 0 < excess < 0.3
        print(f"Trial excess over the optimal coefficient at e={e:g}: {excess:.8f}")
    for a in (0.5, 2.0):
        for q in (2, 3, 4, 5):
            for n in (q, q + 1):
                pair = Pair(a, q, n)
                if n == q and q % 2 == 0:
                    old = angular_cost(Ends(a, 0.0, 0.0, q + 1))
                    assert abs(old / pair.prediction(1)[1] ** (4 / 3) - 1) < 1e-9
                for e in (1, 2, 4, inf):
                    err = np.abs([pair.trial(e, t) for t in angles])
                    worst = np.maximum(worst, err)
                    count += len(angles)
                print(
                    f"{a:g} q={q} n={n} T={pair.T:.9f} TV={pair.prediction(1)[1]:.9f} cap={pair.prediction(inf)[1]:.9f}"
                )
    print(count, "cell transfers")
    print("angle, worst relative errors in shift and mass")
    for angle, errors in zip(angles, worst):
        print(f"{angle:g} {errors[0]:.7g} {errors[1]:.7g}")
    assert worst[-1].max() < 0.00035 and np.all(worst[-1] < 0.045 * worst[0])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    main()
