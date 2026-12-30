"""A half interval with antiperiodic ground angle.

The solver uses the slope coordinate scaled by sqrt(T*(T-1)).
All integrations and transfer checks are in units of the half length.
"""

from dataclasses import dataclass
from math import atan2, cos, cosh, exp, log, pi, sin, sinh, sqrt, tan, tanh

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import least_squares
from scipy.special import expit, roots_legendre

from paired import Pair

x0, w0 = roots_legendre(192)
x1, w1 = roots_legendre(128)
v1, weights1 = (1 + x1) / 2, w1 / 2
w = (x0 + 1) / 2
# Grade at the cut where the negative density grows for small means.
v, weights = 1 - w**4, 2 * w0 * w**3


@dataclass
class Problem:
    a: float
    q: int
    gap: bool
    graded: bool = False

    def __post_init__(self):
        self.phi = pi / (2 * self.q)
        self.L = 1 / (2 * self.q)
        self.d = self.L * self.a

    def start(self, rho):
        """First approximation from the grid with no negative mass."""
        d = self.d
        s = cos(self.phi) ** 2 / (sinh(d) ** 2 + sin(self.phi) ** 2)
        j = d * tan(self.phi) / tanh(d)
        c = (d * d / tanh(d) ** 2 + j * j) * (1 + s if self.gap else 1) - d * d - j * j
        p = d / (tanh(d) * (1 + s))
        X = rho * p * sqrt(s * (d * d + c + j * j)) / c
        return [log(s), log(j), log(c), log(X)]

    def cell(self, par):
        """Integrate t=sqrt(sT)y on the density, then use the free transfer.

        The parameters j, c, A, B in these units are the dimensional
        quantities eta*L, C*L^2, A*L, B*L.  Z omits the phase at the cut
        and is scaled by sqrt(s).  The returned y stands for t at the end.
        """
        s, j, c = map(exp, par[:3])
        X = expit(par[3])
        T = s + 1
        d = self.d
        t = (v if self.graded else v1) * X
        D = 1 - t * t
        speed = np.sqrt((s + t * t) * (d * d + c / D) + s * j * j)
        dt = ((weights if self.graded else weights1) * X) / speed
        angle = j * s * (dt @ (1 / (s + t * t)))
        B = c * (dt @ (1 / D**2))
        mean = c * (dt @ (t * t / D**2)) / B
        cut = dt.sum()
        f = sqrt((s + X * X) * (d * d + c / (1 - X * X)) + s * j * j)
        C = cosh(d * (1 - cut))
        S = sinh(d * (1 - cut)) / d
        y = C * X + S * f
        dy = d * d * S * X + C * f
        r = sqrt(s + X * X)
        dp = (X * f + 1j * j * s) / r
        Z = C * r + S * dp
        dZ = d * d * S * r + C * dp
        A = (dZ / Z).real
        phi = angle + atan2(Z.imag, Z.real)
        return T, j, c, X, cut, B, mean, A, y, dy, Z, phi

    def residual(self, par, rho):
        """Three matching equations and the weighted integral condition."""
        T, _j, _c, _X, _cut, B, mean, A, y, dy, Z, phi = self.cell(par)
        s = T - 1
        b = y * y / (T if self.gap else 1)
        p = s * rho * (1 + mean / T if self.gap else 1)
        return np.array(
            [
                (B - rho * A) / B,
                phi / self.phi - 1,
                (dy - T * A * y) / dy,
                (abs(Z) ** 2 - b - p) / s,
            ]
        )

    def root(self, rho, start):
        ans = least_squares(
            self.residual,
            start,
            args=(rho,),
            bounds=([-10, -10, -20, -20], [10, 5, 15, 18]),
            x_scale="jac",
            ftol=1e-14,
            xtol=1e-14,
            gtol=1e-14,
            max_nfev=300,
        )
        error = np.max(np.abs(ans.fun))
        if not ans.success or error > 1e-8:
            raise ArithmeticError((rho, ans.x, error))
        T, _j, _c, _X, cut, _B, _mean, A, _y, _dy, _Z, _phi = self.cell(ans.x)
        assert 0 < cut < 1 and A > 0
        alpha = A * (1 + rho) / self.L**2
        return ans.x, T, alpha * (T - 1), error

    def transfer(self, par, rho):
        """Reintegrate the original ground and target equations in space.

        The solution of the scalar autonomous ODE supplies only the density.
        Two real solutions at the first level and one at the target evolve
        independently of the slope coordinate. The last variables integrate
        the masses and the signed pairings in the two modes.
        """
        T, j, c, X, cut, _B, _mean, A, _y, _dy, _Z, _phi = self.cell(par)
        d, s = self.d, T - 1

        def ode(x, state, active):
            t, re, dre, im, dim, v, dv, *_ = state
            if active:
                V = c / (1 - t * t) ** 2
                dt = sqrt((s + t * t) * (d * d + c / (1 - t * t)) + s * j * j)
            else:
                V, dt = 0.0, 0.0
            return (
                dt,
                dre,
                (d * d + V) * re,
                dim,
                (d * d + V) * im,
                dv,
                (d * d + T * V) * v,
                V,
                V * (re * re + im * im),
                V * v * v,
            )

        def run(x1, x2, start, active):
            result = solve_ivp(
                ode, (x1, x2), start, args=(active,), rtol=2e-13, atol=3e-15, method="DOP853"
            )
            assert result.success
            return result.y[:, -1]

        state = run(
            0.0,
            cut,
            [0.0, 1.0, 0.0, 0.0, j, 0.0, sqrt((d * d + c + j * j) / T), 0.0, 0.0, 0.0],
            True,
        )
        t, re, dre, im, dim, v, dv, m, mu, my = run(cut, 1.0, state, False)
        # Check both ends of the free transfer directly from the columns.
        lam = j / (re * re + im * im)
        _, a, ap, b, bp, _, yp, *_ = state
        assert (ap + lam * b) ** 2 + (bp - lam * a) ** 2 < yp**2
        assert (dre + lam * im) ** 2 + (dim - lam * re) ** 2 < dv**2
        z = re + 1j * im
        dz = dre + 1j * dim
        mu, my = A * abs(z) ** 2 - mu, A * v * v - my
        assert mu > 0 and my > 0
        ratio = 1 if self.gap else T
        # The fundamental matrix, with a half endpoint jump. The other
        # half cell is obtained by reflection, since the Wronskian is j.
        g = np.array([[re, im / j], [dre - A * re, (dim - A * im) / j]])
        reflect = np.diag([1.0, -1.0])
        period = reflect @ np.linalg.inv(g) @ reflect @ g
        errors = [
            t - X,
            m / A - rho,
            mu / (ratio * my) - 1,
            abs((dz / z).real / A - 1),
            atan2(z.imag, z.real) - self.phi,
            dv / (v * T * A) - 1,
            np.linalg.det(g) - 1,
            np.linalg.norm(np.linalg.matrix_power(period, self.q) + np.eye(2), ord=np.inf),
        ]
        return np.max(np.abs(errors))

    def perturb(self, par, rho):
        """Follow the fixed mass curve to both sides of the critical point.

        Use the actual first level as coordinate. The second derivative is
        computed with respect to log(alpha), without using the slope formula.
        """
        T, _, _, _, _, _, _, A, *_ = self.cell(par)

        def point(t):
            def equations(p):
                return np.r_[self.residual(p, rho)[:3], self.cell(p)[7] / (A * exp(t)) - 1]

            fit = least_squares(
                equations, par, x_scale="jac", ftol=1e-14, xtol=1e-14, gtol=1e-14, max_nfev=200
            )
            assert fit.success and np.max(np.abs(fit.fun)) < 2e-10
            w, _, _, X, cut, B, mean, Ap, y, _, Z, _ = self.cell(fit.x)
            assert 0 < cut < 1 and 0 < X < 1
            mu = Ap * abs(Z) ** 2 - B * (w - 1 + mean)
            my = (Ap * y * y - B * mean) / w
            return Ap * (w - 1) / (A * (T - 1)), mu / my - 1

        eps = 2e-5
        left, a = point(-eps)
        right, b = point(eps)
        assert left > 1 and right > 1 and a < 0 < b
        curvature = (right + left - 2) / eps**2
        expected = (b - a) / (2 * eps * (T - 1))
        return curvature, abs(curvature / expected - 1)


def threshold():
    """Compare exact ratio cells near zero mean with the singular formula."""
    for a, q in [(0.5, 3), (0.5, 5), (5.0, 3), (11.0, 9)]:
        prob = Problem(a, q, False, graded=True)
        limit = Pair(a, q, q)
        mass, shift = limit.prediction(1.0)
        par = prob.start(0.01)
        for rho in (0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.97, 0.99, 0.995, 0.999):
            par, *_ = prob.root(rho, par)
        error = []
        for mean in (1e-4, 1e-5, 1e-6, 1e-7):
            rho = (1 - mean) / (1 + mean)
            par, T, g, _err = prob.root(rho, par)
            observed = (T - limit.T) / mean**0.75
            measured = g / (T - 1) * mean**0.25
            error.append([abs(observed / shift - 1), abs(measured / mass - 1)])
        assert np.all(np.diff(error, axis=0) < 0)
        assert error[-1][0] < 0.00025 and error[-1][1] < 0.0004
        print(
            f"threshold {a:g} {q} final relative errors {error[-1][0]:.3g}, {error[-1][1]:.3g}"
        )


def main():
    tests = 0
    max_err = transfer_err = curve_err = 0.0
    curvature_min = np.inf
    ratios = (0.01, 0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.97, 0.99, 0.995, 0.999)
    for a, q in [(0.5, 3), (0.5, 5), (2.0, 7), (5.0, 3), (15.0, 3), (11.0, 9)]:
        for gap in (True, False):
            prob = Problem(a, q, gap)
            start = prob.start(ratios[0])
            for rho in ratios + ((1.0,) if gap else ()):
                par, T, g, err = prob.root(rho, start)
                start = par
                tests += 1
                if rho in (0.25, 0.5, 0.75, 0.9, 1.0):
                    print(
                        f"{a:g} {q} {rho:g} {'gap' if gap else 'ratio'} {g if gap else T:.10f}"
                    )
                max_err = max(max_err, err)
                transfer_err = max(transfer_err, prob.transfer(par, rho))
                if gap and rho >= 0.5:
                    val, err = prob.perturb(par, rho)
                    curve_err = max(curve_err, err)
                    curvature_min = min(curvature_min, val)
    print(
        tests,
        "cells, equation, transfer and relative curvature errors",
        max_err,
        transfer_err,
        curve_err,
        "minimum curvature",
        curvature_min,
    )

    assert max_err < 5e-11 and transfer_err < 2e-8 and curve_err < 0.0002
    threshold()


if __name__ == "__main__":
    main()
