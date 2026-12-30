"""Check the negative endpoints and the correction of order 3/2.

The equations use eps directly, so subtraction of nearby powers is
avoided. This is a floating point diagnostic on the two stationary
branches. Analytic estimates and the separate interval check of the
coefficients do not depend on this calculation.
"""

from math import cosh, exp, expm1, log, sinh, sqrt

import numpy as np
from robin_layer import RHO, limit
from robin_passage import Measure, Transfer, initial_jac
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq


def free(Y, a, x):
    u, v, p, q = Y
    c, s = cosh(a * x), sinh(a * x) / a
    return np.array(
        [c * u + s * p, c * v + s * q, c * p + a * a * s * u, c * q + a * a * s * v]
    )


def initial(sol):
    t, M, h, A, _, (l, r) = sol
    return np.array([A, t, M, h, -l.theta, r.theta, l.A / A, r.tail or r.A / A])


class Corner(Transfer):
    def __init__(self, e, upper, sol, fraction=0.4, tol=2.0e-6):
        super().__init__(e, RHO, (0, 0), sol, data=(0.5, 0.0, 25.0, 2), rtol=1.0e-12)
        self.upper = upper
        self.edge_mesh = True
        self.logcut = -24.0
        self.radial_tolerance = tol
        self.delta = fraction * self.a**2 * sol[2] / sol[3]

    def outer(self, Y):
        """Outward evolution from the cut on scale sqrt(eps).
        Use log(f) and F'/sqrt(eps) for the two extra states.
        """
        se = sqrt(self.e)
        e, t, A, b, a = self.e, self.t, self.A, self.beta, self.a
        u, v, p, q = Y
        init = np.r_[Y, log(self.delta), 2 * (v * q - u * p) / se, np.zeros(5)]

        def rhs(y, z):
            u, v, p, q, l, P = z[:6]
            f = exp(l)
            H = t * v * v - u * u
            U = q * q - p * p + a * a * (v * v - u * u)
            return (
                se * p,
                se * q,
                se * (a * a + A * f) * u,
                se * (a * a + t * A * f) * v,
                -P / (b * exp(e * l)),
                2 * (U + A * H * f),
                -f,
                f * exp(e * l),
                -f * v * v / t,
                -f * u * u,
                f * exp(e * l) * l,
            )

        def end(y, z):
            return z[4] - self.logcut

        end.terminal = True
        out = solve_ivp(
            rhs,
            (0, 20),
            init,
            events=end,
            rtol=self.tol,
            atol=self.tol * 0.03,
            method="DOP853",
        )
        assert out.status == 1
        z = out.y[:, -1]
        self.tot += np.r_[out.t[-1], z[6:10]] * se
        self.neg += se * z[10]
        y = z[:4]

        def gap(x):
            u, v, _, _ = free(y, a, x)
            return v * v - u * u - self.M - b * expm1(e * self.logcut)

        d = brentq(gap, 0.0, 1.0, xtol=5.0e-16)
        self.tot[0] += d
        return free(y, a, d)

    def __call__(self, Z):
        self.calls += 1
        self.A, self.t, self.M, self.eta, l, r, z, w = Z
        self.beta = (1 + self.M) / 2
        self.J = self.a**2 * (1 + (1 + self.eta) / self.t)
        self.traces, self.incoming, self.masses = [], [], []
        self.tot = np.zeros(5)
        self.pos = 0.0
        self.peak_entropy = 0.0
        self.central_entropy = 0.0
        Y = self.negative(l, r)
        self.neg = self.central_entropy
        self.cuts = []
        self.velocity = []
        residual = []
        for i, y in enumerate(Y):
            start = self.tot[0]
            u, v, P, Q = y
            self.velocity.append(2 * (v * Q - u * P))
            y = self.outer(y)
            tail = i and self.upper
            y = self.integrate(y, True, None if tail else (w if i else z))
            self.pos += self.peak_entropy
            if tail:
                self.tot[0] += w
                y = free(y, self.a, w)
            self.cuts.append(self.tot[0] - start)
            end = self.right if i else 0.0
            residual.extend(y[2:] + end * y[:2])
        length, mean, norm, vy, vu = self.tot
        return np.r_[
            length - 1,
            mean - 1 + self.r,
            norm - (1 + self.r) ** (1 + self.e),
            vy - vu,
            residual,
        ]


class Reference(Corner):
    negative = Measure.negative
    integrate = Measure.integrate

    def outer(self, y):
        return self.integrate(y)


def iterate(F, z, J):
    x = z.copy()
    y = F(x)
    for _ in range(20):
        if max(abs(y)) < 8.0e-12:
            return x
        d = np.linalg.solve(J, -y)
        x = x + d
        y = F(x)
        J = J + np.outer(y, d) / (d @ d)
    raise ArithmeticError(y)


def info(sol):
    t, M, h, A, _, (l, r) = sol
    kappa = A * (t - 1) / (M + RHO)
    b = (1 + M) / 2
    a = 0.5

    def f(theta):
        D = 1 - (t - 1) * sinh(theta) ** 2
        return a * a * h / (A * D**2), a * sqrt(1 + h / D), a * a * h / D

    def g(theta):
        n, p, _ = f(theta)
        return n * log(n) / p

    neg = quad(g, -l.theta, r.theta)[0]
    tot = 0.0
    for th in (-l.theta, r.theta):
        n, _, U = f(th)
        tot += n * sqrt(b / (2 * U))
    S = neg - (1 + RHO) * log(1 + RHO)
    for z, B in ((l, 0.0), (r, 25.0)):
        m = z.A / A
        c = A * (t**2 * z.Y**2 - z.U**2)
        L = 0.0 if z.tail else m * c - 2 * B * M

        def G(x):
            return x * (log(x) - 1) if x else 0.0

        S += m * log(m / b) + (G(L + c * m) - G(L)) / c - m
    return neg, tot, S, kappa * b


def errors(F, sol):
    """Scaled cut locations and slopes compared to the mass-centered profile."""
    t, M, h, A, _, sides = sol
    beta = (1 + M) / 2

    def P(x):
        return sqrt(2 * (x + expm1(-x)))

    error = []
    for side, cut, velocity in zip(sides, F.cuts, F.velocity):
        D = 1 - (t - 1) * sinh(side.theta) ** 2
        f = F.a**2 * h / (A * D**2)
        d = sqrt(beta * D / (2 * F.a**2 * h))
        q = log(f / F.delta)
        center = P(q) - quad(lambda y: exp(-y) / P(y), q, np.inf, epsabs=1.0e-13)[0]
        pos = (side.d + side.tail - cut) / (sqrt(F.e) * d)
        tangent = velocity * d / (beta * sqrt(F.e))
        error.extend([pos - center, tangent - P(q)])
    return max(abs(np.array(error)))


def row(upper):
    sol = limit(upper)
    Z = initial(sol)
    Ref = Reference(0, upper, sol)
    J = initial_jac(Ref, Z)
    n, h, S, K = info(sol)
    assert max(abs(Ref(Z))) < 1.0e-8 and np.linalg.cond(J) < 1.0e6
    target = np.array(
        [1.16295636778294, -3.91373594000378 if upper else -2.0877406595479, 0.0]
    )
    prev = np.full(3, np.inf)
    print(
        "Upper" if upper else "Lower",
        "ratio, limiting entropy integral and coefficient",
        *target[:2],
    )
    for e in [1.0e-6, 1.0e-8, 1.0e-10, 1.0e-12]:
        rows = []
        for fraction, tol in [(0.4, 2.0e-6), (0.32, 8.0e-7)]:
            F = Corner(e, upper, sol, fraction, tol)
            X = iterate(F, Z, J)
            b = F.beta
            k = X[0] * (X[1] - 1) / ((b - 1) * (1 - RHO) + b * (1 + RHO) ** (1 + e))
            pDeriv = (
                k * b / (1 + e) * (F.pos + F.neg - (1 + RHO) ** (1 + e) * log(1 + RHO))
            )
            coef = 2 * (pDeriv - K * (log(1 / e) + S)) / (3 * sqrt(e))
            entropy = -(F.neg - n) / (sqrt(e) * h)
            residual = max(abs(F(X)))
            assert residual < 1.0e-10 and F.tot[3] > 0 and F.tot[4] > 0
            assert min(F.masses) > 0 and X[4] < X[5] < 0
            rows.append(np.array([entropy, coef, errors(F, sol)]))
        print(
            f"eps {e:.0e}, integral {rows[0][0]:.7f}, coefficient {rows[0][1]:.6f}, cut error {rows[0][2]:.3g}"
        )
        assert abs(rows[0][0] - rows[1][0]) < 1.0e-6
        assert abs(rows[0][1] - rows[1][1]) < 3.0e-4
        diff = np.max(abs(np.array(rows) - target), axis=0)
        assert np.all(diff < 0.42 * prev)
        prev = diff
    assert np.all(prev < np.array([0.0001, 0.04, 0.00012]))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    for upper in (False, True):
        row(upper)
