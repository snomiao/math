"""Transitions of principal ratio and first-level curvature for p near one.

Parameterize the nearby densities by the size of a negative maximum
or a boundary trace. Solve for the mass balance or ceiling as unknown.
These are floating point diagnostics. The interval proofs are separate.
"""

from math import cosh, exp, expm1, log, pi, sinh, sqrt, tanh

import numpy as np
from robin_chain import evaluate
from robin_pair import at_ratio
from robin_passage import (
    DATA,
    Measure,
    Transfer,
    coeff,
    initial_jac,
    iterate,
    seed,
    vector,
    verify,
)
from scipy.optimize import root

EVENTS = [
    (0.085968440040334376, 0, 27.343, 17.348),
    (0.223745912873021872, 1, 26.056, 12.485),
    (0.493496664309792140, 0, 34.403, 24.152),
    (0.595859433196987892, 1, 36.566, 21.539),
]


class Birth:
    def __call__(self, Z):
        self.index = 0
        x = Z.copy()
        self.r = x[self.pos + 1]
        x[self.pos + 1] = x[self.pos]
        return super().__call__(x)

    def negative(self, l, r):
        i = self.index
        self.index += 1
        if i != self.which:
            return super().negative(l, r)
        assert r == l
        a, b, t, e = self.a, self.beta, self.t, self.e
        # Midpoint with prescribed F, F_x=0.
        u, v = cosh(l), sinh(l)
        R2 = 1 + b * expm1(e * log(self.height))
        R = sqrt(R2)
        J0 = self.J - self.A * b * e * self.height ** (1 + e) / (1 + e)
        omega = sqrt((J0 / R2 - a * a * (u * u - v * v / t)) / (u * u / t - v * v))
        if self.check:
            assert omega**2 > a * a + self.A * self.height * (1 - (t - 1) * v * v)
        return tuple(
            np.array([R * u, i * R * v, i * R * v * omega, R * u * omega])
            for i in (-1, 1)
        )


class Limit(Birth, Measure):
    pass


class Density(Birth, Transfer):
    pass


def gap_problem(event):
    """The pair of angles at a new lobe becomes one angle and rho."""
    rho, j, before, after = event
    (k, x), _ = seed(rho - 0.00001)
    nk = list(k)
    nk[j] -= 1
    nk = tuple(nk)

    def sol(r, count, start):
        def fun(z):
            return evaluate(DATA, r, count, z)[0]

        z = root(fun, start, tol=1e-12).x
        assert max(abs(fun(z))) < 1.0e-10
        return z, evaluate(DATA, r, count, z)[1]

    x, s = sol(rho, k, x)
    y = x.copy()
    y[j + 2] = -s[-1]
    y, m = sol(rho, nk, y)
    a = DATA[0]
    t, _, eta, _, arcs, _, _, th = m
    which = 0 if j == 0 else len(arcs) - 1
    pos = 3 + 2 * which
    Z = vector(m)
    Z[pos + 1] = rho
    G = Limit(0.0, rho, nk, m)
    G.which, G.pos, G.height = which, pos, 1.0
    J = initial_jac(G, Z)
    assert max(abs(G(Z))) < 2.0e-9

    def gap(r):
        _, pre = sol(r, k, x)
        _, post = sol(r, nk, y)
        a0 = pre[5][j][3][0][1]
        d = 1 - (pre[0] - 1) * sinh(pre[4][0 if not j else -1][j]) ** 2
        B = a * sqrt((1 - r) * (pre[2] / d + 1 - r))
        phi = 1 - r - B * tanh(a * a0 / 2) / a
        A2 = post[3]
        l, h = post[4][which]
        D = 1 - (post[0] - 1) * sinh(h) ** 2
        # Exact first derivative at zero length by one endpoint value.
        q = (l + h) * a * post[2] / (sqrt(D * (D + post[2])) * D * A2)
        H = Measure(0.0, r, k, pre)
        H(vector(pre))
        s0 = coeff(H)[1]
        return np.array([phi, q, s0])

    h = 1.0e-5
    phi_r, qr, curv = (gap(rho + h) - gap(rho - h)) / (2 * h)
    b = (1 - rho) / 2
    D = -phi_r / qr
    U = a * a * eta / (1 - (t - 1) * sinh(th) ** 2)
    C = sqrt(pi * b / U)
    c0 = b / (D * C)
    kappa = -coeff(G)[1]
    low = curv - kappa * phi_r**2 / D
    print(
        "rho, phi_r, q_r, D, C, c0, K-, K+ ",
        rho,
        phi_r,
        qr,
        D,
        C,
        c0,
        curv,
        low,
        flush=True,
    )
    assert abs(curv - before) < 0.0011 and abs(low - after) < 0.0011

    def inst(e, k):
        F = Density(e, rho, nk, m, rtol=8.0e-13)
        F.which, F.pos, F.height = which, pos, k * c0 * sqrt(e)
        F.radial_tolerance = 2.0e-8
        return F

    width = -b / phi_r
    return Z, J, inst, curv, low, width, b - width / 2, rho


rho = 0.1
a, b0, b = 0.5, 0.0, 25.0
data = (a, b0, b, 2)


class Release:
    def __call__(self, x):
        self.ceiling = x[-1]
        self.ends = 0
        return super().__call__(x)

    def integrate(self, Y, peak=False, target=None, flip=False):
        if peak:
            self.ends += 1
            if self.ends == 2:
                if self.e:
                    return super().integrate(Y, True, stop_log=log(self.height))
                return super().integrate(Y, True)
        return super().integrate(Y, peak, target, flip)


class Free(Release, Measure):
    pass


class Pin(Release, Transfer):
    pass


def compact(z, s, t):
    x = Measure(0.0, rho, (0, 0), [0.0, 0.0, z[2], z[0]], t, data)
    x.right = (b + a * tanh(a * s)) / (1 + b / a * tanh(a * s))
    u = x(z)
    u[0] += s
    return u, x


def end_problem():
    """The last unknown replaces the terminal mass by the ceiling."""
    _, (t, m, eta, A, _, (l, r)) = at_ratio((a, b0, b, rho), 1.4, [log(0.3), log(60.0)])
    x = np.array([A, m, eta, -l.theta, r.theta, l.A / A, t])
    G = Free(0.0, rho, (0, 0), [t, m, eta, A], t, data)
    x = root(G, x, tol=1.0e-12).x
    assert abs(x[-1] - 1.2159428009092945) < 1.0e-11
    assert max(abs(G(x))) < 1.0e-10
    A, m, eta, _, _, h, t = x
    z = np.r_[x[:-1], 1 - h]

    def info(s, t):
        def eq(y):
            return compact(y, s, t)[0]

        y = root(eq, z, tol=1.0e-12).x
        e, f = compact(y, s, t)
        assert max(abs(e)) < 1.0e-10
        H = y[1]
        B = -f.tot[3] * y[0] / (H + rho)
        u, v = np.cosh(y[4]), np.sinh(y[4])
        D = 1 - (t - 1) * v * v
        k = sqrt(1 + y[2] / D)
        sn = sqrt((1 + H) * D / y[2])
        c = sqrt(1 + sn**2)
        Z = (c * v + sn * k * u) ** 2 / t - (c * u + sn * k * v) ** 2
        gamma = f.J + (a * a - f.right**2) * Z
        return np.array([B, gamma])

    h = 1.0e-7
    high, da = (info(0.0, t + h) - info(0.0, t - h)) / (2 * h)
    D = (info(h, t) - info(-h, t))[1] / (2 * h)
    low = high - da**2 / ((m + rho) * D)
    print("K-, K+, Gamma_T, D, w", high, low, da, D, D / (2 * A * b * m), flush=True)
    assert abs(high - 36054.70553) < 0.1 and abs(low - 787.4231) < 0.1
    J = initial_jac(G, x)

    def inst(e, k):
        f = Pin(e, rho, (0, 0), [t, m, eta, A], t, data, rtol=6.0e-13)
        f.height = D / (2 * A * b * m * k)
        f.edge_mesh = True
        f.radial_tolerance = 2.0e-8
        return f

    return x, J, inst, high, low, -D * (1 + m) / (4 * b * m * da), 1.26357273, t


def run(params, boundary):
    """Centered chords in log height. Their limits include the exact
    finite step in the inverse change of coordinates.
    """
    x, J, inst, high, low, width, shift, s0 = params
    prev = None
    h = 0.05
    g = sinh(h) / h
    for e in (1.0e-6, 1.0e-7) if boundary else (1.0e-5, 1.0e-6):
        center = inst(e, 1.0)
        z = iterate(center, x, J)
        worst = verify(center, z)
        rem = ((center.ceiling if boundary else center.r) - s0) / e - shift * log(1 / e)
        print(f"eps={e:g} center remainder / eps {rem:.7f}", flush=True)
        assert abs(rem) < 15
        errors = np.zeros(2)
        for k in (0.25, 1.0, 4.0):
            samples = []
            for y in (-h, h):
                F = inst(e, k * exp(y))
                v = iterate(F, z, J)
                worst = max(worst, verify(F, v))
                if boundary:
                    K = (F.beta - 1) * (1 - rho) + F.beta * (1 + rho) ** (1 + e)
                    samples.append((F.ceiling, -F.A * F.tot[3] / K))
                else:
                    samples.append((F.r, coeff(F)[1]))
            ds, dg = np.subtract(samples[1], samples[0])
            assert ds > 0
            curvature = dg / ds
            measured = ds / (2 * h * e)
            target = width * (1 + (g / k if boundary else k * g))
            expected = (
                (g * high + k * low) / (g + k)
                if boundary
                else (high + k * g * low) / (1 + k * g)
            )
            errors = np.maximum(
                errors,
                np.abs([measured / target - 1, (curvature - expected) / (high - low)]),
            )
            print(
                f"r={k:.2f} width {measured:.7g} limit {target:.7g}, curvature {curvature:.8g} limit {expected:.8g}",
                flush=True,
            )
        print("worst errors", errors, "max residual", worst, flush=True)
        assert max(errors) < (0.01 if boundary else 0.004)
        if prev is not None:
            assert max(errors) < 0.8 * max(prev)
        prev = errors


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    run(end_problem(), True)
    for event in EVENTS:
        run(gap_problem(event), False)
