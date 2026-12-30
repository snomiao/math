"""Sharp signed Robin values from separate positive and negative passages.

This is a floating point check. The nodal count, matching conditions,
masses, weighted squares and first integral are tested independently.
"""

from itertools import pairwise
from math import exp, expm1, log, log1p, sqrt

import numpy as np
from robin_chain import advance, initial
from scipy.integrate import solve_bvp, solve_ivp

DATA = (0.5, 0.6, 0.8, 6)
GX, GW = np.polynomial.legendre.leggauss(8)
MGX, MGW = np.polynomial.legendre.leggauss(32)


def seed(rho, data=DATA):
    """Measure solution and numbers of empty gaps at the two ends."""
    state = initial(data)
    for r in np.arange(0.01, rho, 0.02):
        state, _ = advance(data, r, state)
    return advance(data, rho, state)


def vector(sol, ceiling=None):
    t, M, eta, A, arcs, sides, *_ = sol
    ends = []
    for side in sides:
        mu, d = side[3][-1]
        assert d == 0
        ends.append(mu / A)
    return np.array(
        [
            A,
            t if ceiling is None else M,
            eta,
            *[z for x, y in arcs for z in (-x, y)],
            *ends,
        ]
    )


class Transfer:
    """Residuals for the six-peak example. Both end sites are pinned.

    Totals contain length, mean, pth power integral, and the
    integrals of w v^2/T and w u^2, in this order.
    """

    def __init__(self, eps, rho, counts, sol, ceiling=None, data=DATA, rtol=4e-12):
        self.e = eps
        self.r = rho
        self.a, self.left, self.right, self.n = data
        self.counts = counts
        self.ceiling = ceiling
        self.delta = 0.54 * self.a**2 * sol[2] / sol[3]
        self.logcut = -15.0
        self.tol = rtol
        self.radial_tolerance = 1.0e-7
        self.edge_mesh = False
        self.calls = 0
        self.check = False

    def negative(self, l, r):
        assert l < r
        e, a, t, A, b, h = self.e, self.a, self.t, self.A, self.beta, self.eta
        tau = t - 1
        se = sqrt(e)
        # z=(R-1)/eps, second state sqrt(eps)*dz/dtheta.
        w = b * expm1(e * log(self.delta))
        z0 = w / (e * (1 + sqrt(1 + w)))

        def parts(th, Z):
            u, v = np.cosh(th), np.sinh(th)
            R = 1 + e * Z[0]
            d = se * Z[1]
            D = 1 - tau * v * v
            f = np.exp(np.log1p(e * Z[0] * (2 + e * Z[0]) / b) / e)
            Q = (
                self.J
                - a * a * R**2 * (u * u - v * v / t)
                - A * b * e * f ** (1 + e) / (1 + e)
            ) / ((R * u + d * v) ** 2 / t - (R * v + d * u) ** 2)
            return u, v, R, d, D, f, Q

        def rhs(th, Z):
            u, v, R, d, D, f, Q = parts(th, Z)
            B = (
                R * (a * a / Q - 1)
                + 2 * d * d / R
                + A * f * (R * D - tau * d * u * v) / Q
            )
            return np.array([Z[1], B]) / se

        def bc(L, R):
            return np.array([L[0] - z0, R[0] - z0])

        x = np.linspace(l, r, 34)
        if self.edge_mesh:
            mesh = np.geomspace(se * 0.01, (r - l) * 0.48, 65)
            x = np.sort(np.r_[x, l + mesh, r - mesh])
        D = 1 - tau * np.sinh(x) ** 2
        z = b * np.log(a * a * h / (A * D**2)) / 2
        if self.edge_mesh:
            z += (z0 - z[0]) * np.exp(-(x - l) / se) + (z0 - z[-1]) * np.exp(
                -(r - x) / se
            )
        out = solve_bvp(
            rhs,
            bc,
            x,
            np.array([z, z * 0]),
            tol=max(self.radial_tolerance, self.tol * 3000),
            max_nodes=4000,
        )
        assert out.success, (out.message, len(out.x), np.max(out.rms_residuals))
        if self.check:
            assert np.min(out.y[0]) > z0 - 1.0e-6
            self.zeros += int(l < 0 < r)

        def cut(q, i):
            u, v, R, d, _, _, Q = parts(q, out.sol(q))
            dx = sqrt(Q)
            return np.array(
                [R * u, i * R * v, i * (R * v + d * u) * dx, (R * u + d * v) * dx]
            )

        d = np.diff(out.x)[:, None] / 2
        theta = (out.x[:-1, None] + (GX + 1) * d).ravel()
        u, v, R, _, D, f, Q = parts(theta, out.sol(theta))
        weight = (d * GW).ravel() / np.sqrt(Q)
        vals = np.array(
            [
                np.ones_like(f),
                -f,
                f ** (1 + e),
                -f * (R * v) ** 2 / t,
                -f * (R * u) ** 2,
            ]
        )
        assert np.min(D) > 0 and np.min(f) > 0
        self.tot += vals @ weight
        self.central_entropy = (f ** (1 + e) * np.log(f)) @ weight

        return cut(l, -1), cut(r, 1)

    def integrate(self, Y, peak=False, target=None, flip=False, stop_log=None):
        """Use x in the free region and x/eps inside a positive peak.
        In a peak the fifth variable is log(w). Bound the nonlinearity
        outside the integration interval for event detection. A terminal
        peak can end at prescribed mass or at a descending log density.
        """
        e, a, t, A, b = self.e, self.a, self.t, self.A, self.beta
        cut = self.logcut
        top = self.M + b * expm1(e * cut)

        def rhs(x, z):
            u, v, p, q = z[:4]
            if peak:
                l = z[4]
                d = e
                w = e * exp(l)
                de = 2 * (v * q - u * p) / (b * exp(e * l))
            else:
                d = 1.0
                F = v * v - u * u
                R = (F + 1 - b) / b
                if R < -0.9:
                    w = -exp(min(9.0, log1p((-1 - F) / b) / e))
                else:
                    w = exp(min(cut, log(R) / e)) if R > 0.9 else 0.0
                de = 0.0
            return (
                d * p,
                d * q,
                (d * a * a - A * w) * u,
                (d * a * a - t * A * w) * v,
                de,
                w,
                abs(w) ** (1 + e) / (d**e),
                w * v * v / t,
                w * u * u,
                w * exp(e * l) * l if peak else 0.0,
            )

        def stop(x, z):
            if not peak:
                return z[1] ** 2 - z[0] ** 2 - top
            if target is not None:
                return target - z[5]
            return z[4] - (cut if stop_log is None else stop_log)

        stop.terminal = True
        stop.direction = -1 if peak else 1
        init = np.r_[Y, cut, 0.0, 0.0, 0.0, 0.0, 0.0]
        out = solve_ivp(
            rhs,
            (0.0, 50.0 if peak else 1.2),
            init,
            events=stop,
            method="DOP853",
            rtol=self.tol,
            atol=self.tol * 0.03,
        )
        assert out.status == 1, (out.message, out.y[:5, -1])
        z = out.y[:, -1]
        self.tot += np.r_[out.t[-1] * (e if peak else 1.0), z[5:9]]
        self.peak_entropy = z[9]
        u, v, p, q = z[:4]
        if self.check:
            assert np.min(out.y[0]) > 0
            if peak:
                assert np.min(out.y[1]) > 0
                assert np.min(out.y[4]) > cut - 1.0e-5
            else:
                # At w <= exp(cut) the upper mode has at most one zero.
                assert a * a > t * A * exp(cut)
                self.zeros += int(Y[1] * v < 0)
                y = out.y
                f = y[1] ** 2 - y[0] ** 2
                assert np.max(f) < top + 1.0e-7
                assert np.min(f) > -1 - b * expm1(8.9 * e)
        if flip:
            v, q = -v, -q
        if not peak:
            self.incoming.append((u, v, p, q))
        else:
            self.masses.append(z[5])
        self.traces.append((u, v, p, q, z[4]))
        return np.array([u, v, p, q])

    def __call__(self, Z):
        self.calls += 1
        self.zeros = 0
        self.A, t, self.eta = Z[:3]
        e, r = self.e, self.r
        # At a ratio minimum the moment identity determines beta.
        if self.ceiling is None:
            self.t = t
            self.beta = (1 - r) / (1 - r + (1 + r) ** (1 + e))
            self.M = 2 * self.beta - 1
        else:
            self.t, self.M = self.ceiling, t
            self.beta = (1 + t) / 2
        self.J = self.a**2 * (1 + (1 + self.eta) / self.t)
        self.tot = np.zeros(5)
        self.traces, self.incoming, self.masses = [], [], []
        pairs = []
        for l, h in Z[3:-2].reshape(-1, 2):
            pairs.append(tuple(self.integrate(Y) for Y in self.negative(l, h)))

        def end(state, k, m, b):
            for _ in range(k):
                state = self.integrate(self.integrate(state, True), flip=True)
            u, v, p, q = self.integrate(state, True, m)
            return [p + b * u, (q + b * v) / sqrt(self.t)]

        ans = end(pairs[0][0], self.counts[0], Z[-2], self.left)
        self.matches = []
        for x, y in pairwise(pairs):
            u, v, p, q = self.integrate(x[1], True)
            a, b, c, d = y[0]
            self.matches.append([u - a, v - b, p + c, q + d])
            ans.extend([u - a, p + c])
        ans += end(pairs[-1][1], self.counts[1], Z[-1], self.right)
        length, mean, norm, *_ = self.tot
        return np.array([length - 1, mean - 1 + r, norm - (1 + r) ** (1 + e), *ans])


class Measure(Transfer):
    """Limit passages used to precondition the finite-exponent solve."""

    def negative(self, l, r):
        assert l < r
        a, t, A, h = self.a, self.t, self.A, self.eta

        def modes(x):
            d = 1 - (t - 1) * np.sinh(x) ** 2
            return (
                np.cosh(x),
                np.sinh(x),
                a * np.sqrt(1 + h / d),
                a * a * h / (A * d**2),
            )

        def cut(q, i):
            u, v, dx, _ = modes(q)
            return np.array([u, i * v, i * v * dx, u * dx])

        u, v, dx, f = modes(l + (MGX + 1) * (r - l) / 2)
        self.tot += np.array([np.ones_like(f), -f, f, -f * v * v / t, -f * u * u]) @ (
            MGW * (r - l) / (2 * dx)
        )
        return cut(l, -1), cut(r, 1)

    def integrate(self, Y, peak=False, target=None, flip=False):
        a, t, A = self.a, self.t, self.A
        u, v, p, q = Y
        if peak:
            m = (
                2 * (v * q - u * p) / (A * (t * v * v - u * u))
                if target is None
                else target
            )
            self.tot += np.array([0.0, m, m, m * v * v / t, m * u * u])
            return np.array([u, v, p - A * m * u, q - t * A * m * v])
        if flip:
            d = np.arctanh(2 * a * (u * p - v * q) / (q * q - p * p + a * a * self.M))
        else:
            D = 1 - (t - 1) * v * v
            d = np.arcsinh(sqrt((1 + self.M) * D / self.eta))
        self.tot[0] += d / a
        c, s = np.cosh(d), np.sinh(d) / a
        sg = -1 if flip else 1
        return np.array(
            [
                c * u + s * p,
                sg * (c * v + s * q),
                c * p + a * a * s * u,
                sg * (c * q + a * a * s * v),
            ]
        )


def initial_jac(F, x):
    return np.array([(F(x + d) - F(x - d)) for d in np.eye(len(x)) * 1.0e-6]).T / 2.0e-6


def iterate(F, x, J):
    """Start with the measure Jacobian, then use rank-one updates."""
    y = F(x)
    for i in range(12):
        if max(abs(y)) < 2.0e-10:
            return x
        d = np.linalg.solve(J, -y)
        x = x + d
        nxt = F(x)
        J = J + np.outer(nxt, d) / (d @ d)
        y = nxt
    raise ArithmeticError(y)


def cap(rho, ceiling):
    (counts, z), _ = seed(rho)
    z[0] = log(0.08)
    z[1] += log(1 + 0.08 / (1 - rho))
    return advance(DATA, rho, (counts, z), ceiling)


def coeff(F):
    a, b = F.A, F.beta
    r, e = F.r, F.e
    B = F.tot[3]
    numerator = b * (1 - (1 + r) ** e) - 1
    if F.ceiling is None:
        return F.t, numerator / B
    K = (b - 1) * (1 - r) + b * (1 + r) ** (1 + e)
    return a, a * numerator / K


def verify(F, Z):
    F.check = True
    residual = max(abs(F(Z)))
    assert residual < 3.0e-9
    assert len(F.masses) == F.n
    assert len(F.incoming) == F.n + len(F.matches)
    assert min(F.masses) > 0
    assert F.zeros == F.n - 1
    assert all(min(u, v, q) > 0 for u, v, _, q in F.incoming)
    err = np.max(np.abs([*F.matches, [0.0] * 4]))
    for u, v, p, q, L in F.traces:
        J = (
            q * q / F.t
            - p * p
            - F.a**2 * (v * v / F.t - u * u)
            + F.A * F.beta * F.e * exp((1 + F.e) * L) / (1 + F.e)
        )
        err = max(err, abs(J - F.J), abs(v * v - u * u - F.M - F.beta * expm1(F.e * L)))
    r, e, b = F.r, F.e, F.beta
    moment = F.t * F.tot[3] - F.tot[4]
    err = max(err, abs(moment - (b - 1) * (1 - r) - b * (1 + r) ** (1 + e)))
    assert err < 2.0e-7, err
    assert F.tot[4] > 0 and F.tot[3] > 0
    return max(err, residual)


def run(rho, ceiling=None, slopes=False):
    args = seed(rho) if ceiling is None else cap(rho, ceiling)
    (counts, _), sol = args
    z = vector(sol, ceiling)
    G = Measure(0.0, rho, counts, sol, ceiling)
    J = initial_jac(G, z)
    assert max(abs(G(z))) < 1.0e-9
    base = coeff(G)
    print(f"measure rho={rho} ceiling={ceiling} counts={counts} value,slope", *base)
    worst = 0
    prev = np.full(2, np.inf)
    for eps in (1.0e-5, 1.0e-6):
        F = Transfer(eps, rho, counts, sol, ceiling)
        Z = iterate(F, z, J)
        worst = max(worst, verify(F, Z))
        val, slope = coeff(F)
        diff = abs(np.array([val, slope]) - base)
        assert val > base[0] and np.all(diff < 0.3 * prev)
        prev = diff
        print(
            f"eps={eps} value={val:.10f} slope={slope:.8f} max residual={worst:.3g}",
            flush=True,
        )
        if slopes:
            h = 2.0e-6
            values = []
            for r in (rho + h, rho - h):
                nearby = Transfer(eps, r, counts, sol, ceiling)
                X = iterate(nearby, Z, J)
                verify(nearby, X)
                values.append(coeff(nearby)[0])
            estimate = (values[0] - values[1]) / (2 * h)
            print(f"centered slope {estimate:.8f}, difference {estimate - slope:.3g}")
            assert abs(estimate - slope) < 3.0e-4
    return worst


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    results = [run(r, slopes=(r == 0.4)) for r in (0.05, 0.14, 0.4, 0.57, 0.72)]
    results.append(run(0.4, 39.16, True))
    print("largest matching, moment or first integral error", max(results))


if __name__ == "__main__":
    main()
