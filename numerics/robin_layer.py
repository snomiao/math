"""Stationary Robin gaps from a collocation solve at p > 1.

This diagnostic checks two local branches. It does not prove global
minimality or validate the finite-p roots. The coefficient enclosures
come separately from robin_layer_cert.py. The only displacement used
to set the negative mass below is the leading logarithmic term.
"""

from math import log, sqrt

import numpy as np
from robin_pair import solve_case
from scipy.integrate import cumulative_trapezoid, solve_bvp, solve_ivp
from scipy.special import expit

RHO = 0.1008611908657588856
G = 5.395412422008390394
a = 0.5
b = 25.0


def limit(upper):
    return solve_case((a, 0.0, b, RHO), True, *((0.8, 2.0) if upper else (0.1, 0.05)))


def initial(upper, p, order=60):
    """Construct a starting mesh from the limiting measure and modes.

    Each atom becomes an interval of the new coordinate. Interpolate
    the cumulative mass jump there and use an initial approximation
    to the density in the new variable at the mesh points.
    """
    t, m, H, A, _, (l, r) = limit(upper)
    e = p - 1
    x = [0.0]
    energy = [0.0]
    states = []
    y = np.array([l.U, -l.Y * sqrt(t)])
    z = np.zeros(2)
    lam = np.array([A, A * t])
    s0 = np.zeros(2)

    def add(f, g, xp, dw):
        nonlocal s0
        x.extend(x[-1] + xp[1:])
        tot = np.array([dw, dw * (f[1] ** 2 / t - f[0] ** 2)])
        di = cumulative_trapezoid(tot, xp, initial=0, axis=1)
        energy.extend(energy[-1] + cumulative_trapezoid(abs(dw), xp))
        states.append(np.vstack([f, g, s0[:, None] + di])[:, 1:])
        s0 += di[:, -1]

    states.append(np.r_[y, z, s0].reshape(-1, 1))

    def atom(U, Z, amount):
        # Transfer through a delta mass in the limit reference.
        nonlocal s0
        mu = amount * np.linspace(0, 1, order)[1:]
        x.extend([x[-1]] * len(mu))
        energy.extend(energy[-1] + mu)
        g = Z[:, None] - (lam * U)[:, None] * mu
        f = U[:, None] * np.ones_like(mu)
        s = s0[:, None] + np.array([mu, mu * (U[1] ** 2 / t - U[0] ** 2)])
        states.append(np.vstack([f, g, s]))
        s0 = s[:, -1]
        return U, Z - amount * lam * U

    def free(U, Z, length):
        if length <= 0:
            return U, Z
        h = np.linspace(0, length, order)
        c, s = np.cosh(a * h), np.sinh(a * h) / a
        f = U[:, None] * c + Z[:, None] * s
        g = Z[:, None] * c + a * a * U[:, None] * s
        add(f, g, h, np.zeros_like(h))
        return f[:, -1], g[:, -1]

    y, z = atom(y, z, l.A / A)
    y, z = free(y, z, l.d)

    def rhs(x, h):
        D = 1 - (t - 1) * np.sinh(h[0]) ** 2
        return [a * np.sqrt(1 + H / D)]

    width = 1 - r.tail - l.d - r.d
    grid = np.linspace(0, width, order * 3)
    theta = solve_ivp(
        rhs,
        [0, width],
        [-l.theta],
        rtol=1e-12,
        atol=1e-13,
        t_eval=grid,
        method="DOP853",
    ).y[0]
    D = 1 - (t - 1) * np.sinh(theta) ** 2
    f = np.array([np.cosh(theta), np.sinh(theta)])
    g = a * np.sqrt(1 + H / D) * f[::-1]
    add(f, g, grid, -a * a * H / (A * D**2))
    y, z = free(f[:, -1], g[:, -1], r.d)
    y, z = atom(y, z, r.A / A)
    y, z = free(y, z, r.tail)
    X = np.array(x)
    X[-1] = 1.0
    Z = np.hstack(states)
    lab = X + np.array(energy)
    lab /= lab[-1]
    strength = (1 + m) / ((0.5 / e) ** e + (0.5) ** e)
    gamma = m - strength * (0.5 / e) ** e
    u, v = Z[:2]
    F = v * v - u * u
    delta = np.zeros_like(F)
    j = np.where((X > l.d - 1e-10) & (X < l.d + width + 1e-10))[0]
    delta[j] = gamma - strength * (a * a * H / (A * D**2)) ** e - F[j]
    for side, core, sign in [(l, 0.0, 1.0), (r, 1 - r.tail, -1.0)]:
        j = np.where(abs(X - core) < 1e-10)[0]
        M = side.A / A
        s = M * np.linspace(0, 1, len(j))[:: int(sign)]
        c = A * (t * t * side.Y**2 - side.U**2)
        L = 0 if side.tail else c * M - 2 * (0 if sign > 0 else b) * m
        phi = (M - s) * (L + c * s) / (0.5 * (1 + m))
        delta[j] = gamma + strength * (np.maximum(phi, 0.8 * e) / e) ** e - F[j]
    xk = np.where(
        (X > 1e-10) & (X < l.d - 1e-10)
        | (X > l.d + width + 1e-10) & (abs(X - 1 + r.tail) > 1e-10)
    )[0]
    jk = np.setdiff1d(np.arange(len(X)), xk)
    delta[xk] = np.interp(lab[xk], lab[jk], delta[jk])
    Z[0] = np.sqrt(u * u - delta)
    return lab, np.vstack([Z, X]), np.array([A, t, gamma, strength]), Z[0, 0]


def stationary(p, rho, upper, prev, tol, skip=2, max_nodes=20000):
    """Solve for u,v, their x derivatives, two moments, and x.

    The independent variable is (x + integral of |w|^p)/(1+R^p).
    Unknown constants are the first level, ratio and two multipliers.
    The moments impose the mean and equality of the two weighted
    squares at a stationary gap. The equation for x imposes the norm.
    """
    eps = p - 1
    if prev is None:
        x, y, par, U = initial(upper, p)
    else:
        x = np.r_[prev.x[:-1:skip], 1.0]
        y = prev.sol(x)
        par = prev.p
        U = y[0, 0]

    def bc(l, r, P):
        return np.r_[
            l[0] - U, l[2:6], r[2:4] + b * r[:2], r[4] - 1 + rho, r[5], l[6], r[6] - 1
        ]

    def speed(y, P):
        _, _, g, k = P
        u, v = y[:2]
        h = (v * v - u * u - g) / k
        ab = np.maximum(abs(h), 1e-30)
        length = 1 + (1 + rho) ** p
        xdot = length * expit(-p * np.log(ab) / eps)
        wdot = length * expit(p * np.log(ab) / eps) * np.sign(h) / ab
        return h, ab, length, xdot, wdot

    def rhs(x, y, P):
        A, t = P[:2]
        u, v = y[:2]
        *_, xdot, wdot = speed(y, P)
        return np.vstack(
            [
                y[2:4] * xdot,
                (a * a * xdot - A * wdot) * u,
                (a * a * xdot - A * t * wdot) * v,
                wdot,
                wdot * (v * v / t - u * u),
                xdot,
            ]
        )

    def jac(x, y, P):
        A, t, _, k = P
        u, v = y[:2]
        h, ab, length, xdot, wdot = speed(y, P)
        dx = -p / eps * (xdot / length) * wdot
        dw = wdot * (p / eps * xdot / length - 1) * np.sign(h) / ab
        Fy = np.zeros((7, 7, len(x)))
        Fp = np.zeros((7, 4, len(x)))
        dh = (
            np.vstack(
                [
                    y[2:4] * dx,
                    (a * a * dx - A * dw) * u,
                    (a * a * dx - A * t * dw) * v,
                    dw,
                    dw * (v * v / t - u * u),
                    dx,
                ]
            )
            / k
        )
        Fy[:, 0] = -2 * u * dh
        Fy[:, 1] = 2 * v * dh
        Fy[0, 2] = xdot
        Fy[1, 3] = xdot
        Fy[2, 0] += a * a * xdot - A * wdot
        Fy[3, 1] += a * a * xdot - A * t * wdot
        Fy[5, 0] += -2 * wdot * u
        Fy[5, 1] += 2 * wdot * v / t
        Fp[:, 2] = -dh
        Fp[:, 3] = -h * dh
        Fp[2, 0] = -wdot * u
        Fp[3, 0] = -t * wdot * v
        Fp[3, 1] = -A * wdot * v
        Fp[5, 1] = -wdot * v * v / t**2
        return Fy, Fp

    out = solve_bvp(rhs, bc, x, y, par, fun_jac=jac, tol=tol, max_nodes=max_nodes)
    A, t, _, _ = out.p
    out.bc_residual = np.max(abs(bc(out.y[:, 0], out.y[:, -1], out.p)))
    out.e = eps
    out.r = rho
    out.gap = A * (t - 1)
    gamma, k = out.p[2:]
    out.slope = (
        out.gap
        * (gamma - k * (1 + rho) ** eps)
        / (gamma * (1 - rho) + k * (1 + rho) ** p)
    )
    return out


def check(out, upper):
    """Integrate separately on each adaptive cell and compare peak heights."""
    eps = out.e
    t, m, _, A, _, (l, r) = limit(upper)
    length = 1 + (1 + out.r) ** (1 + eps)
    cells, weights = np.polynomial.legendre.leggauss(6)
    grid = out.x[:-1] + (1 + cells[:, None]) * np.diff(out.x) / 2
    widths = (weights[:, None] * np.diff(out.x) / 2).T.flatten()
    u, v, z, w, _, _, x = out.sol(grid.T.flatten())
    first, T, g, k = out.p
    h = (v * v - u * u - g) / k
    ab = np.maximum(abs(h), 1e-30)
    logw = np.log(ab) / eps
    wt = widths * length * expit((1 + eps) * logw)
    signed = wt * np.sign(h) / ab
    assert min(u) > 0 and np.sum(np.diff(np.sign(v)) != 0) == 1
    assert np.max(logw) < log(50 / eps)
    vals = [
        abs(wt.sum() - (1 + out.r) ** (1 + eps)),
        abs(signed.sum() - (1 - out.r)),
        abs(signed @ (v * v / T - u * u)),
    ]
    Hcur = (
        w * w / T
        - z * z
        - a * a * (v * v / T - u * u)
        + first * k * eps / (1 + eps) * np.exp((1 + eps) * logw)
    )
    errs = []
    for side, inc, isleft in ((l, 1, True), (r, -1, False)):
        mass = side.A / A
        c = A * (t * t * side.Y**2 - side.U**2)
        L = 0.0 if side.tail else c * mass - 2 * (0 if isleft else b) * m
        J = (x < l.d) if isleft else (x > 1 - r.d - r.tail)
        weights = np.maximum(signed[J][::inc], 0.0)
        # Compare height as a function of the fraction of one peak already passed.
        q = (np.cumsum(weights) - weights / 2) / weights.sum()
        M = np.arange(0.1, 0.99, 0.1)
        s = M * mass
        y = np.interp(M, q, eps * np.exp(logw[J][::inc]))
        pred = (mass - s) * (L + c * s) / (0.5 * (1 + m))
        errs.append(max(abs(y - pred)) / max(pred))
        if not isleft and eps > 9e-4:
            # Reproduce the two right peak panels, increasing from
            # the endpoint inward or from the interior median rightward.
            D = L + c * mass
            beta = 0.5 * (1 + m)
            if upper:
                ii = np.linspace(-0.6, 0.6, 81)
                at = np.linspace(-0.5, 0.5, 11)
                s = mass * expit(ii * D / beta)
                origin = np.interp(0.5, q, x[J][::-1])
                pos = (x[J] - origin) / eps
                curve = eps * np.exp(logw[J])
            else:
                ii = np.linspace(0, 1, 81)
                at = np.linspace(0, 0.9, 10)
                E = np.exp(ii * D / beta)
                s = mass * L * (E - 1) / (c * mass + L * E)
                pos = (1 - x[J][::-1]) / eps
                curve = eps * np.exp(logw[J][::-1])
            profile = (mass - s) * (L + c * s) / beta
            for axis, samples in ((ii, profile), (at, np.interp(at, pos, curve))):
                print(" ".join(f"({x:.5f},{y:.5f})" for x, y in zip(axis, samples)))
    gap_c = (out.gap - G / (1 - eps * log(1 / eps) / 2)) / eps
    print(
        f"upper={upper} eps={eps:.8g} nodes={len(out.x)} ratio={T:.8f}",
        f"moments={max(vals):.2g} first_integral={np.ptp(Hcur):.2g}",
        f"peaks={errs[0]:.4g},{errs[1]:.4g} C={gap_c:.6f} slope={out.slope:.6f}",
    )
    assert (1.8 < T < 2.1) if upper else (1.2 < T < 1.3)
    assert max(vals) < 2e-6 and out.bc_residual < 2e-6
    assert np.ptp(Hcur) < 0.035 and max(errs) < 0.03
    return gap_c, max(errs)


def main():
    prev = [None, None]
    for i, e in enumerate(0.001 * 0.90 ** np.arange(25)):
        d = e * log(1 / e) / 2
        r = RHO + (1 - RHO) * d
        for upper in (True, False):
            tol = 3e-5 if prev[upper] is None else 3e-7
            sol = stationary(1 + e, r, upper, prev[upper], tol)
            assert sol.success, (e, upper, sol.message)
            prev[upper] = sol
        if i % 8 == 0:
            fine = []
            for upper in (False, True):
                out = stationary(
                    1 + e, r, upper, prev[upper], 5e-8, skip=1, max_nodes=14000
                )
                # Always enforce the same moment, shape and conservation
                # checks. The optional finer mesh can reach the node limit.
                if not out.success:
                    print("Refinement stopped.", out.message)
                    out = prev[upper]
                assert abs(prev[upper].gap - out.gap) < 2e-6
                value, error = check(out, upper)
                if i == 24:
                    assert abs(value - (5.26948 if upper else 19.02438)) < 0.08
                    assert error < 0.007
                fine.append(out)
            lo, hi = fine
            change = (hi.gap - lo.gap) / (lo.slope - hi.slope)
            shift = change / e
            cost = (lo.gap + lo.slope * change - G / (1 - d)) / e
            print(
                f"First Newton correction, mass {shift:.7f}, gap {cost:.7f}", flush=True
            )
            if i == 24:
                assert abs(shift - 0.61665314) < 0.003 and abs(cost - 0.81646127) < 0.08


if __name__ == "__main__":
    main()
