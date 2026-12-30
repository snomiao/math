"""A freely varying mean near the positive Neumann grid.

Integrate from a positive endpoint in distance divided by p-1. Compute
the very small negative part in logarithmic units. This is a numerical
diagnostic, with exponentially small terms dropped in the free transfer.
"""

from math import asinh, cosh, exp, log, log1p, pi, sinh, sqrt, tanh

import numpy as np
from robin_edge import Corner, Reference, iterate
from robin_passage import initial_jac
from scipy.integrate import quad, solve_ivp
from scipy.optimize import root


def constants(a):
    d = a * tanh(a / 2)
    D = a / tanh(a)
    T = (a / d) ** 2
    G = 4 * a / sinh(a)
    S = log(4 * D) - 2
    C = 4 * D * sqrt(pi) * exp(-3 * T / (1 + T)) / (a * sqrt(T * T - 1))
    return d, D, T, G, S, C


def solve(a, e, cut=46.0):
    d, D, T, G, S, _ = constants(a)
    L = log(1 / e)

    def eq(z, check=False):
        A, t, j, h = z
        k = t * j * j - 1
        assert min(h, k) > 0

        def rhs(s, X):
            u, y, b, c, l = X[:5]
            f = h * exp(l)
            return (
                e * b,
                e * c,
                (e * a * a - A * f) * u,
                (e * a * a - t * A * f) * y,
                2 * (t * c * y - b * u) / (k * exp(e * l)),
                f,
                f * (f / e) ** e,
                f * (y * y - u * u),
            )

        def stop(s, X):
            return X[4] + cut

        stop.direction = -1
        stop.terminal = True
        sol = solve_ivp(
            rhs,
            (0.0, 2 * cut / D),
            [1.0, j, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
            method="DOP853",
            rtol=1.5e-13,
            atol=2e-15,
            events=stop,
        )
        assert sol.status == 1
        u, y, b, c, _, m, n, z0 = sol.y[:, -1]
        x = 0.5 - e * sol.t[-1]
        assert x > 0
        r, s = cosh(a * x), sinh(a * x)
        V = r * u + s * b / a
        B = r * b + a * s * u
        Y = r * y + s * c / a
        W = r * c + a * s * y
        error = np.array((B / a, Y, n - 0.5, z0))
        if not check:
            return error
        u_, y_, p_, q_, l_ = sol.y[:5]
        invariant = (
            q_**2
            - p_**2
            - a * a * (y_**2 - u_**2)
            + A * k * h * np.exp(l_ * (1 + e)) / (1 + e)
        )
        residual = max(
            max(abs(error)),
            np.ptp(invariant),
            max(abs(t * y_**2 - u_**2 - k * np.exp(e * l_))),
        )
        assert residual < 4.0e-9 and V > 0 and W < 0
        nu = t * W * W / (a * a * V * V) - 1
        zero = np.arcsinh(1 / sqrt(nu)) / a
        assert 0 < zero < x and min(u_) > 0 and min(y_) > 0

        def envelope(s):
            delta = nu * sinh(a * sqrt(e) * s) ** 2
            return exp(log1p(-delta) / e) if delta < 1 else 0.0

        lim = min(zero / sqrt(e), 12 / (a * sqrt(nu)))
        mass = 2 * quad(envelope, 0.0, lim, epsabs=2.0e-14, epsrel=2.0e-13)[0]
        logN = log(mass * h) + 0.5 * L + log(V * V / k) / e
        scaled = exp(logN + log(T) / e - 0.5 * L)
        return (
            np.array((scaled, (1 - 2 * m) / e - L, ((t - 1) * A / G - 1) / e - L)),
            logN,
            residual,
            A,
            t,
        )

    start = 1 + e * (L + S)
    z = root(
        eq,
        [
            2 * d * (start + e / (1 + T)),
            T * (1 + e * (T - 1) / (1 + T)),
            1 + e * (T - 1) / (T + 1) * (1 - log(2)),
            D,
        ],
        tol=2.0e-12,
    )
    return eq(z.x, True)


def peaks(a):
    _, _, _, _, S, C = constants(a)
    target = np.array((C, S, 1 + S))
    prev = np.inf
    for e in [1e-3, 1e-4, 1e-5, 1e-6]:
        runs = [solve(a, e, cut) for cut in (46.0, 40.0)]
        value, log_mass, _, _, _ = runs[0]
        err = max(abs(target - value))
        assert err < 0.3 * prev and log_mass < 0
        assert max(abs(value - runs[1][0])) < 3e-6
        prev = err
        print(
            f"a={a:.7g}, eps={e:.0e}, log mass {log_mass:.9g}, scaled {value[0]:.9g}, largest error {err:.3g}"
        )
    assert prev < 1.3e-4


DATA = [
    (
        1.0,
        2.5049209894159635146,
        -4.19513826194955,
        -5.6782353952891,
        -3.2737568546078,
        [
            1.156003067356961,
            0.457496723355505,
            1.867564131109644,
            0.9952446286149792,
            1.05421890158251,
        ],
    ),
    (
        0.5,
        3.459339069888275151,
        -7.55423142181904,
        -15.81469619539291,
        -8.95489694097542,
        [
            1.084872567583154,
            0.800844674896674,
            0.8262766371767165,
            0.8622307287938016,
            0.9891435231213954,
        ],
    ),
    (
        0.1,
        5.27636705482841934,
        -34.68356984787175,
        -133.93701855551087,
        -86.67251446769494,
        [
            1.01873560953334,
            0.9713406406438465,
            0.1517433136786675,
            0.7548709011337208,
            0.9920046954263232,
        ],
    ),
]


class Match:
    def __init__(self, example, e):
        r, a, _, _, _, (t, M, h, x, A) = example
        self.seed = np.array([2 * a * A, t, M, h, asinh(x), 0.5, a])
        self.e = e
        F = (Reference if not e else Corner)(e, False, [t, M, h, 2 * a * A], tol=1.0e-7)
        F.a = a
        F.r = r
        F.right = 0.0
        F.delta = 0.4 * a * h / (2 * A)
        F.tol = 3.0e-13
        F.logcut = -26.0
        self.F = F

    def __call__(self, z):
        A, t, M, h, x, m, a = z
        F = self.F
        F.a = a
        v = F(np.array([A, t, M, h, -x, x, m, m]))
        self.err = max(abs(v))
        grid = 4 * a / sinh(a)
        if self.e:
            _, _, res, b, u = solve(a, self.e)
            self.err = max(res, self.err)
            grid = (u - 1) * b
        return np.r_[v[:6], (t - 1) * A * (1 + F.r) / grid - 1]


def crossing(data):
    r, a, u, v, _, _ = data
    G = Match(data, 0.0)
    x = G.seed
    J = initial_jac(G, x)
    assert max(abs(G(x))) < 1e-10
    for e in [1.0e-5, 1.0e-7]:
        F = Match(data, e)
        z = iterate(F, x, J)
        residual = max(max(abs(F(z))), F.err)
        rem = (z[-1] - a) / e - u * log(1 / e)
        assert (
            residual < 1.0e-9
            and z[-1] < a
            and abs(rem - v) < (1.0 if e > 1e-6 else 0.008)
        )
        print(
            f"rho={r}, eps={e:.0e}, tie {z[-1]:.14f}, second coefficient {rem:.9f}, target {v:.9f}, residual {residual:.2g}"
        )


def slope(data):
    r, a, u, v, w, (t, M, h, _, A) = data
    s0 = constants(a)[4]
    d = (1 + (1 + h) / t) / (2 * A * (M + r)) - 1 / tanh(a)
    prev = np.inf
    G = Match(data, 0.0)
    x = G.seed
    J = initial_jac(G, x)[:6, :6]
    for e in [1.0e-7, 1.0e-9, 1.0e-11, 1.0e-12]:
        rows = []
        for frac, tol in [(0.4, 2e-6), (0.32, 8e-7)]:
            F = Match(data, e).F
            F.radial_tolerance = tol
            F.delta *= frac / 0.4

            def resid(z, F=F):
                A, t, M, h, b, m = z
                return F(np.array([A, t, M, h, -b, b, m, m]))[:6]

            z = iterate(resid, x[:-1], J)
            err = max(abs(resid(z)))
            b = F.beta
            K = (b - 1) * (1 - r) + b * (1 + r) ** (1 + e)
            slope = (
                b / ((1 + e) * K) * (F.pos + F.neg - (1 + r) ** (1 + e) * log(1 + r))
            )
            L = log(1 / e)
            coeff = (2 / 3) * ((slope - L - s0) / d - u * (L - 1) - v) / sqrt(e)
            rows.append((coeff, err))
        err = max(abs(c / w - 1) for c, _ in rows)
        assert err < 0.5 * prev and abs(rows[0][0] - rows[1][0]) < 0.0003 * abs(w)
        assert all(t < 1.0e-10 for _, t in rows)
        prev = err
        print(
            f"e={e} target {w:.8g} scaled {rows[0][0]:.8g} {rows[1][0]:.8g} error {max(x[1] for x in rows):.3g}",
            flush=True,
        )
    assert prev < 0.002


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    for a in (0.5, 1.5, DATA[0][1], 4.0):
        peaks(a)
    for example in DATA:
        crossing(example)
        slope(example)
