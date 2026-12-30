"""First Robin pair with possibly unequal coefficients.

Check the matching and mass equations, independently transfer the
modes through the signed profiles, and test the optimality conditions
at the computed roots. This is a numerical diagnostic.
"""

from dataclasses import dataclass
from math import asinh, atanh, ceil, cosh, exp, log, sinh, sqrt, tanh

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq, least_squares


@dataclass
class Side:
    theta: float
    d: float
    A: float
    U: float
    Y: float
    tail: float
    e: float
    switch: float


def end(a, b, T, M, eta):
    tau, s, star = T - 1, sqrt(1 + M), atanh(1 / sqrt(T))
    J = a * a * (1 + (1 + eta) / T)

    def fields(t):
        u, v = cosh(t), sinh(t)
        D = max(1e-30, 1 - tau * v * v)
        k = sqrt(1 + eta / D)
        h = s * sqrt(D / eta)
        c = sqrt(1 + h * h)
        U, V, P = c * u + h * k * v, c * v + h * k * u, h * u + c * k * v
        return k, h, U, V, P

    def solve_end(e):
        def equation(t):
            k, _, U, V, P = fields(t)
            if U <= 0 or V <= 0:
                return -1.0
            return tau * V * (P + e * U / a) / k - 1

        if M == -1:

            def eq(t):
                u, v = cosh(t), sinh(t)
                D = max(0.0, 1 - tau * v * v)
                return (tau * e / a) * u * v - sqrt(D * (D + eta))

            theta = brentq(eq, 0.0, star, xtol=1e-15)
        else:
            theta = brentq(equation, -star, star, xtol=1e-15)
        k, h, U, V, _ = fields(theta)
        Y = V / sqrt(T)
        return Side(
            theta,
            asinh(h) / a,
            a * k / (tau * U * V),
            U,
            Y,
            0.0,
            e,
            J - (e**2 - a**2) * max(0.0, Y**2 - U**2),
        )

    r = solve_end(b)
    if r.switch < 0:
        e = brentq(lambda x: solve_end(x).switch, a, b, xtol=1e-14)
        r = solve_end(e)
        r.tail = (atanh(a / e) - atanh(a / b)) / a
    return r


def trial(a, b0, b1, T, M, eta):
    sides = [end(a, b, T, M, eta) for b in (b0, b1)]
    x, y = -sides[0].theta, sides[1].theta

    def weight(t):
        D = 1 - (T - 1) * sinh(t) ** 2
        return a * eta / (D * sqrt(D * (D + eta)))

    def dx(t):
        D = 1 - (T - 1) * sinh(t) ** 2
        return sqrt(D / (D + eta)) / a

    def integral(f):
        return quad(f, x, y, epsabs=5e-12, epsrel=3e-13)[0]

    A = sum(r.A for r in sides)
    B = integral(weight)
    length = sum(r.d + r.tail for r in sides) + integral(dx)
    my = sum(r.A * r.Y**2 for r in sides) - integral(
        lambda t: weight(t) * sinh(t) ** 2 / T
    )
    return sides, length, A, B, my


def endpoints(a, b0, b1, rho):
    delta = a / sqrt((a * cosh(a) + b0 * sinh(a)) * (a * cosh(a) + b1 * sinh(a)))
    pure = (1 + delta) / (1 - delta)

    def tails(l):
        return sum(max(0.0, l - atanh(a / b) / a) for b in (b0, b1) if b > a)

    L = brentq(lambda l: 2 * l + tails(l) - 1, 0, 0.5)
    C = a / tanh(a * L)
    weights = [C + min(C, b) for b in (b0, b1)]
    K = sum(weights)
    D = sum((C**2 - a**2) / w for w in weights)
    # (D-2C)*T**2+(2C-rho*K)*T+rho*K=0
    atomic = float(max(np.roots([D - 2 * C, 2 * C - rho * K, rho * K])))
    return pure, atomic, K


def solve_case(data, gap=False, frac=0.8, qi=None, eta0=None):
    """Return a ratio root or, for gap=True, one stationary candidate."""
    a, b0, b1, rho = data
    if not gap and rho == 1 and (b0 == 0 or b1 == 0):
        raise ValueError("Use the limiting ratio as rho tends to one.")
    pure, atomic, K = endpoints(*data)

    def values(z):
        t, eta = 1 + exp(z[0]), exp(z[1])
        m = (exp(z[2]) if gap else 0) - rho
        return t, m, eta

    def test(z):
        T, M, eta = values(z)
        _sides, length, A, B, my = trial(a, b0, b1, T, M, eta)
        eq = [length - 1, B / A - rho]
        if gap:
            eq.append((M + rho - (T - 1) * my / A) / (1 + M + rho))
        return eq

    high = atomic if gap else min(pure, atomic)
    start = [
        log(frac * (high - 1)),
        log((a * a + b0 + b1 + K) / (a * a)) if eta0 is None else log(eta0),
    ]
    bounds = ([-10.0, -10.0], [log(high - 1), 18.0])
    if gap:
        start.append(log((high - 1) * 0.7 if qi is None else qi))
        bounds[0].append(-9.0)
        bounds[1].append(16.0)
    out = least_squares(test, start, bounds=bounds, xtol=3e-14, gtol=3e-14, ftol=3e-14)
    z = out.x
    assert max(abs(out.fun)) < 5e-9, (data, gap, out.fun, values(z))
    T, M, eta = values(z)
    sides, _length, A, B, _my = trial(a, b0, b1, T, M, eta)
    assert 1 < T < high and A * T >= K - 1e-9
    assert sum(r.theta for r in sides) > 0
    return T, M, eta, A, B, sides


def at_ratio(data, t, guess):
    a, b0, b1, rho = data

    def F(z):
        M = exp(z[0]) - rho
        eta = exp(z[1])
        _, length, A, B, _ = trial(a, b0, b1, t, M, eta)
        return [length - 1, B / A - rho]

    out = least_squares(
        F,
        guess,
        bounds=([-15.0, -15.0], [20.0, 23.0]),
        xtol=3e-13,
        gtol=3e-13,
        ftol=3e-13,
    )
    assert max(abs(out.fun)) < 1e-8, (data, t, out.x, out.fun)
    M, eta = exp(out.x[0]) - rho, exp(out.x[1])
    sides, _length, A, B, _ = trial(a, b0, b1, t, M, eta)
    assert sum(r.theta for r in sides) > 0
    return out.x, (t, M, eta, A, B, sides)


def grid(data, factor=1.01):
    """Sample the entire first-root branch on a multiplicative grid.
    The mesh estimate is analytic. Values computed here are approximate.
    """
    t0, _, eta, A, _, _ = solve_case(data)
    _, ta, K = endpoints(*data)
    n = ceil(log((ta - 1) / (t0 - 1)) / log(factor))
    vals = [(t0, A)]
    guess = [log(0.1), log(eta)]
    for k in range(1, n):
        t = 1 + (t0 - 1) * ((ta - 1) / (t0 - 1)) ** (k / n)
        guess, cell = at_ratio(data, t, guess)
        vals.append((t, cell[3]))
    vals.append((ta, K / ta))
    ratios, first = np.array(vals).T
    assert max(np.diff(first)) < 0
    gaps = (ratios - 1) * first
    lo = min((ratios[:-1] - 1) * first[1:])
    assert min(gaps) <= factor * lo + 1e-11
    return ratios, gaps, lo


def transfer_test(data, answer):
    """Reintegrate the differential equations from the left endpoint."""
    a, b0, b1, rho = data
    T, _M, eta, A, B, (l, r) = answer
    lam = np.array([1.0, T])

    def free(f, g, d):
        c, s = cosh(a * d), sinh(a * d)
        return c * f + (s / a) * g, a * s * f + c * g

    f, g = free(np.ones(2), np.full(2, b0), l.tail)
    f, g = free(f, g - lam * l.A * f, l.d)

    def rhs(t, z):
        D = 1 - (T - 1) * sinh(t) ** 2
        W = -a * a * eta / D**2
        speed = a * sqrt(1 + eta / D)
        return np.r_[z[2:], (a * a - lam * W) * z[:2]] / speed

    out = solve_ivp(
        rhs, (-l.theta, r.theta), np.r_[f, g], rtol=2e-12, atol=3e-14, method="DOP853"
    )
    assert out.success
    f, g = free(*np.split(out.y[:, -1], 2), r.d)
    f, g = free(f, g - lam * r.A * f, r.tail)
    assert f[0] > 0 > f[1] and abs(B / A - rho) < 2e-9
    return max(abs((g + b1 * f) / (1 + abs(f))))


def main():
    worst = 0.0
    # Each line is a diagnostic, independent of the support certificates.
    for data in (
        (0.5, 0.6, 0.8, 0.1),
        (0.5, 0.6, 0.8, 0.75),
        (0.5, 0.6, 0.8, 1.0),
        (0.5, 0.0, 0.0, 9 / 11),
        (0.5, 0.0, 25.0, 0.1),
        (1.0, 10.0, 0.2, 0.7),
        (2.0, 5.0, 3.0, 1.0),
    ):
        ratio = solve_case(data)
        stationary = solve_case(data, gap=True)
        for point in (ratio, stationary):
            worst = max(worst, transfer_test(data, point))
        t, _M, _, A, _, sides = stationary
        assert not any(r.tail for r in ratio[-1])
        assert sum(r.tail > 0 for r in sides) <= 1
        assert ratio[0] < t
        print(data, f"ratio {ratio[0]:.10f}, stationary gap {A * (t - 1):.10f}")
        if data[1] == data[2] == 0:
            assert abs(ratio[0] - 5.35350366047585) < 1e-10
            assert abs(A * (t - 1) / 0.55 - 6.07082419037078) < 1e-10
    assert worst < 1e-8
    print(f"Largest normalized Robin residual {worst:.3g}")

    data = (0.5, 0.0, 25.0, 0.1)
    ts, gs, lo = grid(data)
    print("Grid points, estimated bracket", len(ts), lo, min(gs))
    assert lo < 5.40161 < min(gs) < 5.402
    prev = 1.0
    for frac, mass, eta in ((0.1, 0.05, None), (0.16, 0.27, 22.0), (0.8, 2.0, None)):
        sol = solve_case(data, True, frac, mass, eta)
        t, _, _, A, _, sides = sol
        assert transfer_test(data, sol) < 1e-8
        assert t - prev > 0.1
        prev = t
        print(
            f"Candidate T={t:.8f} gap={A * (t - 1):.8f} right tail={sides[1].tail:.8f}"
        )

    # Reproduce the polyline in the article by continuing across T.
    z = [log(0.12), log(22.0)]
    print("Sampled (ratio,gap) coordinates")
    for t in [
        1.215,
        1.21564723,
        1.216,
        1.217,
        1.218,
        1.22,
        1.23,
        1.24,
        1.25,
        1.26,
        1.28,
        1.30,
        1.33,
        1.36,
        1.36514236,
        1.38,
        1.40,
        1.45,
        1.5,
        1.54,
        1.58,
        1.62,
        1.66,
        1.70,
        1.75,
        1.80,
        1.85,
        1.90,
        1.96,
        2.01,
        2.07,
        2.13,
        2.19,
        2.24,
        2.30,
        2.36,
        2.40,
        2.45,
        2.50,
        2.55,
        2.60,
    ]:
        z, cell = at_ratio(data, t, z)
        print(f"({t:.6f},{(t - 1) * cell[3]:.6f})")


if __name__ == "__main__":
    main()
