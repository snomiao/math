"""Fourier compression tests of the sharp periodic maxima near full mean.

The lower member requires equality of the even and odd levels and a
multiplier for their splitting. At the upper member we fix the even
branch. All gradients below come from the eigenvectors in the
compression. The comparison values come from the perturbation formulas.
"""

from functools import cache

import numpy as np
from scipy.optimize import brentq, root

P_STAR = (58 + 5 * np.sqrt(105)) / 86


def parameters(q, ratio, factor=1.0):
    """Set gamma to a multiple of its critical value."""
    gamma = factor * (q - 1) / ((q + 1) * (2 * q - 1))
    t = gamma if ratio else np.sqrt(gamma)
    L = q * q / (4 * (1 - t))
    z = L * t
    c = 1 / t if ratio else 1.0

    def D(j):
        return c * z * z / j**2 + L**2 / (q * q - j * j)

    return z, L, c, D, max(D(1), D(q - 1))


def quartic(q, ratio, p):
    """Two pure coefficients and the mixed and resonant terms."""
    z, L, c, D, M = parameters(q, ratio)

    def pure(j):
        def data(h, E):
            def d(i):
                return 1 / (i * (i + h))

            Q = (d(j) + d(-j)) / 2
            N = (d(j) ** 2 + d(-j) ** 2) / 2
            S = (d(j) ** 2 * d(2 * j) + d(-j) ** 2 * d(-2 * j)) / 4
            I = d(j) * d(-j) + d(j) * d(2 * j) + d(-j) * d(-2 * j)
            return E**3 * (2 * Q**2 + E * (Q * N - S)), I

        lower, i0 = data(0, z)
        higher, iq = data(q, L)
        C4 = higher - c * lower - M * (p - 2) * (p - 3) / 8
        if ratio:
            C4 += z * M / j**2
        b = (-(L**3) * iq + c * z**3 * i0 - M * (p - 2)) / 2
        return (C4 + b * b / (2 * (M - D(2 * j)))) / M

    C = ((4 * q * q - 14 * q + 14) * (p * p - p) + 4 * q * q - 17 * q + 17) / (
        4 * (q - 3) * (2 * q - 3)
    )
    if ratio:
        C += (q * q - 2 * q + 2) / (8 * (q - 1))
    f = phase(q, ratio, p)
    H = 0.0
    if q == 4:
        H = (2 * p - 1) * (43 * p - 29 if ratio else 43 * (p - P_STAR)) / 60
        assert abs(H - f) < 1e-11
    return pure(1), pure(q - 1), C, H


def phase(q, ratio, p):
    z, L, c, D, M = parameters(q, ratio)
    u = [0.0, 1.0]
    X = [1.0, 2 * z]
    Y = [1.0, 2 * L / (1 - q * q)]
    W = [0.0, 1.0]
    for j in range(2, q):
        x = 2 * z / j**3 * sum((2 * j - i) * u[i] * X[j - i] for i in range(1, j))
        y = (
            2
            * L
            / (j * (j * j - q * q))
            * sum((2 * j - i) * u[i] * Y[j - i] for i in range(1, j))
        )
        w = sum((p * i / j - 1) * u[i] * W[j - i] for i in range(1, j))
        f = (c * z * x - L * y) / (2 * M) - w
        if j == q - 1:
            return f
        u.append(f / (1 - D(j) / M))
        X.append(x + 2 * z / j**2 * u[j])
        Y.append(y + 2 * L / (j * j - q * q) * u[j])
        W.append(w + u[j])
    raise ValueError("The transition requires q >= 4")


def predict(q, ratio, p):
    A, B, C, H = quartic(q, ratio, p)
    s = abs(H)
    assert C > max(2 * A, 2 * B)
    if not s:
        t = (C - 2 * B) / (2 * (C - A - B))
    else:

        def stationary(r):
            return -s * r**3 + (4 * A - 2 * C) * r * r + 3 * s * r + 2 * C - 4 * B

        r = brentq(stationary, 0, 20)
        t = r * r / (1 + r * r)
    value = A * t * t + B * (1 - t) ** 2 + C * t * (1 - t) + s * t * np.sqrt(t * (1 - t))
    assert value > max(A, B)
    sign = 1 if q == 4 and not ratio and p == P_STAR else int(np.sign(phase(q, ratio, p)))
    assert abs(sign) == 1
    return t, value, sign


@cache
def basis(z, modes, points, odd):
    x = (np.arange(points) + 0.5) / points
    k = np.arange(1 if odd else 0, modes + 1)
    t = 2 * np.pi * x[:, None] * k
    f = np.sqrt(2 / (z + k * k)) * (np.sin(t) if odd else np.cos(t))
    if not odd:
        f[:, 0] /= np.sqrt(2)
    return f


def solve(
    q,
    ratio,
    p,
    rho,
    y,
    sign,
    factor=1.0,
    *,
    upper=False,
    modes=24,
    points=256,
    coef=20,
    seed=None,
):
    z, L, _, _, M = parameters(q, ratio, factor)
    k = q - 1
    phi = L if ratio else L - z
    F = basis(z, modes, points, False)
    G = basis(z, modes, points, True)
    T = np.sqrt(2) * np.cos(
        2 * np.pi * (np.arange(points) + 0.5)[:, None] / points * np.arange(1, coef + 1)
    )

    def calc(v, details=False):
        x = v[:coef]
        W = 1 + rho * (T @ x)
        u, H = np.linalg.eigh((F.T * W) @ F / points)
        t, K = np.linalg.eigh((G.T * W) @ G / points)
        j = q // 2
        A = 1 / u[-1]
        B = 1 / u[-1 - j]
        C = 1 / t[-j]
        f = A * (F @ H[:, -1]) ** 2
        g = B * (F @ H[:, -1 - j]) ** 2
        h = C * (G @ K[:, -j]) ** 2
        a = z * B / A if ratio else B - A
        b = z * C / A if ratio else C - A
        gr = a * (f - g) if ratio else A * f - B * g
        gs = b * (f - h) if ratio else A * f - C * h
        normgrad = 2 * np.expm1((p - 1) * np.log(W)) / (p - 1)
        cost = 2 * np.mean(np.expm1(p * np.log(W)) - p * (W - 1)) / (p * (p - 1))
        if upper:
            if details:
                assert B > C
                return (a - phi) * np.sqrt(2) / (rho * L)
            residual = gr * np.sqrt(2) / L - v[-1] * normgrad / (2 * rho)
            return np.r_[T.T @ residual / points, cost / rho**2 - 1]
        multiplier, sgn = v[-2:]
        grad = (gr + gs) / 2 + rho * sgn * (gr - gs)
        if details:
            assert abs(rho * sgn) < 0.5 and W.min() > 0
            return (0.5 * (a + b) - phi - M * rho * rho) / (M * rho**4)
        return np.r_[
            T.T @ (grad / M - multiplier * normgrad) / points / (2 * rho),
            cost / rho**2 - 1,
            (a - b) / (rho * L),
        ]

    if seed is None:
        if upper:
            seed = np.zeros(coef + 1)
            seed[q - 1] = -1
            seed[-1] = 1
        else:
            seed = np.zeros(coef + 2)
            seed[0] = np.sqrt(y)
            if k > 1:
                seed[k - 1] = sign * np.sqrt(1 - y)
            seed[-2] = 1

    def jac(x):
        step = 0.00002
        return np.column_stack(
            [(calc(x + i) - calc(x - i)) / (2 * step) for i in step * np.eye(len(x))]
        )

    res = root(calc, seed, jac=jac, options={"xtol": 3e-9, "factor": 0.02})
    err = max(abs(calc(res.x)))
    assert err < 2e-8 and res.x[-1 if upper else -2] > 0
    return err, res.x, calc(res.x, True)


def compare_mix():
    errors = []
    for q in [4, 6, 8, 10]:
        for ratio in [True, False]:
            for p in [1.1, 1.5, 2.0, 3.0, P_STAR] if q == 4 else [1.5, 2.0, 3.0]:
                y, value, sign = predict(q, ratio, p)
                state = None
                for rho in [0.012, 0.006, 0.003]:
                    err, state, observed = solve(q, ratio, p, rho, y, sign, seed=state)
                    power = state[0] ** 2
                    total = power + state[q - 2] ** 2
                    assert state[0] > 0 and sign * state[q - 2] > 0
                    errors.append([err, abs(y - power / total), abs(value - observed)])
    assert len(errors) == 84
    assert np.all(np.max(errors[2::3], axis=0) < [2e-8, 8e-5, 0.0015])
    print("Mixed solutions", len(errors), "residual, share, quartic")
    print(np.max(errors, axis=0))
    print(np.max(errors[2::3], axis=0))


def compare_sixth():
    p = P_STAR
    y, _, _ = predict(4, False, p)
    for rho in [0.06, 0.04, 0.03, 0.02]:
        shift = []
        for sign in [1, -1]:
            _, x, value = solve(4, False, p, rho, y, sign, modes=30, coef=22)
            assert x[0] > 0 and x[2] * sign > 0
            shift.append(value)
        difference = (shift[0] - shift[1]) / rho**2
        assert abs(difference - 0.55536500621) < 3 * rho**2
        print("Sixth-order phase difference", rho, difference)


def compare_single():
    lower = []
    higher = []
    for q in [2, 4, 6, 8, 10]:
        for ratio in [True, False]:
            for p in [1.5, 2.0, 3.0]:
                for factor in [0.5, 1.5]:
                    first = q == 2 or factor > 1.0
                    j = 1 if first else q - 1
                    for rho in [0.01, 0.0025]:
                        err, state, observed = solve(q, ratio, p, rho, float(first), 1, factor)
                        other = (
                            max(abs(state[i - 1]) for i in range(1, 21) if i % j)
                            if j > 1
                            else 0.0
                        )
                        lower.append(
                            [err, abs(1 - state[j - 1]), other, abs(observed) * rho**2]
                        )
                for rho in [0.01, 0.0025]:
                    err, state, observed = solve(q, ratio, p, rho, 0, 1, upper=True)
                    other = max(abs(state[i - 1]) for i in range(1, 21) if i % q)
                    higher.append([err, abs(1 + state[q - 1]), other, abs(observed - 1)])
    assert len(lower) == 120 and len(higher) == 60
    assert np.all(np.max(lower[1::2], axis=0) < [2e-8, 0.00012, 1e-8, 0.00033])
    assert np.all(np.max(higher[1::2], axis=0) < [2e-8, 5e-7, 1e-8, 0.0017])
    for errors in [lower, higher]:
        print("Single solutions", len(errors), "residual, amplitude, leakage, slope")
        print(np.max(errors, axis=0))
        print(np.max(errors[1::2], axis=0))


if __name__ == "__main__":
    compare_mix()
    compare_sixth()
    compare_single()
