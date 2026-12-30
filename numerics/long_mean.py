"""Check the long interval gap comparisons and resolve tiny splittings.

Two constant values on lengths R and H-R. The variable solved for is
the gap times exp(2 k (H-R)), with k the ground decay rate. Integrate
a divided difference of the upper matching equation. No near-equal
roots are subtracted in this algorithm. Independent high precision
roots are used at moderate lengths.
"""

from math import cos, exp, expm1, log, pi, sqrt, tan, tanh

import mpmath as mp
import numpy as np
from scipy.optimize import brentq


def step(H, R, V, b, n=8):
    assert H > R > 0 and V > max(0.0, b)
    L = H - R

    def level(x):
        return (1 + (x / R) ** 2) / V

    def f(x):
        k = sqrt(1 - b * level(x))
        return x * tan(x) - k * R * tanh(k * L)

    hi = pi / 2 - 1.0e-9
    if b > 0:
        hi = min(hi, R * sqrt(V / b - 1) * (1 - 1.0e-12))
    x = brentq(f, 0.0, hi, xtol=5e-21, rtol=2e-15)
    A = level(x)
    k = sqrt(1 - b * A)
    assert abs(f(x)) < 1.0e-8 and k > 0
    E = exp(-2 * k * L)
    rhs = 4 * k / (-expm1(-4 * k * L))
    nodes, weights = np.polynomial.legendre.leggauss(n)

    def derivative(dx):
        # Avoid recomputing x by subtracting one from A*V.
        z = sqrt(x * x + R * R * V * dx)
        c = sqrt(k * k - b * dx)
        y = exp(-2 * c * L)
        assert z < pi / 2
        return 0.5 * V * R * (tan(z) / z + 1 / cos(z) ** 2) + 0.5 * b / c * (
            (1 + y) / (1 - y) - 4 * c * L * y / (1 - y) ** 2
        )

    gap = rhs / derivative(0.0)
    for _ in range(20):
        d = (
            sum(
                w * derivative(0.5 * (1 + t) * E * gap)
                for w, t in zip(weights, nodes, strict=True)
            )
            / 2
        )
        g = rhs / d
        if abs(g / gap - 1) < 3.0e-15:
            assert g > 0
            return A, k, g
        gap = g
    raise ArithmeticError(gap)


def check_roots(H, R, V, b):
    a, k, g = step(H, R, V, b)
    _, _, refined = step(H, R, V, b, 16)
    assert abs(g / refined - 1) < 3e-13
    with mp.workdps(int(2 * H * k) + 55):
        L = mp.mpf(H) - R
        R, V, b = map(mp.mpf, (R, V, b))

        def level(x):
            return (1 + (x / R) ** 2) / V

        def root(f):
            def eq(x):
                z = mp.sqrt(1 - b * level(x))
                return x * mp.tan(x) - R * z * f(L * z)

            xx = mp.findroot(eq, R * mp.sqrt(a * V - 1), solver="newton")
            assert 0 < xx < mp.pi / 2
            return level(xx)

        x = root(mp.tanh)
        y = root(mp.coth)
        assert x < y
        rel = abs(float((y - x) * mp.exp(2 * L * mp.sqrt(1 - b * x))) / g - 1)
        assert rel < 2e-12
        print(f"H={H} gap {mp.nstr(y - x, 8)} scaled {g:.10f} relative error {rel:.2g}")


def peak(H, mu, e):
    # The background is subtracted also on the narrow peak.
    theta = exp(log(H) * e / (1 + e))
    P = (1 + mu) / (e ** (-e / (1 + e)) + 1 / theta)
    b = (theta * mu - P) / H
    V = b + P / e
    assert e * V ** (1 + e) + (H - e) * abs(b) ** (1 + e) <= 1 + 1e-13
    return H, e, V, b


def small():
    for mu in (0.0, 1 / 3, 9 / 11):
        rho = (1 - mu) / (1 + mu)
        target = 4 * (1 + rho) * exp(-rho)
        prev = np.inf
        for H in (800.0, 8000.0, 80000.0, 800000.0, 8000000.0):
            args = peak(H, mu, 1 / H)
            _, R, _, b = args
            A, k, g = step(*args)
            # 1-k=A*b/(1+k) even when k rounds to one.
            value = g * exp(2 * (H * A * b / (1 + k) + k * R))
            err = abs(value / target - 1)
            print(
                f"mu={mu:.7g}, H={H:.0e}, scaled gap {value:.10f} target {target:.10f}"
            )
            assert err < 0.2 * prev
            prev = err
        assert prev < 1.0e-5 and value < 4.0


def large_mu(H, p, mu):
    # Roughly constant peak on a growing but subexponential length.
    R = sqrt(p)
    delta = exp(-log(H) / p)
    sigma = (1 + mu) / 2
    V = ((1 - sigma**p) / R) ** (1 / p)
    b = (delta * mu - R * V / H) / (1 - R / H)
    assert 0 < b and b / delta < sigma and R * V**p + sigma**p <= 1 + 2.0e-10
    a, k, g = step(H, R, V, b)
    return k * (1 - R / H) - log(g) / (2 * H), a


def large():
    mu = 0.52
    for power, delta in [(0.5, 0.0), (1.0, 1 / exp(1)), (2.0, 1.0)]:
        limit = sqrt(1 - delta * mu)
        prev = np.inf
        for l in (32.0, 128.0, 512.0):
            value, a = large_mu(exp(l), l**power, mu)
            print(
                f"p=(log H)^{power}, log H={l}, first level {a:.7f}, rate {value:.7f}, limit {limit:.7f}"
            )
            if power == 1:
                d = mu * delta
                sigma = exp(log(l) / (2 * l))
                center = sqrt(1 - d * sigma)
                upper = sqrt(1 - d * sigma * exp(-log(2) / l))
                err = max(abs(value - center), abs(upper - center)) * l
                # For R=sqrt(p), x*tan(x)=R*k*tanh(k*L) forces
                # x to pi/2. Its square gives the trial's 1/p correction.
                expected = d * pi * pi / (8 * limit)
                assert (
                    value < center < upper and err < expected and expected - err < prev
                )
                prev = expected - err
                print(
                    f"log H=p, trial {value:.8f}, corrected rate {center:.8f}, angular estimate {upper:.8f}, scaled discrepancy {err:.6f}"
                )
        assert abs(value - limit) < 0.004


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    for args in [
        (5.0, 1.0, 1.25, -0.1),
        (18.0, 2.0, 0.8, 0.2),
        peak(100.0, 1 / 3, 0.01),
        peak(400.0, 0.0, 0.0025),
    ]:
        check_roots(*args)
    small()
    large()
