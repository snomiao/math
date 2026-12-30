"""Joint gap and ratio bounds at fixed sign masses.

Use units in which the background is one. L is the length of a
Neumann interval or half the period. Masses are per half-period.
A normalized pair has reciprocal levels T and -1.
"""
from dataclasses import dataclass
from math import asinh, cosh, sinh, sqrt, tanh

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq


@dataclass(frozen=True)
class Trial:
    T: float
    L: float
    C: float
    P: float
    N: float
    j: float = 0
    r2: float = 1
    x: float = 0

    @property
    def cost(self):
        return self.C * self.P - self.N


def atom(T, L, C):
    s = (T - 1) * tanh(L)
    p = (s + sqrt(s*s + 4*T)) / 2
    return Trial(T, L, C, p, T/p, x=L)


def critical(T, L):
    n = atom(T, L, 1).N
    return 1 + (1 + n*n/T) * sinh(L)**2


def cut(T, C, k):
    # k = 1 / j. Return tan(theta) and 1 - sin(theta)^2 / c.
    q = sqrt(C - 1)
    b = sqrt(1 + C*k*k)
    d = (1 + T) * q * b
    e = (d + sqrt(d*d + 4*T)) / 2
    t = (e - q/b) / (1 + e*q/b)
    return t, (T-t*t) / (T*(1+t*t))


def factors(T, r2, y):
    t = y*y
    g = sqrt(T / ((r2+t)*(1 + T*(1-r2)+t)))
    return g*(1-r2)/(1+t), g*(1+t)


def support(T, L, C):
    """Minimize CP-N among pairs with specified reciprocal levels."""
    assert T > 0 and C > 1 and L > 0
    if C >= critical(T, L):
        return atom(T, L, C)
    right = brentq(lambda k: cut(T, C, k)[1], 0, 2+sqrt(T), xtol=3e-15)

    def length_error(k):
        if k == 0:
            return -L
        j = 1/k
        d = cut(T, C, k)[1]
        r2 = 1 - (1+j*j)*d
        if r2 <= 0:
            return -L
        x = asinh(sqrt((C-1)/(1+j*j)))
        return L-x-quad(lambda y: factors(T, r2, y)[0], 0, j, epsabs=1e-13,
                        epsrel=1e-13)[0]

    k = brentq(length_error, 0, right, xtol=3e-15)
    j = 1/k
    t, d = cut(T, C, k)
    r2 = 1-(1+j*j)*d
    x = asinh(sqrt((C-1)/(1+j*j)))
    n = quad(lambda y: factors(T, r2, y)[1], 0, j,
             epsabs=2e-13, epsrel=1e-13)[0]
    p = T*(t*tanh(x)+j)/(t+j*tanh(x))
    return Trial(T, L, C, p, n, j, r2, x)


def ratio(L, C):
    """Sharp upper ratio for prescribed N/P = C > 1."""
    ta = threshold(L, C)
    if 2*tanh(L)**2 <= 1-1/C:
        return atom(ta, L, C)
    hi = 2
    while support(hi, L, C).cost < 0:
        hi *= 2
    T = brentq(lambda v: support(v, L, C).cost, ta, hi, xtol=3e-14)
    return support(T, L, C)

def shoot(w):
    """Solve at both levels from their negative ends with unit amplitude."""
    T, j = w.T, w.j

    def rhs(y, f):
        h, n = factors(T, w.r2, y)
        u, du, v, dv = f
        return h*du, (h+n/T)*u, h*dv, (h-n)*v

    if j:
        sol = solve_ivp(rhs, (0, j), (1, 0, 1, 0), method="DOP853",
                        atol=1e-14, rtol=1e-13)
        assert sol.success and np.min(sol.y[::2]) > 0
        f = sol.y[:, -1]
    else:
        f = [1, w.N/T, 1, -w.N]
    mat = np.array([[cosh(w.x), sinh(w.x)], [sinh(w.x), cosh(w.x)]])
    u, du = mat @ f[:2]
    v, dv = mat @ f[2:]
    assert u > 0 and v > 0
    return max(abs(T*du/u-w.P), abs(dv/v+w.P)) / w.P


def samples():
    hi = 0
    count = 0
    for T in (.2, .55, 1, 1.8, 5):
        for L in (.25, .5, 1, 1.5):
            c0 = critical(T, L)
            P, S = np.inf, -np.inf
            for b in (.001, .025, .2, .55, .9, .999, 1.01):
                c = 1 + b*(c0-1)
                w = support(T, L, c)
                hi = max(hi, shoot(w))
                assert w.P < P and w.P - w.N > S
                P, S = w.P, w.P-w.N
                step = 1e-5*(c-1)
                slope = (support(T, L, c+step).cost
                         - support(T, L, c-step).cost) / (2*step)
                assert abs(slope/P-1) < 2e-5
                count += 1
    print(count, "supporting lines, worst relative shooting mismatch", hi)
    assert hi < 2e-9


def grids():
    """Check both supporting inequalities for random finite measures."""
    rng = np.random.default_rng(1247)
    smallest = np.inf
    for i in range(160):
        L = rng.uniform(.2, 1.1)
        n = int(rng.integers(2, 13))
        x = np.sort(rng.uniform(0, 2*L, n))
        dist = np.abs(x[:, None]-x[None, :])
        g = np.cosh(L-dist)/(2*sinh(L))
        m = rng.uniform(.3, 1.7, n)
        k = int(rng.integers(1, n))
        m[:k] *= -1
        v = np.linalg.cholesky(g)
        eig = np.linalg.eigvalsh(v.T @ (m[:, None]*v))
        for a, b, weights in [(eig[-1], -eig[0], m), (-eig[0], eig[-1], -m)]:
            t = a / b
            c = 1+(critical(t, L)-1)*rng.uniform(.2, 1.2)
            value = support(t, L, c).cost
            p = sum(weights[weights > 0])/(2*b)
            n0 = -sum(weights[weights < 0])/(2*b)
            diff = c*p-n0-value
            smallest = min(diff, smallest)
    print("320 random Green matrix inequalities, least slack", smallest)
    assert smallest > -2e-10


def threshold(L, ratio):
    d = (ratio-1)/(sqrt(ratio)*tanh(L))
    return (2/(d+sqrt(4+d*d)))**2


def gaps(L, sigma, p, n, T):
    """Gap interval for p > n. Half-length L and scale sigma as in the text."""
    assert p > n > 0 and T > 0
    C, q = p/n, 1/T
    qa = threshold(L, C)
    at = atom(q, L, C)

    def residual(c):
        if c == 1:
            return 1-C
        w = support(q, L, c)
        return w.N/w.P-C

    assert residual(C) >= -1e-10
    if abs(residual(C)) < 3e-12:
        lower = upper = support(q, L, C).P
    else:
        c1 = brentq(residual, 1, C, xtol=2e-15)
        upper = support(q, L, c1).P
        if abs(q-qa) < 5e-13:
            lower = at.P
        elif q > qa:
            c2 = brentq(residual, C, critical(q, L), xtol=2e-15)
            lower = support(q, L, c2).P
        else:
            def rev(c):
                if c == 1:
                    return 1-C
                w = support(T, L, c)
                return w.P/w.N-C

            c2 = brentq(rev, 1, critical(T, L), xtol=2e-15)
            lower = q*support(T, L, c2).N
    return np.array([lower, upper]) * (1+T)*sigma/n


def joint():
    L, sigma, p, n = .5, .5, 1.1, 1.
    tmin = 1/ratio(L, p/n).T
    ta = 1/threshold(L, p/n)
    print("joint sample, minimum ratio and gap at atom ratio", tmin, ta)
    for T in [tmin, tmin+.0005, tmin+.002, 1.08, 1.085, 1.095,
              1.11, 1.13, 1.16, 1.19, 1.21, ta, 1.25, 1.28,
              1.32, 1.37, 1.42, 1.47, 1.52, 1.56, 1.6]:
        z1, z2 = gaps(L, sigma, p, n, T)
        assert z2 >= z1 >= (1+ta)*sigma/sqrt(ta*p*n)-1e-10
        print(f"point {T:.9f} {z1:.9f} {z2:.9f}")


if __name__ == "__main__":
    joint()
    samples()
    grids()
    for L in (.25, .5, 1):
        for C in (1.02, 1.1, 1.25, 1.5, 2, 3):
            w = ratio(L, C)
            assert abs(w.cost) < 2e-10 and shoot(w) < 2e-9
            print(f"L={L:g} N/P={C:g} ratio={w.T:.11f} contact={L-w.x:.9f}")
