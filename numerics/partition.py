"""One-level Robin partition, boundary transitions and equality spectra."""
from math import atanh, inf, isinf, tanh

import numpy as np
from scipy.optimize import brentq


def shift(a, b):
    return 0. if isinf(b) else (atanh(a/b)/a if b > a else inf)


def grid(a, j, left, right):
    d0, d1 = shift(a, left), shift(a, right)
    assert j >= 2 or d0 == 0 or d1 == 0

    def length(d):
        return 2*(j-1)*d+max(0., d-d0)+max(0., d-d1)
    d = brentq(lambda t: length(t)-1, 0., 1., xtol=1e-16)
    k = a/tanh(a*d)
    x = max(0., d-d0)+2*d*np.arange(j)
    w = np.full(j, 2*k)
    w[0] -= max(0., k-left)
    w[-1] -= max(0., k-right)
    cost = 2*(j-1)*k+min(k, left)+min(k, right)
    assert abs(w.sum()/cost-1) < 2e-13
    assert abs(1-x[-1]-max(0., d-d1)) < 2e-13
    return x, w, cost


def edge(a, b, t):
    if isinf(b):
        return a/np.tanh(a*t)
    return a*(b+a*np.tanh(a*t))/(a+b*np.tanh(a*t))


def masses(a, left, right, x):
    """Minimum energy for each unit peak for arbitrary sites and midpoint cuts."""
    cost = np.zeros(len(x))
    cost[0] += edge(a, left, x[0])
    cost[-1] += edge(a, right, 1-x[-1])
    side = a/np.tanh(a*np.diff(x)/2)
    cost[1:] += side
    cost[:-1] += side
    return cost


def green(a, left, right, x):
    def f(b, t):
        if isinf(b):
            return np.sinh(a*t)/a, np.cosh(a*t)
        return np.cosh(a*t)+b/a*np.sinh(a*t), a*np.sinh(a*t)+b*np.cosh(a*t)

    u, p = f(left, .5)
    v, q = f(right, .5)
    U = f(left, np.minimum.outer(x, x))[0]
    V = f(right, 1-np.maximum.outer(x, x))[0]
    return U*V/(u*q+v*p)


def check():
    rng = np.random.default_rng(721)
    worst = 0.
    count = 0
    for a in [.5, 1.5, 4.]:
        for j in [1, 2, 3, 6, 12]:
            ends = [(inf, v) for v in [0., .8*a, a, 2*a, 15*a, inf]]
            if j > 1:
                b = a/tanh(a/(2*(j-1)))
                ends += [(0., 0.), (.5*a, a), (.01, 40*a), (3*b, 2*b),
                         (b, b), (b*(1-1e-4), b), (b*(1+1e-4), b)]
            for left, right in ends:
                x, w, cost = grid(a, j, left, right)
                assert np.max(abs(masses(a, left, right, x)/w-1)) < 1e-10
                for _ in range(15):
                    trial = np.sort(rng.uniform(0., 1., j))
                    assert masses(a, left, right, trial).sum() >= cost-1e-10
                cuts = (x[:-1]+x[1:])/2
                for factor in ([0., .3, 1.2] if j > 1 else [0.]):
                    # At a Dirichlet end a negative mass contributes the zero form.
                    sites = x
                    weight = w
                    if factor and j > 1:
                        neg = rng.uniform(.2, 1., j-1)
                        sites = np.r_[x, cuts]
                        weight = np.r_[w, -factor*cost*neg/neg.sum()]
                    L = np.linalg.cholesky(green(a, left, right, sites))
                    spectrum = np.linalg.eigvalsh((L.T*weight) @ L)
                    assert (spectrum > 0).sum() == j
                    worst = max(worst, abs(spectrum[-j]-1))
                    count += 1
    assert worst < 1e-10
    print(f"Robin grid, {count} spectra, largest level-one residual {worst:.3g}")



def ground_checks():
    """Direct two-point Green tests of the Robin ground-state reduction."""
    rng = np.random.default_rng(714)
    count, worst = 0, 0.
    for a in [.5, 1., 2.]:
        # Choose coefficients on either side of the location transition.
        for b, c in [(0., 0.), (0., a), (.7*a, .8*a), (.1*a, 4*a),
                     (a, a), (a, 3*a), (1.01*a, 1.01*a),
                     (1.4*a, 1.6*a), (10*a, 10*a), (5*a, 8*a)]:
            for N in [.03, .5, 2., 10.]:
                x = 0. if b <= a else max(0., 1+shift(a, c+N)-shift(a, b))/2
                P = edge(a, b, x)+edge(a, c+N, 1-x)
                if x > 0:
                    assert P > 2*a
                    cubic = (np.exp(2*a)*(b+a)*(c+N+a)*(P-2*a)**2 /
                             ((b-a)*(c+N-a)*(P+2*a)**2))
                    assert abs(cubic-1) < 1e-10

                def score(x, y):
                    G = green(a, b, c, np.array([x, y]))
                    return P*(G[0, 0]-N*G[0, 1]**2/(1+N*G[1, 1]))
                worst = max(worst, abs(score(x, 1.)-1))
                for u, v in rng.uniform(size=(40, 2)):
                    assert score(u, v) <= score(u, float(v >= u))+1e-12
                    assert score(u, float(v >= u)) <= 1+1e-12
                if b == c:
                    assert abs(score(1-x, 0.)-1) < 1e-12
                count += 1
    assert worst < 1e-11
    print(f"Robin first level, {count} cases, largest Green residual {worst:.3g}")

if __name__ == "__main__":
    ground_checks()
    check()
