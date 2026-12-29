"""Prescribed Dirichlet ratio, mean and L1 cost.

Discretize smooth bumps by Gauss--Legendre quadrature in local coordinates.
The right endpoint is represented by its distance to 1, which may be much
smaller than machine precision. The spectral matrix uses a correlation
factorization of the positive Dirichlet kernel before inserting signed masses.
"""
from dataclasses import dataclass

import numpy as np
from scipy.linalg import eigvalsh
from scipy.optimize import brentq
from scipy.special import roots_legendre


@dataclass(frozen=True)
class Case:
    a: float
    m: int
    n: int
    ratio: float
    mean: float  # w in -u''+a^2 u=lambda w u
    cost: float


def gram(a, left, right):
    """Stable even when some x and 1-x cannot round-trip in float64."""
    return (np.sinh(a*np.minimum.outer(left, left))
            * np.sinh(a*np.minimum.outer(right, right))/(a*np.sinh(a)))


def trials(case, order):
    a, m, n, R = case.a, case.m, case.n, case.ratio
    pos = (case.cost+case.mean)/2
    neg = (case.cost-case.mean)/2
    assert 0 < m < n and 1 < R and min(pos, neg) > 0
    # Geometric spacing makes the normalized evaluations close to orthogonal.
    q = min(.03, (R-1)/(12*(R+1)))
    centres = .16*q**(2*np.arange(n))
    masses = 1/np.diag(gram(a, centres, 1-centres))
    scale = .4*pos/masses.sum()
    guard = min(.001*centres[-1], .01*q*scale/case.cost)

    def weights(k):
        active = scale*masses*(np.arange(n) < k)
        return np.r_[active, pos-active.sum(), -neg]

    # Probability bump proportional to exp(-1/(1-u^2)) on (-1,1).
    nodes, quadrature = roots_legendre(order)
    quadrature *= np.exp(-1/(1-nodes**2))
    quadrature /= quadrature.sum()
    coords = np.r_[centres, guard, guard][:, None]*(1+5e-4*nodes)
    left, right = coords.copy(), 1-coords
    left[-1], right[-1] = 1-coords[-1], coords[-1]
    assert np.all(left[:-1] < .5) and np.all(right[-1] < .5)
    K = gram(a, left.ravel(), right.ravel())
    diagonal = np.diag(K).copy()
    root = np.sqrt(diagonal)
    corr = K/root[:, None]/root
    factor = np.linalg.cholesky(corr)
    assert np.max(abs(factor @ factor.T-corr)) < 2e-12

    def matrix(k):
        signed = (weights(k)[:, None]*quadrature).ravel()
        assert abs(signed.sum()-case.mean) < 1e-12*case.cost
        assert abs(abs(signed).sum()-case.cost) < 1e-12*case.cost
        return factor.T @ ((signed*diagonal/scale)[:, None]*factor)

    A, B = matrix(m), matrix(n)

    def levels(t):
        mat = (1-t)*A+t*B
        r = eigvalsh(mat, subset_by_index=[len(mat)-n, len(mat)-1])[::-1]
        return r[m-1], r[n-1]

    return levels


def check(case):
    f = trials(case, 20)
    R = case.ratio

    def residual(t):
        earlier, later = f(t)
        return earlier-R*later

    assert residual(0) > 0 > residual(1)
    t = brentq(residual, 0, 1, xtol=1e-14)
    a, b = f(t)
    u, v = trials(case, 44)(t)
    assert min(a, b, u, v) > 0
    return abs(a/b-R)/R, abs(u/v-R)/R


def main():
    cases = [
        Case(a, m, n, r, h, abs(h)+excess)
        for a in (.5, 2.)
        for m, n, r in ((1, 2, 1.05), (1, 3, 3.), (2, 4, 1.5), (3, 5, 7.))
        for h, excess in ((-.75, .01), (0., 2.), (.75, .01))
    ]
    fitted, refined = np.max([check(c) for c in cases], axis=0)
    assert fitted < 1e-10 and refined < 1e-6
    print(f"Dirichlet ratios       {len(cases)} cases, max relative errors "
          f"{fitted:.3g} fitted, {refined:.3g} refined")


if __name__ == "__main__":
    main()
