"""Signed Green matrices for principal gaps with a variation budget.

All masses are normalized to total variation one. Spectra are computed
independently of the transfer estimate between neighboring maxima.
"""
from math import exp, log, sinh, sqrt, tanh

import numpy as np
from scipy.optimize import brentq


def levels(a, periodic, sites, mass, count):
    """Finite-rank spectrum from evaluation representers."""
    s, t = sites[:, None], sites
    if periodic:
        gram = np.cosh(a*(.5-abs(s-t)))/(2*a*sinh(a/2))
    else:
        gram = (np.cosh(a*np.minimum(s, t))*np.cosh(a*(1-np.maximum(s, t)))
                / (a*sinh(a)))
    factor = np.linalg.cholesky(gram)
    eig = np.linalg.eigvalsh((factor.T*mass)@factor)
    assert eig[-count] > 0
    return 1/eig[::-1][:count]


def checks():
    rng = np.random.default_rng(14926)
    worst = 0.
    trials = 0
    groups = 0
    for q in range(1, 11):
        for periodic in ([False, True] if q % 2 == 0 else [False]):
            n = q if periodic else q+1
            sites = np.arange(n)/q
            mass = np.full(n, 1./q)
            if not periodic:
                mass[[0, -1]] /= 2
            for a in [.5, q, 4*q/3]:
                groups += 1
                target = 4*q*a/sinh(a/q)
                sharp = levels(a, periodic, sites, mass, n)
                exact = 2*q*a*np.array([tanh(a/(2*q)), 1/tanh(a/(2*q))])
                worst = max(worst, np.max(abs(sharp[[0, -1]]/exact-1)))
                assert abs((sharp[-1]-sharp[0])/target-1) < 5e-11
                for neg in [.0001, .1, .35, .5]:
                    # Near the equality support and at unrelated random sites.
                    for k in range(20):
                        if k % 2 == 0:
                            x = np.r_[sites, rng.random(n)]
                            w = np.r_[(1-neg)*mass, -neg*rng.dirichlet(np.ones(n))]
                        else:
                            x = rng.random(2*n)
                            w = np.r_[(1-neg)*rng.dirichlet(np.ones(n)),
                                      -neg*rng.dirichlet(np.ones(n))]
                        vals = levels(a, periodic, x, w, n)
                        gap = vals[-1]-vals[0]
                        rate = vals[0]*neg*tanh(a/2)/(2*a*q)
                        assert gap > target
                        assert log(gap*(1-neg)/target) >= -rate-2e-10
                        trials += 1
    assert worst < 5e-11
    print(f"peaks, {groups} spectra, largest relative error {worst:.3g}, "
          f"{trials} signed tests")


def background(a):
    """Equal positive boundary atoms against a negative constant."""
    k0 = 1+sqrt(1+a*a)
    lo = brentq(lambda k: k*k-a*a-2*k*tanh(k/2), a, k0, xtol=5e-15)
    hi = brentq(lambda k: k*k-a*a-2*k/tanh(k/2), k0, k0+2, xtol=5e-15)
    gap = 2*(hi-lo)*(hi+lo)
    return gap*sinh(a)/(4*a)


def stability():
    """Double the resolution of each small perturbation four times."""
    a = .5
    for q, periodic in [(1, False), (3, False), (4, True)]:
        n = q if periodic else q+1
        sites = np.arange(n)/q
        mass = np.full(n, 1./q)
        if not periodic:
            mass[[0, -1]] /= 2
        target = 4*q*a/sinh(a/q)
        excess = []
        for t in 2.**np.arange(-7, -12, -1):
            split = mass.copy()
            split[0] -= t
            split[1] += t
            vals = levels(a, periodic, sites, split, n)
            neg = levels(a, periodic, np.r_[sites, .5/q], np.r_[(1-t)*mass, -t], n)
            excess.append(np.array([vals[-1]-vals[0], neg[-1]-neg[0]])/target-1)
        excess = np.array(excess)
        rates = np.log2(excess[:-1]/excess[1:])
        assert np.min(excess) > 0 and np.max(abs(rates[-1]-[2, 1])) < .025
        assert np.all(5*excess[:, 1] >= 2.**np.arange(-7, -12, -1))
        print(f"q={q} periodic={periodic} excess orders {rates[-1]}")


if __name__ == "__main__":
    checks()
    stability()
    ratios = [background(a) for a in [.5, 4/3, 5., 10., 16.]]
    assert ratios[0] > ratios[1] > 1 > ratios[2] > ratios[3] > ratios[4] > 2/exp(1)
    assert abs(ratios[-1]-2/exp(1)) < .09
    print("signed competitor divided by endpoint gap", np.array(ratios))
