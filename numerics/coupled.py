"""Independent checks for the two members of every coupled pair.

Use the Green Gram matrix for atomic data and an exact interval Schur
complement for step weights. Angle q*pi corresponds to periodic conditions
for even q and antiperiodic conditions for odd q. The eigenvalues near one
or zero are counted with multiplicity.
"""
from math import atan, ceil, cos, cosh, pi, sin, sinh, sqrt, tan, tanh

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq


def constants(a, q, p):
    cost = 2*p*a*tanh(a/(2*p)) + 4*p*a*sin(pi*q/(2*p))**2/sinh(a/p)
    return cost, tanh(a/(2*p))/(2*p*a)


def gram_levels(a, q, x, w):
    d = np.abs(x[:, None] - x)
    sign = (-1)**q
    # Two-sided exponentially decaying free kernel, summed over translates.
    gram = (np.exp(-a*d)+sign*np.exp(-a*(1-d)))/(2*a*(1-sign*np.exp(-a)))
    eig, frame = eigh(gram)
    assert min(eig) >= -1e-10*max(eig)
    frame = frame*np.sqrt(np.maximum(eig, 0))
    return np.linalg.eigvalsh(frame.T @ (w[:, None]*frame))[::-1]


def atoms(samples=100):
    rng = np.random.default_rng(7832357)
    worst, count = 0., 0
    for a in (.05, .5, 3., 10.):
        for q in range(1, 10):
            p = q + 1
            cap, gamma = constants(a, q, p)
            assert cap < a*a+(q*pi)**2
            for s in (0., .93*cap, -3*cap):
                r = sqrt(s*s+4*(cap-s)/gamma)
                pos, neg = (r+s)/2, (r-s)/2
                x = np.arange(2*p)/(2*p)
                w = np.tile([pos/p, -neg/p], p)
                levels = gram_levels(a, q, x, w)
                worst = max(worst, max(abs(levels[q-1:q+1]-1)))
                assert levels[q+1] < 0
                if q > 1:
                    assert levels[q-2] > 1
                for k in range(p+1, p+8):
                    alt_cap, alt_gamma = constants(a, q, k)
                    assert alt_cap > cap and 0 < alt_gamma < gamma
                    assert (alt_cap-s)/alt_gamma > pos*neg

                # Move each Jordan part arbitrarily, or perturb the predicted
                # support and masses. The maximum q+1 reciprocal is one.
                for _ in range(samples):
                    n = p+rng.integers(0, 3)
                    y = rng.random(2*n)
                    z = np.r_[pos*rng.dirichlet(np.ones(n)),
                              -neg*rng.dirichlet(np.ones(n))]
                    assert gram_levels(a, q, y, z)[q] <= 1+1e-7
                    count += 1
                for _ in range(samples//2):
                    scale = .05*rng.random()/p
                    y = (x+scale*rng.standard_normal(2*p)) % 1
                    z = w*np.exp(scale*rng.standard_normal(2*p))
                    z[::2] *= pos/z[::2].sum()
                    z[1::2] *= -neg/z[1::2].sum()
                    assert gram_levels(a, q, y, z)[q] <= 1+1e-7
                    count += 1
    assert worst < 1e-9
    print(f"atomic coupled pairs   max residual {worst:.3g}, {count} competitors")


def inertia(a, q, pieces):
    """Inertia at level one via exact elimination, including the twisted seam."""
    assert abs(sum(h for h, _ in pieces)-1) < 1e-12
    cells = []
    for length, w in pieces:
        v = a*a-w
        steps = max(3, ceil(2*sqrt(abs(v))*length))
        h = length/steps
        k = sqrt(abs(v))
        if v > 0:
            diag, off = k/tanh(k*h), -k/sinh(k*h)
        elif v < 0:
            assert k*h < pi
            diag, off = k/tan(k*h), -k/sin(k*h)
        else:
            diag, off = 1/h, -1/h
        cells.extend([(diag, off)]*steps)
    n = len(cells)
    mat = np.zeros((n, n))
    for i, (diag, off) in enumerate(cells):
        j = (i+1) % n
        if j == 0:
            off *= (-1)**q
        mat[i, i] += diag
        mat[j, j] += diag
        mat[i, j] += off
        mat[j, i] += off
    eig = np.linalg.eigvalsh(mat)
    assert np.min(np.abs(np.abs(eig)-1e-7)) > 5e-8
    return np.count_nonzero(eig < -1e-7), np.count_nonzero(np.abs(eig) < 1e-7)


def low_steps(a, q, s, upper):
    p = q + int(upper)

    def angle(r):
        return sqrt(r-a*a)*(.5+.5*s/r)/p

    def matching(r):
        k, b = sqrt(r-a*a), sqrt(r+a*a)
        d = .5+.5*s/r
        t, u = k*d/p, b*(1-d)/p
        if not upper:
            return cos(t/2)-k/b*sin(t/2)*tanh(u/2)
        return cos(t)*cosh(u)+(b/k-k/b)/2*sin(t)*sinh(u)-cos(q*pi/p)

    lo = max(abs(s), a*a)+1e-8
    hi = max(2*lo, 4*(p*pi)**2)
    while angle(hi) < pi:
        hi *= 2
    boundary = brentq(lambda r: angle(r)-pi, lo, hi)
    assert matching(lo) > 0 > matching(boundary)
    r = brentq(matching, lo, boundary, xtol=2e-13)
    d = .5+.5*s/r
    assert abs(matching(r)) < 1e-9
    return [(d/p, r), ((1-d)/p, -r)]*p


def high_steps(a, q, s, upper):
    if upper:
        k = (s-a*a)/(q*pi)
        length = q*pi/k
        return [(length, a*a+k*k), (1-length, a*a)]
    # All the slow rotation can take place in one flat segment.
    assert q > 1
    p = q-1
    excess = s-a*a-(q*pi)**2
    t = excess/(p*pi)
    k = q*pi+(t+sqrt(t*t+4*pi*t))/2
    length = p*pi/k
    slow = pi/(1-length)
    assert 0 < slow < k
    return [(length, a*a+k*k), (1-length, a*a+slow*slow)]


def steps():
    a = .5
    count = 0
    for q in range(1, 9):
        free = a*a+(q*pi)**2
        for upper in (False, True):
            for s in (-.75*free, 0., .8*free, 1.02*free, 2.*free):
                if not upper and q == 1 and s > free:
                    continue
                low = s < free
                pieces = (low_steps if low else high_steps)(a, q, s, upper)
                assert abs(sum(h*w for h, w in pieces)-s) < 1e-9
                negative, zero = inertia(a, q, pieces)
                assert (negative, zero) == ((q-1, 2) if upper == low
                                            else (q-1+int(upper), 1)), (q, s, upper, pieces, negative, zero)
                count += 1
    print(f"step coupled pairs     {count} inertia and mean checks")


if __name__ == "__main__":
    atoms()
    steps()
