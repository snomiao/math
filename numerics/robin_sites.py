"""The unequal Robin ratio at positive mass, including an Arb enclosure.

The search uses the common residual at a fixed value of the ratio.
Check the roots against a direct generalized eigensolve and perturb
the optimal mass distribution by negative interior atoms.
"""

import numpy as np
from flint import arb, ctx
from scipy.linalg import eigvalsh
from scipy.optimize import brentq


def affine(a0, a1, n, z):
    """Thomas elimination for both coefficients of the affine solution."""
    d = [1]+[2]*(n-2)+[1]
    upper, slope, intercept = [], [], []
    for i in range(n-1):
        left, right = z/d[i], z/d[i+1]
        diag = 2-left-right
        c, f = 1, left*a0 if i == 0 else 0
        if i == n-2:
            f += right*a1
        if i:
            diag -= left*upper[-1]
            c += left*slope[-1]
            f += left*intercept[-1]
        assert diag > 0
        upper.append(right/diag)
        slope.append(c/diag)
        intercept.append(f/diag)
    for i in reversed(range(n-2)):
        slope[i] += upper[i]*slope[i+1]
        intercept[i] += upper[i]*intercept[i+1]
    return slope, intercept


def solve(a, b0, b1, n):
    def lengths(z):
        c, d = (np.array(t) for t in affine(b0, b1, n, z))
        k0 = max((a-d)/c)
        k1 = max((a/np.tanh(a/(n-1))-d)/c)+1
        # The change of variable avoids evaluating at the singular end.
        def excess(k):
            v = c*k+d
            if min(v) <= a:
                return float('inf')
            return np.arctanh(a/v).sum()-a

        k = brentq(excess, k0-1, k1, xtol=1e-14)
        C = c*k+d
        D = np.r_[b0, C]+np.r_[C, b1]
        R = D.copy()
        R[1:-1] /= 2
        F = C**2-a**2-z*R[:-1]*R[1:]
        assert np.ptp(F) < 2e-8
        return F[0], np.arctanh(a/C)/a, D

    delta = brentq(lambda t: lengths(t*t)[0], 0., 1-1e-6, xtol=1e-14)
    _, ell, D = lengths(delta**2)
    w = D/sum(D)
    return (1+delta)/(1-delta), np.r_[0., np.cumsum(ell)], w


def ratio(a, b0, b1, x, w):
    k = np.argsort(x)
    h = np.diff(x[k])
    C, S = a/np.tanh(a*h), a/np.sinh(a*h)
    D = np.r_[b0, C]+np.r_[C, b1]
    stiffness = np.diag(D)-np.diag(S, 1)-np.diag(S, -1)
    eig = eigvalsh(np.diag(w[k]), stiffness)
    pos = eig[eig > 0]
    return pos[-1]/pos[0]


def test():
    rng = np.random.default_rng(412783)
    err = 0
    for a, b0, b1 in ((.5, 0., 0.), (.5, .6, .8), (1.8, 0., 4.), (2., 20., .25)):
        for n in (2, 3, 4, 6, 12):
            t, x, w = solve(a, b0, b1, n)
            err = max(err, abs(x[-1]-1), abs(t/ratio(a, b0, b1, x, w)-1))
            if b0 == b1 == 0:
                err = max(err, abs(t*np.tanh(a/(2*n-2))**2-1))
            neg = (x[:-1]+x[1:])/2
            signed = ratio(a, b0, b1, np.r_[x, neg], np.r_[w, np.full(n-1, -1e-5/(n-1))])
            assert 0 < 1-signed/t < .01
            for _ in range(12):
                y = np.r_[0., np.sort(rng.uniform(.01, .99, n-2)), 1.]
                masses = rng.uniform(.01, 1., n)
                assert ratio(a, b0, b1, y, masses) > t
    assert err < 5e-10
    print(f"20 endpoint checks, 240 comparisons, max error {err:.3g}")


def enclosure(T):
    a, b0, b1, n = arb(1)/2, arb(3)/5, arb(4)/5, 6
    z = ((T-1)/(T+1))**2
    c, d = affine(b0, b1, n, z)

    def data(k):
        C = [u*k+v for u, v in zip(c, d)]
        assert all(v > a for v in C)
        l = [(a/v).atanh()/a for v in C]
        D = [p+q for p, q in zip([b0]+C, C+[b1])]
        R = D[:1]+[p/2 for p in D[1:-1]]+D[-1:]
        res = [v**2-a**2-z*p*q for v, p, q in zip(C, R, R[1:])]
        return sum(l)-1, l, [w/sum(D) for w in D], res

    lo = max(((a-v)/u).mid() for u,v in zip(c, d))+arb('1e-10')
    hi = arb(100)
    assert data(lo)[0] > 0 and data(hi)[0] < 0
    for _ in range(145):
        mid = ((lo+hi)/2).mid()
        f = data(mid)[0]
        if f > 0:
            lo = mid
        else:
            assert f < 0
            hi = mid
    return data(lo.union(hi))


def main():
    test()
    ctx.prec = 320
    lo, hi = arb(60), arb(100)
    for _ in range(95):
        mid = ((lo+hi)/2).mid()
        f = enclosure(mid)[-1]
        if all(t > 0 for t in f):
            lo = mid
        else:
            assert all(t < 0 for t in f)
            hi = mid
    assert all(t > 0 for t in enclosure(lo)[-1])
    assert all(t < 0 for t in enclosure(hi)[-1])
    reported = arb("66.940087977571076241726200133")
    assert abs(lo.union(hi)-reported) < arb("8e-28")
    print("Ratio", lo.union(hi).str(30))


if __name__ == "__main__":
    main()
