"""Fixed negative mean with shrinking cells and arbitrarily wide level ratios.

The calculation uses the template before smoothing and face adjustment.
The exterior height enforces the mean. Inertia counts retained modes at
two trial levels around each prescribed one, with all endpoint types.
"""
from math import cos, exp, expm1, pi, sin, sqrt, tan, tanh

import numpy as np
from scipy.optimize import brentq

A = .5
ENDS = ("DD", "DN", "NN", "Robin", "periodic", "antiperiodic")


def count(lam, segments, bc):
    """Use stable hyperbolic elimination on long negative intervals."""
    n = len(segments)
    matrix = np.zeros((n+1, n+1))
    for i, (length, height) in enumerate(segments):
        b = A*A-lam*height
        k = sqrt(abs(b))
        z = k*length
        if b > 0:
            diag = k/tanh(z)
            off = -2*k*exp(-z)/(-expm1(-2*z))
        elif b == 0:
            diag, off = 1/length, -1/length
        else:
            assert 0 < z < pi
            diag, off = k*cos(z)/sin(z), -k/sin(z)
        matrix[i, i] += diag
        matrix[i+1, i+1] += diag
        matrix[i, i+1] = matrix[i+1, i] = off
    assert bc in ENDS
    if bc == "DD":
        matrix = matrix[1:-1, 1:-1]
    elif bc == "DN":
        matrix = matrix[1:, 1:]
    elif bc == "Robin":
        matrix[0, 0] += .4
        matrix[-1, -1] += .7
    elif bc in ("periodic", "antiperiodic"):
        sign = 1 if bc == "periodic" else -1
        matrix[0, 0] += matrix[n, n]
        matrix[0, n-1] += sign*matrix[n, n-1]
        matrix[n-1, 0] = matrix[0, n-1]
        matrix = matrix[:-1, :-1]
    return np.count_nonzero(np.linalg.eigvalsh(matrix) < 0)


def profile(L, targets, beta):
    n = len(targets)
    eps = L/(4*targets[-1])
    b = beta*eps/4
    d = 8*L**(-.25)
    width = eps/sqrt(L*b)
    assert 0 < width < d < 1/(2*n)
    heights = []
    for t in targets:
        kappa = sqrt(A*A+b*t)
        z = brentq(lambda x: x*tan(x)-width*kappa, 0., 1.,
                   xtol=1e-15, rtol=1e-15)
        heights.append(((z/width)**2+A*A)/t)
    assert 2*max(heights)*targets[-1] < (pi/(2*width))**2
    assert max(heights) < beta
    inside = 2*width*sum(heights)-2*n*(d-width)*b
    outer = (beta+inside)/(1-2*n*d)
    length = (1-2*n*d)/(n+1)
    segments = [(length, -outer)]
    for v in heights:
        segments += [(d-width, -b), (2*width, v), (d-width, -b), (length, -outer)]
    assert abs(sum(s for s, _ in segments)-1) < 1e-13
    assert abs(sum(s*w for s, w in segments)+beta) < 1e-13
    assert max(abs(w) for _, w in segments) == outer
    return segments, outer


def check():
    runs = 0
    for beta in (.6, 1.):
        for kind in ("wide", "near"):
            previous = np.inf
            for L in (1e9, 1e11, 1e13):
                targets = [L, 16*L, 100*L] if kind == "wide" else [L, L+8, 49*L]
                segments, outer = profile(L, targets, beta)
                assert beta < outer < previous
                previous = outer
                for bc in ENDS:
                    for i, target in enumerate(targets):
                        slack = max(.5, 5e-12*target)
                        if kind == "near" and i < 2:
                            slack = 2.
                        assert count(target-slack, segments, bc) == i
                        assert count(target+slack, segments, bc) == i+1
                        runs += 1
                print(f"mean {-beta:4.1f}, {kind}, L={L:.0e}, sup excess {outer-beta:.6g}")
    print(f"{runs} bracket checks for the negative-mean templates")


if __name__ == "__main__":
    check()
