"""Independent quadrature for the first correction to the Dirichlet ratio.

The unknowns are the free slope parameter and the logarithmic height
of the positive part in the scalar peak equation. Compute its norm in
two ways, by integrating the energy and by the stationarity condition.
All input data are dimensionless. q is the conjugate norm exponent.
"""

from math import asinh, atanh, exp, inf, log, pi, sqrt, tanh

import numpy as np
from scipy.optimize import brentq, root
from scipy.special import betaln, roots_legendre

nodes, weights = roots_legendre(128)


def data(a, b, s):
    if b == inf:
        x0, j = .5, 2
    elif b > a/tanh(a):
        x0, j = (1-atanh(a/b)/a)/2, 1
    else:
        x0, j = 0., 1
    L = a/tanh(a*(1-x0))
    sigma = min(b/L, 1.) if not x0 else 1.
    h = 0. if sigma == 1 else (1-sigma)*log(1-sigma)
    correction = 1.5+s/(1+s)*(log(L)-2+(2*log(2)-h)/(1+sigma))
    return j, L, L*(1+sigma), correction


def arc(a, b, q, L, nu):
    """Length, integral of v^2, U^q, and v^2 U^(q-1) on a side."""
    k = sqrt(L**2-a*a)

    def partial(y):
        v2 = 1-nu*y*y
        return L**2*(-np.expm1(q*np.log1p(-y*y)))-a*a*nu*y*y-b*b*v2

    # The outer piece is free if the boundary value is below the cut.
    bottom, top = 0., sqrt(1-nu)
    if b == 0:
        return np.array([0., 0., 0., 0., 1.])
    if b == inf:
        end = 1.
    elif (b*b-a*a)*(1-nu) >= k*k:
        end = 1.
        bottom = k/sqrt(b*b-a*a)
    else:
        end = brentq(partial, 0., np.nextafter(1., 0.), xtol=1e-14)
        bottom = top = sqrt(1-nu*end**2)
    length = (asinh(a*top/k)-asinh(a*bottom/k))/a
    moment = (top*sqrt(a*a*top*top+k*k) -
              bottom*sqrt(a*a*bottom*bottom+k*k) - k*k*length)/(2*a*a)
    result = np.array([length, moment, 0., 0., bottom])
    # y=sqrt(1-U) removes the square root singularity at the peak.
    cut = min(end, 6/sqrt(q))
    for left, right in [(0., cut), (cut, end)]:
        if left >= right:
            continue
        y = left + (right-left)*(1+nodes)*.5
        v2 = 1-nu*y*y
        logu = np.log1p(-y*y)
        W = -L**2*np.expm1(q*logu)-a*a*nu*y*y
        assert np.min(W) > 0
        mass = weights*(right-left)*.5*nu*y/np.sqrt(v2*W)
        result[:4] += [mass.sum(), mass @ v2, mass @ np.exp(q*logu),
                       mass @ (v2*np.exp((q-1)*logu))]
    return result


def verify(a, b, s, q):
    j, L, B, correction = data(a, b, s)

    def trial(y, details=False):
        lam, tau = y
        c = 1+s*exp(tau/q)
        nu = (c-1)/c
        left = arc(a, b, q, lam, nu)
        right = arc(a, inf, q, lam, nu)
        length, moment, J, peak, vb = left+right
        residual = [length-1, exp(tau)*(J+q*peak/nu)-1]
        if not details:
            return residual
        V = lam**2*(exp(-tau)-J)
        energy = (lam**2-a*a)*length+2*a*a*moment-lam**2*J
        if b != inf:
            energy += b*vb**2
        assert V > 0 and abs(energy/V-1) < 2e-9, (V, energy)
        C = exp(betaln(.5, 1+q/2))/2
        quotient = c*V*(1-exp(tau)*J)*pi/(2*(1+s)*B*q*C*C)
        assert j in (1, 2)
        return q*(quotient-1)

    solved = root(trial, [L, log(L**2/B)], tol=2e-11)
    assert max(abs(v) for v in trial(solved.x)) < 1e-10, solved
    value = trial(solved.x, True)
    return value-correction


def main():
    largest = 0.
    for a, s in [(.5, .25), (.5, .5), (2., .8)]:
        h = a/tanh(a)
        for b in [0., .4*h, h, 1.6*h, inf]:
            err = [verify(a, b, s, q) for q in [128, 512, 2048, 8192]]
            print(f"a={a:g} s={s:g} b={b:.5g}", *(f"{x:.6g}" for x in err))
            assert abs(err[-1]) < 2.5e-4
            largest = max(largest, abs(err[-1]))
    print("Largest final difference quotient error", largest)


if __name__ == "__main__":
    main()
