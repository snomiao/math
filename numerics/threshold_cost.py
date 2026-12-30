"""Blow-up of the exact norm for a ratio near its open threshold.

The zero-mean threshold is computed independently in the angle
coordinate. At the singular full cut use v=sin(theta) to remove
the endpoint square root. Compare with the two-mass tangencies.
"""
from math import pi, sqrt

import numpy as np
from scipy.optimize import brentq

from angles import Ends, coordinates, panels, threshold
from cells import quadrature, tangent
from forward import controls


def limit(a, q, T, order=136):
    x, w = quadrature(order)
    t, w = x*(pi/2), w*(pi/2)
    v, c = np.sin(t), np.cos(t)
    R = 1-v*v/T

    def length(eta):
        return w@(c*c/np.sqrt(c*c+eta*R)/R)/(a*sqrt(T))

    eta = brentq(lambda s: length(s)-1/(2*q), 0., 1.e5, xtol=1e-14)
    h = np.sqrt(c*c+eta*R)
    deficit = a*a/(2*q)-a/T**1.5*(w@(h*v*v/R))
    energy = a/T**2.5*(w@((h+v*v*c*c/(T*h))/(R*R)))
    C = a**4*eta**2/T**3
    return deficit, energy, C


def angular_cost(case):
    """Differentiate the fixed-d angular integral, independently of the cut."""
    T, d = threshold(case, order=192)

    def integral(t):
        th, w = panels(case.angles(t), 192)
        length, energy, _ = coordinates(case, t, th, w, d)
        return length.sum()+d*energy.sum()

    step = 2.e-5*T
    derivative = (integral(T+2*step)-8*integral(T+step)
                  +8*integral(T-step)-integral(T-2*step))/(12*step)
    assert derivative > 0
    B = T*(T-1)
    c = 1-d*case.a**2/T
    k = T/(B/d-(T-1)*case.a**2)
    assert k > 0 and 0 < c < 1
    if case.n == 2 and case.left > 0 and case.right > 0:
        p = controls(case, T, d, np.array(case.angles(T)))[0]
        K = 2*(case.left-p[0]+case.right+p[1])
        return d*K/derivative
    R = 2*(c/(3*B*k))**(1/3)
    n = 2*(case.n-2)+(case.left == 0)+(case.right == 0)
    K = R*n**(4/3)
    return d*K*(4/3)**(4/3)/((1/3)**(1/3)*derivative**(4/3))


def checks(a, q):
    Tn = threshold(Ends(a, 0., 0., q+1), order=168)[0]
    D, E, C = limit(a, q, Tn)
    step = Tn*1e-5
    derivative = (limit(a, q, Tn+step)[0]-limit(a, q, Tn-step)[0])/(2*step)
    assert abs(D) < 1e-11
    assert abs(derivative/E-1) < 5e-8
    coeff = (4/3)*C**.25/E
    via_angle = angular_cost(Ends(a, 0., 0., q+1))
    assert abs(via_angle/(2*coeff**(4/3))-1) < 1.e-8
    errors = []
    for j in [4, 5, 6, 7, 8]:
        mu = 10.**(-j)
        b = tangent(a, q, 1-mu, 136)
        ratio = (b.T-Tn)/mu**.75
        cost = (2-mu)/mu*(b.T-Tn)**(4/3)
        scale = b.A*mu**.25
        assert b.T > Tn and b.A > 0.
        errors.append([abs(ratio/coeff-1), abs(cost/(2*coeff**(4/3))-1),
                       abs(scale/(C**.25)-1)])
    errors = np.array(errors)
    # Roundoff eventually dominates the small ratio shift.
    assert errors[-1].max() < 4e-4
    assert errors[-1].max() < .04*errors[0].max()
    print(f"{a:4.1f} {q:2} {Tn:14.9f} {coeff:12.7f} "
          f"{2*coeff**(4/3):12.7f} {errors[-1].max():10.3g}")


if __name__ == "__main__":
    print("   a  q             Tn   ratio term    cost term  rel error")
    for a, q in [(.5, 1), (.5, 2), (1., 1), (2., 1)]:
        checks(a, q)
    for a in [8., 10., 12.]:
        t = threshold(Ends(a, 0., 0., 2), order=196)[0]
        assert abs(limit(a, 1, t, order=416)[0]) < 2e-8
    for case in [Ends(.5, .4, .7, 2), Ends(.5, .4, .7, 3), Ends(.5, 0., .7, 2)]:
        print(f"{case}, variation cost coefficient {angular_cost(case):.8f}")
