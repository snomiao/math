"""Independent Neumann transfer, ground matrix and curvature checks.

The search on the one-site curve is a floating-point diagnostic.
The exact coefficient proof for the endpoint case is in curvature.py.
"""
from math import atan2, cos, expm1, pi, sin, sqrt, tanh

import numpy as np
from scipy.optimize import brentq


def atom(x, mass, q, rho=1., tau=0.):
    """Solve both matching equations and differentiate in the location."""
    T = q*pi

    def low(k):
        return k*(tanh(k*x)+tanh(k*(1-x)))-mass*(rho-tau*k*k)

    def high(t):
        return t*sin(t-T)+mass*(rho+tau*t*t)*cos(t*x)*cos(t*(1-x)-T)

    k = brentq(low, 0., mass*rho+sqrt(mass*rho)+1., xtol=2e-15)
    t = T if x == .5/q else brentq(high, T-pi/2, T, xtol=2e-15)
    a, b = tanh(k*x), tanh(k*(1-x))
    dk = -k**2*(b*b-a*a)/(a+b+k*(x*(1-a*a)+(1-x)*(1-b*b)+2*mass*tau))
    u, v = t*x, t*(1-x)-T
    strength = mass*(rho+tau*t*t)
    ht = (sin(t-T)+t*cos(t-T)+2*t*mass*tau*cos(u)*cos(v)
          -strength*(x*sin(u)*cos(v)+(1-x)*cos(u)*sin(v)))
    dt = -strength*t*sin(v-u)/ht
    return k*k, t*t, 2*k*dk, 2*t*dt


def ground(x, weights, rho=1., tau=0.):
    """Squared ground wave number from the Neumann Green matrix."""
    x = np.asarray(x)
    weights = np.asarray(weights)
    root = np.sqrt(weights)
    d = abs(x[:, None]-x)
    s = x[:, None]+x

    def test(k):
        if rho-tau*k*k <= 0:
            return -1.
        G = (np.exp(-k*d)+np.exp(-k*s)+np.exp(-k*(2-s))+np.exp(-k*(2-d)))
        G /= -2*k*expm1(-2*k)
        return (rho-tau*k*k)*np.linalg.eigvalsh(G*np.outer(root, root))[-1]-1

    m = rho*weights.sum()
    return brentq(test, 1e-9, m+sqrt(m)+1., xtol=2e-15)**2


def phase(t, x, weights, rho=1., tau=0.):
    """Accumulate jumps in the phase of (u, -u'/t) from the left."""
    phi, start = 0., 0.
    for y, mass in sorted(zip(x, weights)):
        phi += (y-start)*t
        a = mass*(rho+tau*t*t)/t
        c = cos(phi)
        phi += atan2(a*c*c, 1+a*sin(phi)*c)
        start = y
    return phi+t*(1-start)


def upper(x, weights, q, bottom, rho=1., tau=0.):
    """Return max(theta_n, bottom^2), even for nonpositive upper modes."""
    T = q*pi

    def test(t):
        return phase(t, x, weights, rho, tau)-T

    if test(bottom) >= 0:
        return bottom**2
    if test(T) <= 0:
        assert test(T) >= -1e-12
        return T*T
    return brentq(test, bottom, T, xtol=3e-15)**2


def sites(mass, q, c=1., rho=1., tau=0., shift=None):
    """Bracket stationary sites. The value is unified for gaps and ratios."""
    def value(x):
        k, t, dk, dt = atom(x, mass, q, rho, tau)
        if shift is None:
            return t+c*k, dt+c*dk
        assert shift > k
        ratio = (t+shift)/(shift-k)
        return ratio, dt+ratio*dk

    points = np.linspace(0., .5/q, 101)
    slopes = [value(x)[1] for x in points]
    trials = [0., .5/q]
    for j in range(len(slopes)-1):
        if slopes[j] > 0 > slopes[j+1]:
            trials.append(brentq(lambda x: value(x)[1], points[j], points[j+1], xtol=2e-15))
    best = max(trials, key=lambda x: value(x)[0])
    return best, value(best)[0]


def random_checks():
    """No restriction on the number or positions of the trial masses."""
    rng = np.random.default_rng(4023)
    worst, count = 0., 0
    for q in [1, 2, 3, 6]:
        for M in [.04, 1., 2.8, 3.5, 5., 10., 8*q*pi]:
            end = atom(0., M, q)
            for c in [.3, 1., 2.]:
                pos, opt = sites(M, q, c)
                if c >= 1 and M >= 8*q*pi:
                    assert pos == 0.
                for x in np.linspace(0., .5/q, 17):
                    p, t, _, _ = atom(x, M, q)
                    low = ground([x], [M])
                    high = upper([x], [M], q, (q-.5)*pi)
                    worst = max(worst, abs(low/p-1), abs(high/t-1))
                    assert high+c*low <= opt*(1+1e-11)
                for j in range(48):
                    n = 2+j % 7
                    x = rng.random(n)
                    if j % 2 == 0:
                        x[0] = 0.
                    if j % 3 == 0:
                        x *= .5/q
                    masses = M*rng.dirichlet(np.ones(n))
                    low = ground(x, masses)
                    high = upper(x, masses, q, sqrt(end[1]))
                    assert high+c*low <= opt*(1+2e-12)
                    count += 1
    assert worst < 3e-11
    print(f"{count} multisite tests, one-site levels agree within {worst:.3g}")


def small_budget():
    """First drift, second value coefficient, ratio and splitting."""
    err = np.zeros(4)
    for q in [1, 2, 4]:
        x0 = .5/q
        E = (q*pi)**2
        for rho, tau in [(1., 0.), (.8, .4)]:
            for M in [.008, .004, .002]:
                c = 1.5
                z, val = sites(M, q, c, rho, tau)
                slope = -c*rho**2*(1-2*x0)/(4*E*(rho+tau*E))
                coeff = rho**2*(x0*x0-x0+1/3)-rho*tau
                shift = .7
                xr, ratio = sites(M, q, 1., rho, tau, shift)
                expansion = (E+shift)/shift*(1+rho*M/shift+(coeff/shift+rho**2/shift**2)*M*M)
                k, t = atom(xr, M, q, rho, tau)[:2]
                assert abs((t+shift)/(shift-k)-ratio) < 1e-11
                if q == 1:
                    assert abs(z-x0) < 1e-10
                    continue
                x = [x0, 1-x0]
                w = [M/2, M/2]
                split = upper(x, w, q, (q-.5)*pi, rho, tau)+c*ground(x, w, rho, tau)
                first = (z-x0)/(M*slope)
                second = (val-E-c*rho*M)/(M*M*c)
                loss = (val-split)/(M*M*c*rho*rho*(1-2*x0)/4)
                if M == .002:
                    err = np.maximum(err, np.abs([first-1, second-coeff, ratio/expansion-1, loss-1]))
    print(f"small budget errors {err}")
    assert np.all(err < [.006, .001, 1e-7, .006])


def large_budget():
    """Check the order of the deficit for a displaced endpoint."""
    worst = 0.
    for q in [1, 2, 5]:
        M = 8*q*pi
        k, t, dk, dt = atom(0., M, q)
        assert dk+dt < 0
        for e in [1e-4, 1e-5, 1e-6]:
            x = e/M
            ke, te, _, _ = atom(x, M, q)
            deficit = k-ke+t-te
            assert 0 < deficit and M*x <= 104*deficit/(5*M)
            if e == 1e-6:
                worst = max(worst, abs(deficit/(-x*(dk+dt))-1))
    print(f"endpoint slope worst relative error {worst:.3g}")
    assert worst < 5e-6


def curvature(q, m, h, r):
    """Two masses, distance one, interval length 1+r. Check the phase
    curvature against five-point differences along fixed total mass."""
    T = q*pi
    nodes = [0., 1/(1+r)]

    def levels(x):
        w = np.array([x, h+m-x])*(1+r)
        k = ground(nodes, w)
        t = upper(nodes, w, q, T-pi/2)
        assert abs(phase(sqrt(t), nodes, w)-T) < 1e-10
        return np.array([-k, t])/(1+r)**2

    def difference(step):
        fm, fl, f, fr, fp = [levels(m+j*step) for j in [-2, -1, 0, 1, 2]]
        first = (fm-8*fl+8*fr-fp)/(12*step)
        second = (-fm+16*fl-30*f+16*fr-fp)/(12*step**2)
        return second/(2*first)

    low, x = levels(m)
    K, t = sqrt(-low), sqrt(x)
    assert K*tanh(K) < m < K and t*r > pi/2
    X = t*cos(t)/sin(t)
    assert m < X and h < 2*m
    u, H = X-m, x+X**2
    V = x+2*m*X-m*m
    Y = x+m*m+(m+h)*u
    L = x*u*u+Y**2
    N = (x+m*m-m)*H-h*u*u
    D = r*L+N
    du = X-H
    dV = 2*x+2*m*du
    dY = 2*x+(m+h)*du
    dL = 2*x*u*u+2*x*u*du+2*Y*dY
    dN = 2*x*H+(x+m*m-m)*(2*x+2*X*du)-2*h*u*du
    C = ((3*V+2*dV)*L-2*V*dL)*D-V*(dN*L-N*dL)
    Z = u/V+(x*u+(h-m)*Y)/L-C/(2*L*D**2)
    first, last = difference(.002)
    e = int(h > 1.5*m)
    if e:
        assert K > 1.5*m and m < 27/50
    assert Z <= 1/(2*m)+e/5 < first
    return abs(last-Z)


def curvature_checks():
    errors = [curvature(q, m, m*v, 4*q) for q in [1, 2, 4]
              for m in [.06, .1, .15] for v in [.3, 1., 1.7]]
    assert max(errors) < 1e-7
    print(f"27 upper curvature checks, worst absolute error {max(errors):.3g}")


if __name__ == "__main__":
    random_checks()
    small_budget()
    large_budget()
    curvature_checks()
