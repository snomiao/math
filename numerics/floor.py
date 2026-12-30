"""Checks of the positive-floor theorem by independent spectral calculations.

floor.cpp proves the curvature sign with exact integer arithmetic.
This script checks the input formulas and illustrates the site search.
"""
from math import cos, cosh, pi, sin, sinh, sqrt, tanh

import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

from attractive import atom, ground, phase, sites, upper


def random_tests():
    rng = np.random.default_rng(19114)
    count, examples = 0, []
    worst = 0.
    for q in [1, 2, 3, 6]:
        for shift in [.25, 4., 36.]:
            for mass in [.05, .5, 2., 20., 100.]:
                rho, tau = shift, 1.
                gap_pos, gap = sites(mass, q, 1., rho, tau)
                rat_pos, rat = sites(mass, q, 1., rho, tau, shift)
                end = atom(0., mass, q, rho, tau)
                assert rat_pos <= gap_pos+1e-8
                if q == 2 and shift == 4.:
                    examples.append((mass, gap_pos, gap, rat_pos, rat))
                for y in [0., gap_pos, rat_pos, .5/q]:
                    k, t, _, _ = atom(y, mass, q, rho, tau)
                    g = ground([y], [mass], rho, tau)
                    v = upper([y], [mass], q, (q-.5)*pi, rho, tau)
                    worst = max(worst, abs(g/k-1), abs(v/t-1))
                    assert g+v <= gap*(1+2e-10)
                    assert (v+shift)/(shift-g) <= rat*(1+2e-10)
                for j in range(64):
                    x = rng.random(2+j % 8)
                    if j % 2 == 0:
                        x[0] = 0.
                    if j % 3 == 0:
                        x *= .5/q
                    weights = mass*rng.dirichlet(np.ones(len(x)))
                    k = ground(x, weights, rho, tau)
                    t = upper(x, weights, q, sqrt(end[1]), rho, tau)
                    assert k < shift and k+t <= gap*(1+2e-10)
                    assert (shift+t)/(shift-k) <= rat*(1+2e-10)
                    count += 1
    assert worst < 3e-11
    print(f"{count} floor tests of both objectives, level discrepancy {worst:.3g}")
    print("q=2, B=1, a=2. Mass, gap site, gap, ratio site, ratio")
    for entry in examples:
        print(" ".join(f"{z:.12g}" for z in entry))


def compare(q, m, r, beta):
    """Two atoms of ground strengths m, rm on [0,1+d].

    Normalize the lower jump factor to one at the base point. During
    transfer the density and the coefficient of its spectral term are
    held fixed, including for the finite differences.
    """
    d = 4*q
    length = d+1
    nodes = [0., 1/length]
    total = m*(1+r)
    b = beta/length**2
    k0 = ground(nodes, length*m*np.array([1., r]))/length**2
    rho = 1+beta*k0

    def levels(j):
        weights = np.array([j, total-j])*length
        k = ground(nodes, weights, rho, b)
        t = upper(nodes, weights, q, (q-.5)*pi, rho, b)
        assert abs(phase(sqrt(t), nodes, weights, rho, b)-q*pi) < 1e-11
        return np.array([-k, t])/length**2

    step = .001
    fm, fl, f, fr, fp = [levels(m+j*step) for j in [-2, -1, 0, 1, 2]]
    first = (fm-8*fl+8*fr-fp)/(12*step)
    second = (-fm+16*fl-30*f+16*fr-fp)/(12*step**2)
    Z = second/(2*first)
    K, t = sqrt(-f[0]), sqrt(f[1])
    assert abs(K**2-k0) < 1e-12
    g = rho+beta*t*t
    M, x, u = g*m, t/(g*m), 1/g
    v = (K*K-m*m)/(m*M)
    X = t*cos(t)/sin(t)
    assert K*tanh(K) < m < K and t*d > pi/2
    assert M < X and 0 < r < 2

    def integrals(c, fun, slope, square):
        A = fun(1.)
        p = slope(1.)/A
        left = quad(lambda z: fun(z)**2, 0., 1.)[0]
        right = quad(lambda z: A*A*square(z)/square(d), 0., d)[0]
        I = left+right+beta*m*(1+r*A*A)
        return A, p, I, -c*(1-A*A)/I

    A, P, I, low = integrals(1., lambda z: cosh(K*z)-m*sinh(K*z)/K,
                             lambda z: m*cosh(K*z)-K*sinh(K*z), lambda z: cosh(K*z)**2)
    B, Q, J, high = integrals(g, lambda z: cos(t*z)-M*sin(t*z)/t,
                              lambda z: M*cos(t*z)+t*sin(t*z), lambda z: cos(t*z)**2)
    assert abs(P+r*m-K*tanh(K*d)) < 1e-10
    assert abs((Q+r*M)*cos(t*d)+t*sin(t*d)) < 1e-10
    assert np.max(np.abs(first-[low, high])) < 1e-7
    T = beta*m*(1-B*B)/J
    C = beta*m*(1-A*A)/I
    assert abs(T-(high/low)*u*C) < 1e-13
    E = (1-u)*(u+v)/(x*x+(2-u)*(u+v))
    S = 4*u*E*(1-m/2)/(1+r*(1-m)**2+v*M*(1-2*E))
    y = v*(.5-m/3)
    assert C <= M*S+1e-11
    assert 2*m*Z[0] >= (1-C)**2*(1+M*y)-2*C-1e-7
    a = beta*t*t/g
    p, H = X-M, t*t+X*X
    W, Y = M*(1+x*x)+2*p, M*(1+x*x)+(1+r)*p
    L = x*x*p*p+Y*Y
    N = (M*(1+x*x)+2*a-1)*H+(2*a-1)*r*p*p
    dp = X-H-2*a*M
    dV = 2*M*x*x+2*(X-H)+4*a*p
    dY = 2*M*x*x+(1+r)*(X-H)+2*a*((1-r)*M+(1+r)*p)
    dL = 2*x*x*p*(p+dp)+2*Y*dY
    dN = ((2*M*x*x+4*a*M+2*a)*H+(M*(1+x*x)+2*a-1)*2*(t*t+X*(X-H))
          +2*a*r*p*p+2*(2*a-1)*r*p*dp)
    F = (1+x*x)/W-2*(x*x*p+(r-1)*Y)/L
    G = (3-2*a)*W+2*dV-2*W*dL/L
    U = W*(N*dL/L-dN)
    R = 1/(d*M*L+N)
    assert abs(T-2*a*M*W*R) < 1e-11
    predicted = (1-3*T-M*(F+G*R+U*R*R))/(2*m)
    # Check the second coordinate chart of the certificate with
    # an arbitrary scale, also on test cases outside its region.
    b = 1/x
    Yb = b*Y
    Fb = (1+b*b)/(b*b*W)-2*(p+b*(r-1)*Yb)/(b*b*L)
    Gb = b*(3-2*a)*W+2*b*dV-2*b*W*dL/L
    Ub = b*W*(b*N*dL/L-b*dN)
    Rb = 1/(d*t*b*b*L+b*N)
    assert abs(Fb+Gb*Rb+Ub*Rb*Rb-(F+G*R+U*R*R)) < 1e-11
    return abs(predicted-Z[1])


def transition(q):
    """Leading threshold and its displacement as B/mass tends to zero."""
    T = q*pi
    L = T-pi/2
    x = .5/q

    def equation(a):
        return tanh(a*x)*tanh(a*(1-x))-(T*T-L*L)/(a*a+L*L)

    return brentq(equation, 0., 4.)


def limits(q, a):
    T = q*pi
    L, x = T-pi/2, .5/q
    A, A0 = a*a+T*T, a*a+L*L

    def data(x):
        p, w = tanh(a*x), tanh(a*(1-x))
        d = a*(p+w)
        dx = a*a*(w*w-p*p)
        du = (p+w+a*(x*(1-p*p)+(1-x)*(1-w*w)))/(2*a)
        return d, dx, du

    d, dx, du = data(x)
    m, _, dm = data(0.)
    first = 2*L*L/(A0*m)+A0*dm/m
    G = A*dx/(T*d*d)
    Q = 2*T/d-G*(1-2*x)/2
    assert Q > G/2
    w = (Q/sqrt((Q-G/2)*(Q+G/2))-1)*2*T/A
    z = ((1-2*x)*w/2+sqrt(w*w/4+T*w/A))/T
    last = A*du/d+G*T*z-2*T*w/d
    speed = 2*a*((1-A0*dm/m)/m-(1-A*du/d)/d)
    return A0/m, A/d, first, last, z, dx/(4*T*T*A), d, (last-first)/speed


def asymptotic_tests():
    err = np.zeros(6)
    for q in [1, 2, 3, 6]:
        x0 = .5/q
        a = transition(q)
        end, node, first, last, z, v, d, slope = limits(q, a)
        print(f"q={q}, transition {a:.11g}, first-order shift {slope:.9g}")
        assert abs(end-node) < 2e-12 and last > first and slope > 0.
        for e in [.002, .001, .0005]:
            M = 1/e

            def diff(b):
                p, t = atom(0., M, q, b*b, 1.)[:2]
                endpoint = (t+b*b)/(b*b-p)
                # Use the stationary branch near the node for both signs.
                if q == 1:
                    x = x0
                else:
                    def deriv(x):
                        k, l, dk, dl = atom(x, M, q, b*b, 1.)
                        return dl+(l+b*b)/(b*b-k)*dk

                    x = brentq(deriv, x0-5*e*z, x0)
                k, l = atom(x, M, q, b*b, 1.)[:2]
                return endpoint-(l+b*b)/(b*b-k)

            switch = brentq(diff, a, a+2*e*slope)
            # The gap improvement over the free node can be smaller
            # than one ulp. Use the stationary equation for its position.
            if q == 1:
                g = x0
            else:
                def derivative(x):
                    _, _, dk, dt = atom(x, M, q, a*a, 1.)
                    return dk+dt

                g = brentq(derivative, x0-5*e*e*v, x0, xtol=1e-16)
            gap = sum(atom(g, M, q, a*a, 1.)[:2])
            r, ratio = sites(M, q, 1., a*a, 1., a*a)
            k, t = atom(0., M, q, a*a, 1.)[:2]
            evalue = (t+a*a)/(a*a-k)
            assert ratio > evalue
            if e == .0005:
                diffs = [abs(((switch-a)/e)/slope-1),
                         abs((ratio-node/e)/last-1), abs((evalue-end/e)/first-1),
                         abs((a*a+(q*pi)**2-gap)/e/d-1)]
                diffs += [abs((x0-r)/e/z-1), abs((x0-g)/e**2/v-1)] if q > 1 else [0., 0.]
                err = np.maximum(err, diffs)
    print(f"normalized large-budget errors {err}")
    assert np.max(err) < .003


if __name__ == "__main__":
    checks = [compare(q, m, r, beta) for q in [1, 2, 4]
              for m in [.06, .10, .15] for r in [.3, 1., 1.7] for beta in [.05, .3, 1.]]
    print(f"{len(checks)} floor curvatures, largest absolute discrepancy {max(checks):.3g}")
    assert max(checks) < 1e-7
    random_tests()
    asymptotic_tests()
