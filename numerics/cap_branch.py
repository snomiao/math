"""Checks for the sup norm ratio at small mean and small background.

Use two independent threshold formulas, then propagate the two modes
directly on contacts and saturated arcs at nonzero mean. The floating
point comparisons here are separate from the integer interval tests.
"""
from dataclasses import dataclass
from math import asin, atan2, cos, cosh, exp, log, pi, sin, sinh, sqrt, tan, tanh

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq, root
from scipy.special import expit, logit

from angles import Ends, coordinates, panels, threshold
from cells import quadrature


L0 = brentq(lambda l: 2*l**3+5*l*l+2*l-2, 0, 1, xtol=1e-15)
R0 = 1+4*L0/3+L0*L0/3
Q1 = 1+L0
J0 = 4*L0**2/3+2*L0**3/3


def tails():
    def neg(t):
        return (1-R0)*t*t+4*t**3/3+t**4/3

    def pos(t):
        return J0*t+(R0+1)*t*t-4*Q1*t**3/3+t**4/3

    return quad(pos, 0, Q1)[0]-quad(neg, 0, L0)[0]


def slack():
    b = (2*Q1**3-1)**.25
    h = (b+b**-3)/2
    # Substitute t=r^3 to remove the singularity of the first ramp.
    first = quad(lambda r: 3*(1-r**4)**2, 0, h**(1/3))[0]
    return first+quad(lambda z: ((2*h-z)**(-1/3)-z)**2, h, b)[0]


K0 = tails()
SLACK = slack()


def angular_cost(case, order=192):
    """T and inverse cost from the angular envelope and the ramp profile."""
    T, d = threshold(case, order=order)

    def integral(t):
        th, w = panels(case.angles(t), order)
        length, energy, _ = coordinates(case, t, th, w, d)
        return length.sum()+d*energy.sum()

    h = 2e-5*T
    lam = (integral(T+2*h)-8*integral(T+h)+8*integral(T-h)-integral(T-2*h))/(12*h)
    B = T*(T-1)
    c = 1-d*case.a**2/T
    k = T/(B/d-(T-1)*case.a**2)
    half = (c*SLACK)**(4/3)/(3*(B*k)**(1/3))
    j = 2*(case.n-2)+(case.left == 0)+(case.right == 0)
    assert j > 0 and lam > 0
    combined = j**(4/3)*half
    return T, d*combined*(7/3)**(7/3)/((4/3)**(4/3)*lam**(7/3))


def endpoint(eps, order=160):
    """T and direct cost from the two integral equations at x=0."""
    t, w = quadrature(order)
    D = np.cos(t*pi/2)**2
    w = w*pi/2

    def data(lam):
        U = 1-lam*D

        def residual(j):
            return w@((j*(1-lam)*D-lam*(1-D))/(U**1.5*np.sqrt(1+j*D)))

        j = brentq(residual, 0., 1.e3, xtol=1e-15)
        g = R0*j/lam
        E = R0*(1+j*D)
        W = w@(D/np.sqrt(U*E))
        d0 = lam*K0/W
        d1 = lam**2/W/(1-lam)*(w@(np.sqrt(U*E)+lam**2*g*(1-D)*D/np.sqrt(U*E)))
        return lam*sqrt(g)*W, 1/lam, 7*d0**(4/7)/(3*d1), g, W

    lam = brentq(lambda l: data(l)[0]-eps, 1.e-5, .99999, xtol=1e-15)
    return data(lam)[1:]


def guess(x, eps):
    """Solve the limiting problem at zero background."""
    r = (1-x)/x

    def lengths(l):
        S, C = sinh(l), cosh(l)
        k2 = l*l/((1+r*r)*S*S+2*r*(S*C-l))
        h = atan2(r*S+C, r*C+S)
        return h-l-r*k2, h, k2

    l = brentq(lambda t: lengths(t)[0], 1e-4*x, 1, xtol=1e-15)
    _, h, k2 = lengths(l)
    k, m = sqrt(k2), r*sqrt(k2)
    r0 = sqrt(1-m*m)
    delta = k*r0
    H = (asin(m)+m*r0)/(2*delta)+l+h
    I = delta*(asin(m)-m*r0)/2+(2*h**3-(m*k)**3)/3
    g = (delta**2+I/H)/(2*x**4)
    return np.array([l/x, log((1-m*m)/k2), 0., log(g),
                     logit(eps/(sqrt(g)*x*x*H))])


@dataclass
class Matched:
    x: float
    eps: float
    lam: float
    eta: float
    theta: float
    d: float
    cut: float
    neg: float
    pos: float
    mean: float
    residual: np.ndarray

    @property
    def H(self):
        return self.cut+self.neg+self.pos


def matched(x, eps, data, order=88):
    L, log_v, N, log_g, log_lam = data
    V, g, lam = exp(log_v), exp(log_g), expit(log_lam)
    t, weights = quadrature(order)
    b = 1-x
    Q = b*b+x*x*V
    m, k = b/sqrt(Q), x/sqrt(Q)
    U2 = 1/(1-lam*m*m)
    l, h = x*L, x*(L+b/Q+x*x*N)
    eta = lam*x**4*g
    delta = lam*g+(1/Q-lam*x*x*g)*V/(Q-lam*b*b)
    theta = atan2(b*sqrt(1-lam), x*sqrt(V))
    D = np.cos(theta*t)**2
    E = delta-lam*g*(1-D)
    U = 1-lam*D
    wc = theta*(weights@(D/np.sqrt(U*E)))
    ic = theta*(weights@((1-D)*np.sqrt(E)/U**1.5))

    def arc(w, time, state):
        # Time r is measured in units of x. Relative to U_c the two
        # profiles are U=1+lam*x^2*y and Y=m+x^2*z. The slopes dy and
        # dz are r derivatives. Preserve the small increments directly.
        y, dy, z, dz = state
        u, v = 1+lam*x*x*y, m+x*x*z
        p, q = x*sqrt(lam*abs(eta-w)), x*sqrt(abs(lam*eta-w))
        C, S = (np.cosh, np.sinh) if w == -1 else (np.cos, np.sin)
        cp, sp, cq, sq = C(p*time), S(p*time)/p, C(q*time), S(q*time)/q
        return (y+2*(eta-w)*u*(S(p*time/2)/p)**2+dy*sp,
                dy*cp+(eta-w)*u*sp,
                z+2*(lam*eta-w)*v*(S(q*time/2)/q)**2+dz*sq,
                dz*cq+(lam*eta-w)*v*sq)

    state = (0., b/Q, 0., 1/sqrt(Q))
    W, I, K = wc+x*x*(l+h), ic, 0.
    # Integrate the slope residuals after removing the constant
    # accelerations and use F'' to avoid subtracting nearly equal modes.
    du, dz = -N, V/(Q*sqrt(Q))-m*N
    f, df = 0., 0.
    for w, length in [(-1, L), (1, L+b/Q+x*x*N)]:
        time = length*t
        y, dy, z, dz1 = arc(w, time, state)
        u, v = 1+lam*x*x*y, m+x*x*z
        du += length*(weights@(lam*x*x*g*u-w*lam*y))
        dz += length*(weights@(lam**2*x*x*g*v-w*z))
        diff = V/Q+lam*y*(1+u)-z*(v+m)
        acc = U2*(dz1**2-lam*dy**2+lam*x*x*g*(lam*v**2-u**2)+w*diff)
        I += x*length*(weights@((dy/u)**2))
        K += w*length*(f+df*length/2+weights@((length-time)**2*acc))
        f += length*(df+2*(weights@((length-time)*acc)))
        df += 2*length*(weights@acc)
        state = arc(w, length, state)
        if w < 0:
            switch = f

    residual = np.array([du, dz, switch, g*W-I-x**3*K, log(lam*sqrt(g)*W/eps)])
    return Matched(x, eps, lam, eta, theta, x**4*delta, wc/x**2, l, h,
                   lam*x**7*K/W, residual)


def solve(x, eps):
    steps = max(1, int(np.ceil(eps/.035)))
    start = guess(x, eps/steps)
    for i in range(1, steps+1):
        a = i*eps/steps
        if i > 1:
            start[-1] += log(i/(i-1))
        f = root(lambda y: matched(x, a, y).residual, start,
                 options={"eps": 1e-10, "xtol": 2e-11})
        if np.max(abs(f.fun)) > 1e-8:
            raise ArithmeticError((x, a, f.x, f.fun))
        start = f.x
    return matched(x, eps, start)


def propagate(v):
    """Independently integrate both linear equations and the mean."""
    lam, eta, d = v.lam, v.eta, v.d
    assert 0 < lam < 1 and 0 < eta < d
    assert (d-eta)/cos(v.theta)**4 < 1
    assert v.neg > 0 and 0 < sqrt(1-lam*eta)*v.pos < pi/2
    assert abs(v.H*sqrt(lam*eta)-v.eps) < 3e-10
    state = np.array([1., 0., 0., sqrt(d), 0., 0., 0.])

    def ode(t, s, w):
        u, du, m, dm = s[:4]
        return np.array([du, lam*(eta-w)*u, dm, (lam*eta-w)*m,
                         w, w*(u*u-lam*m*m), 1.])

    def contact(t, s):
        D = cos(t)**2
        dt = D/sqrt((1-lam*D)*(d-eta*(1-D)))
        return dt*ode(t, s, (eta-d)/D**2)

    errors = []
    for w, time in [(0, v.theta), (-1, v.neg), (1, v.pos)]:
        if time == 0:
            continue
        ode_piece = contact if not w else (lambda t, s: ode(t, s, w))
        p = solve_ivp(ode_piece, (0., time), state, method="DOP853",
                      rtol=4e-13, atol=1e-14, t_eval=np.linspace(0., time, 81))
        assert p.success
        state = p.y[:, -1]
        u, _, m = p.y[:3]
        assert u.min() > 0 and m.min() >= 0
        switch = lam*m*m-u*u+1
        if w:
            errors.append(max(0., -min(w*switch)))
        else:
            errors.append(max(abs(switch)))
    _, du, _, dm, mass, stationarity, length = state
    errors.extend([abs(du), abs(dm), abs(mass/v.H-v.mean), abs(stationarity/v.H),
                   abs(length/v.H-1)])
    return max(errors)


def correction(eps):
    T, C, g, W = endpoint(eps)
    d0 = K0/(T*W)
    A = ((1+1/T)*(254*L0**2+852*L0+612)+g/T*(4998-882*L0-651*L0**2))/3024
    # The combination of the integral and radius is well conditioned
    # even where a second difference of the ratio would lose digits.
    v = solve(.001, eps)
    rho = v.x/(1-v.x)
    K = v.mean*v.H/v.lam/rho**5
    R = (v.d-v.eta)/rho**4
    assert abs((K-K0-5*K0/(4*R0)*(R-R0))/rho**2+A) < 2.e-4

    def estimate(x):
        b = solve(x, eps)
        return (K0*35/12)*((1/b.lam-T)/C/b.mean**(3/7)-1)/(b.mean/d0)**(2/7)

    assert abs(2*estimate(.01)-estimate(.02)+A) < .01
    return -C*12*A/(35*K0)/d0**(2/7)


def verify():
    print(f"ramp root {L0:.12f}  integral {SLACK:.12f}  arc integral {K0:.12f}")
    assert abs(SLACK-2.13452569545366) < 1e-12
    assert abs(K0-1.3105937660569) < 1e-12
    maximum = 0.
    for eps in [.025, .125, .25, .5, 1., 1.5, 2., 3.]:
        T, C, _, _ = endpoint(eps)
        Tc, cost = angular_cost(Ends(2*eps, 0., 0., 2))
        for q in [1, 2, 3]:
            Tq, costq = angular_cost(Ends(2*q*eps, 0., 0., q+1))
            maximum = max(maximum, abs(Tq/T-1), abs(costq/C**(7/3)-1))
        print(f"epsilon {eps:.3f} T {Tc:.11f} C {C:.10f} cost {cost:.11g}")
    print(f"largest relative discrepancy {maximum:.2g}")
    assert maximum < 2e-8
    for case in [Ends(.5, 0., .8, 2), Ends(.5, .2, .8, 3)]:
        t, c = angular_cost(case)
        t2, c2 = angular_cost(case, 128)
        assert abs(c2/c-1) < 1e-8 and abs(t2/t-1) < 1e-10
        print(f"Robin n={case.n} T {t:.10f} inverse cost {c:.10g}")

    err = 0.
    for eps in [.001, .03, .125, .25, .5, 1.]:
        T, C, _, _ = endpoint(eps)
        old = 0.
        for x in [.03, .07, .16, .28, .4, .55, .68, .8, .9, 1.]:
            v = solve(x, eps)
            assert old < v.mean < 1 and 1/v.lam > T
            old = v.mean
            err = max(err, propagate(v))
            if x == .03:
                assert abs((1/v.lam-T)/v.mean**(3/7)/C-1) < .0011
        assert v.cut == 0.
        print(f"epsilon {eps:.3f}  step junction {v.mean:.11g}  second {correction(eps):.10g}")
        if eps == .001:
            star = brentq(lambda x: tan(x)*tanh(x)-1, .1, 1.)
            y = .5/tanh(star)**2
            assert abs(v.mean/eps-(y/4-1/6)/sqrt(y/4-1/12)) < 1.e-5
    print(f"largest propagation error {err:.2g}")
    assert err < 2.e-9


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
