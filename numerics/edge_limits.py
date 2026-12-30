"""Independent checks on the two sides of zero as the mean tends to one."""
from math import (atanh, cos, cosh, exp, pi, sin, sinh, sqrt, tanh)
from scipy.integrate import quad
from scipy.optimize import brentq, minimize_scalar


def moments(q):
    # Split the integral at the switch. Parameterize t by sin(v).
    def fun(v, index):
        t, c = sin(v), cos(v)
        s = 1-2*t*t
        w = (1 if s > 0 else -1)*abs(s)**(q-1)
        # Stable expression for 1 - |s|^q at both ends.
        u = min(t*t, c*c)
        d = (1-(1-2*u)**q)/q if u > 1e-6 else 2*u*(1-(q-1)*u)
        return (d, -t*t*w, 1-w, 1-w-(q-1)*d)[index]*c/sqrt(d)

    a = [quad(fun, 0, pi/2, args=(i,), points=[pi/4], epsabs=1e-11,
              epsrel=1e-11)[0] for i in range(4)]
    v = a[0]
    res = max(abs(a[1]-v/2), abs(a[2]-(q+1)*v), abs(a[3]-2*v))
    assert res < 2e-9
    print(f"q={q:g}, leading factor {8*v*v:.10f}, moment residual {res:.3g}")


def transition(H, eps):
    # On a circle use the weight -1 on length eps/2 and +1 elsewhere.
    # Divide traces by cosh to avoid overflow at the large negative level.
    a, w = .5, eps/2
    k = H*eps/(4*pi)
    gamma = 2*(pi-k*a*a)/(1+sqrt(1+4*k*(pi-k*a*a)))
    base = a*a+gamma*gamma
    assert abs(4*pi*(pi-gamma)/(base*eps)-H) < 1e-9

    def positive(z):
        t, s = sqrt(z-a*a), sqrt(z+a*a)
        return (cos(t*(1-w))+a*a/(s*t)*sin(t*(1-w))*tanh(s*w)
                - cos(gamma)/cosh(s*w))

    def negative(y):
        t = y/w
        s = sqrt(t*t+2*a*a)
        v = s*(1-w)
        return (cos(y)+a*a/(s*t)*sin(y)*tanh(v)
                - cos(gamma)*2*exp(-v)/(1+exp(-2*v)))

    alpha = brentq(positive, base*(1-eps), base*(1+1.1*eps),
                   xtol=1e-14, rtol=2e-15)
    beta = a*a+(brentq(negative, 1.4, 1.7)/w)**2
    # For p = infinity, the angular maximum has an explicit value.
    value = -1-H/2+sqrt(1+H*H/4)
    residual = abs((eps**2*base*beta/(alpha*pi*pi)-1)/eps-value)
    gap = abs((eps**2*(alpha+beta)/(pi*pi)-1)/eps)
    return residual, gap

def angle(a, d, gamma):
    r = a*(1-d)/sinh(a*d)
    if gamma == 0 or (gamma == pi and r <= 1):
        return gamma
    # At gamma = pi discard the stationary angle pi for r > 1.
    return brentq(lambda v: v+r*sin(v)-gamma, 0, gamma-1e-7 if gamma == pi else gamma)


def phase_length(a, gamma):
    if cosh(a) <= 2+cos(gamma):
        return 1.
    d0 = brentq(lambda d: a*(1-d)-sinh(a*d), 0, 1)
    if gamma == pi:
        return d0

    def eq(d):
        r = a*(1-d)/sinh(a*d)
        return (1-r)*cosh(a*d)-2-(1+r)*cos(angle(a, d, gamma))

    return brentq(eq, d0, 1)


def circle(a, gamma, d, direct):
    h = a/sinh(a*d)
    if d == 1:
        t = 0
        a0 = 2*h*(cosh(a)-cos(gamma))
    else:
        def action(t):
            return a*a*(1-d)+t*t/(1-d)+2*h*(cosh(a*d)-cos(gamma-t))
        if direct:
            opt = minimize_scalar(action, bounds=(0, gamma), method="bounded",
                                  options={"xatol": 1e-11})
            a0 = min(action(0), action(gamma), opt.fun)
        else:
            t = gamma-angle(a, d, gamma)
            assert abs(t/(1-d)-h*sin(gamma-t)) < 1e-8
            a0 = action(t)
    return 2*a/tanh(a*d/2)/a0


def endpoint(a, b, c, d, direct):
    def h(x):
        return a*(b+a*tanh(a*x))/(a+b*tanh(a*x))
    a0 = a*a*(1-d)+c+h(d)

    def peak(x):
        return h(x)+a/tanh(a*(d-x))
    if direct:
        v = minimize_scalar(peak, bounds=(0, d), method="bounded",
                            options={"xatol": 2e-10})
        return min(v.fun, peak(0))/a0
    r = atanh(a/b)/a if b > a else 2
    y = max(0, (d-r)/2)
    s = a/sinh(a*(d+r)) if d > r else (a/sinh(a*d))**2/peak(0)
    return peak(y)/a0, h(d)**2/s-a0

def check_lengths():
    worst = 0
    count = 0
    for a in [.5, 1.75, 2.25, 3.8]:
        for gamma in [0, .3, 2.2, pi]:
            d = phase_length(a, gamma)
            v = circle(a, gamma, d, False)
            op = minimize_scalar(lambda x: circle(a, gamma, x, True),
                                 bounds=(1e-6, 1), method="bounded",
                                 options={"xatol": 1e-10})
            worst = max(worst, abs(v-min(op.fun, circle(a, gamma, 1, True))))
            count += 1
        for b, c in [(0, 0), (.4, 3), (1., .7), (4., 2.), (9., 6.)]:
            def eq(d):
                return endpoint(a, b, c, d, False)[1]
            d = 1 if eq(1) <= 0 else brentq(eq, 1e-8, 1)
            v = endpoint(a, b, c, d, False)[0]
            op = minimize_scalar(lambda z: endpoint(a, b, c, z, True),
                                 bounds=(1e-6, 1), method="bounded",
                                 options={"xatol": 1e-10})
            worst = max(worst, abs(v-min(op.fun, endpoint(a, b, c, 1, True))))
            count += 1
    print(count, "independent scalar minima, worst discrepancy", worst)
    assert worst < 1e-8


if __name__ == "__main__":
    for q in [1, 1.25, 1.5, 2, 3, 6]:
        moments(q)
    for H in [0, .1, .5, 1, 2, 5, 12]:
        a = [transition(H, eps) for eps in [.004, .001, .00025]]
        print(f"H={H:g}, end errors {a[-1][0]:.4g} {a[-1][1]:.4g}")
        for i in (0, 1):
            assert a[2][i] < .0015
            assert all(a[j+1][i] < .4*a[j][i] for j in range(2))
    check_lengths()
