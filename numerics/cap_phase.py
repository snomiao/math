"""Exact interval comparisons for the optimal step under a sup norm cap.

All tests use integer or rational endpoints. Floating-point expressions
only suggest brackets, which are checked with Taylor bounds.
"""
from fractions import Fraction as Q
from functools import lru_cache
from math import cos, factorial, isqrt, pi, sin, sqrt, tanh

from scipy.optimize import brentq

from certificate import Box, SCALE, box


def join(x, y):
    return Box(x.lo, y.hi)


def span(l, h):
    return join(box(l), box(h))


# cos(sqrt(t)), sinc(sqrt(t)), including negative t.
def series(n):
    return [(box(Q((-1)**i, factorial(2*i))),
             box(Q((-1)**i, factorial(2*i+1)))) for i in range(n+1)]


C13, C20 = series(13), series(20)


def trig(t, fine=False):
    assert -5*SCALE <= t.lo <= t.hi <= 5*SCALE
    coeffs = C20 if fine else C13
    c, s = coeffs[-1]
    for a, b in reversed(coeffs[:-1]):
        c, s = a+c*t, b+s*t
    n = len(coeffs)
    err = box(Q(2*5**n, factorial(2*n)))
    error = Box(-err.hi, err.hi)
    return c+error, s+error


def match(z, v, x, upper, fine=False):
    z, v, x = map(box, (z, v, x))
    C = 1-v
    assert 0 <= x.lo and (x*C*C).hi < 3*SCALE
    h2 = x+2*z
    c, s = trig(x*C*C, fine)
    ch, sh = trig(-h2*v*v, fine)
    if upper:
        return x*C*v*s*sh-c*ch
    return x*C*s*ch-h2*v*sh*c


def suggest(z, v, upper):
    z, v = float(z), float(v)
    C = 1-v
    if not v:
        return (pi/2)**2 if upper else 0.

    def f(k):
        h = sqrt(k*k+2*z)
        if h == 0:
            return -1/v
        y = tanh(h*v)
        return k*sin(k*C)-h*cos(k*C)*(1/y if upper else y)

    k = brentq(f, 0., 1.6/C)
    return k*k


@lru_cache(maxsize=None)
def wave(z, v, upper, fine=False):
    """Bracket x = k^2 or j^2, the level minus z."""
    if (not v or not z) and not upper:
        return box(0)
    scale = 10**9
    mid = round(suggest(z, v, upper)*scale)
    lo = max(Q(0), Q(mid-1, scale))
    hi = Q(mid+1, scale)
    assert match(z, v, lo, upper).hi < 0 < match(z, v, hi, upper).lo
    if fine:
        for _ in range(42):
            m = (lo+hi)/2
            f = match(z, v, m, upper, True)
            if f.hi < 0:
                lo = m
            elif f.lo > 0:
                hi = m
            else:
                raise ArithmeticError("undecided sign")
    return span(lo, hi)


def phi(t, fine=False):
    """tan(sqrt(t))/sqrt(t), increasing even through zero."""
    c, s = trig(Box(t.lo, t.lo), fine)
    C, S = trig(Box(t.hi, t.hi), fine)
    return join(s/c, S/C)


class Split(Exception):
    pass


def data(zl, zh, vl, vh, task, fine=False):
    z, v = span(zl, zh), span(vl, vh)
    C, s = 1-v, 1-2*v

    def level(upper):
        return join(wave(zl, vl, upper, fine), wave(zh, vh, upper, fine))

    x, y = level(False), level(True)
    if task == 'gap':
        return y-x
    h, e = x+2*z, y+2*z
    A, B = x+z, y+z
    if (e*v*v).hi > 5*SCALE:
        raise Split
    p = h*v*phi(-h*v*v, fine)
    n = 1/phi(-e*v*v, fine)  # v*m
    if x.lo > 0:
        r = p/x
    elif (x*C*C).hi < 2*SCALE:
        r = C*phi(x*C*C, fine)
    else:
        raise Split
    if task in {'down', 'end', 'small'}:
        def moment(t):
            c, u = trig(Box(t, t))
            return (1+c*u)/(2*c*c)
        # Only an upper bound is needed for these tests.
        U = C*moment((x*C*C).hi)-v*moment((-h*v*v).lo)
    else:
        U = (s+C*p*r+(v*p*p+2*z*r)/h)/2
    Y = (s*v*v+(C/y+v/e)*n*n+2*z*n*v/(y*e))/2   # v^2 times the moment
    if task == 'small':
        return B*v*v*s*s-z*Y
    if task == 'D':
        return v*v*B*U-A*Y
    if task in {'end', 'down'}:
        # Bound R'(x*C^2) from above.
        d = (x*C*C).hi
        if d >= SCALE:
            raise Split
        t = Box(d, d)
        c, u = trig(t)
        # The expansion of -d(sinc(sqrt(t)))/dt through the terms of degrees 0 and 1
        # gives a lower bound for t in [0,1].
        r1 = (u*u/(4*c*c)+u/(2*c*c*c)
              - (box(1)/6-t/60)/(2*c))
        if task == 'end':
            return B*r1/4-Y/(v*v)
        R1 = C*C*C*r1+v*v*v*2/3
        return 4*A/B + 2*n*U/v - 4 + 2*B*R1*v*v/Y
    if min(U.lo, Y.lo) <= 0:
        raise Split
    # Negative-interval square integrals. The upper one includes v^2.
    R = (p+v*(h-p*p))/(2*h)
    S = (n*v+v*(v*v*e-n*n))/(2*e)
    if task == 'z':
        return 2*(S/Y-R/U)
    assert vl > 0
    m = n/v

    def derivative(a, t, l, w, g, b):
        # a = level, t = level-z, l = level+z, w = signed moment,
        # g = interface slope, b = negative square integral.
        H = C/t+v/l
        I = 1/(t*l)
        if task == 'Jz':
            dt = 2*b/w
            dl = dt+2
            dg = dl*b
            dH = -C*dt/(t*t)-v*dl/(l*l)
            dI = -I*(dt/t+dl/l)
            dw = H*g*dg+dH*g*g/2+g*I+z*(dg*I+g*dI)
            return (dt+1)/a-dw/w
        da = 2*a/w
        dg = l-g*g+da*b
        F, E = 1/t+1/l, C/(t*t)+v/(l*l)
        dH = 1/l-1/t-da*E
        dI = -I*da*F
        dw = -1+H*g*dg+dH*g*g/2+z*(dg*I+g*dI)
        L = (2-dw)/w
        if task == 'Jv':
            return L
        assert task == 'Jvv'
        dda = da*L
        db = (1+(dg-g*g-2*v*g*dg)/l-da*(g-v*g*g)/(l*l))/2
        ddg = da-2*g*dg+dda*b+da*db
        ddH = 2*da*(1/(t*t)-1/(l*l))-dda*E+2*da*da*(C/(t*t*t)+v/(l*l*l))
        ddI = I*(da*da*(F*F+1/(t*t)+1/(l*l))-dda*F)
        ddw = (H*(dg*dg+g*ddg)+2*dH*g*dg+ddH*g*g/2
               +z*(ddg*I+2*dg*dI+g*ddI))
        return -(ddw+L*dw)/w

    return (derivative(B, y, e, Y/(v*v), m, S/(v*v))
            -derivative(A, x, h, U, p, R))


def cover(task, zl, zh, vl, vh, sign):
    initial = tuple(map(Q, (zl, zh, vl, vh)))
    stack = [(*initial, 0)]
    count = depth = 0
    while stack:
        a, b, c, d, j = stack.pop()
        try:
            val = data(a, b, c, d, task)
            if task == 'z':
                val -= data(a, b, Q(1, 2), Q(1, 2), task)
            if (val*sign).lo > 0:
                count += 1
                depth = max(j, depth)
                continue
        except Split:
            pass
        if j >= 34:
            raise ArithmeticError(task, a, b, c, d)
        if b-a > (d-c)*(1+4*a):
            m = (a+b)/2
            stack.extend([(a, m, c, d, j+1), (m, b, c, d, j+1)])
        else:
            m = (c+d)/2
            stack.extend([(a, b, c, m, j+1), (a, b, m, d, j+1)])
    print(task, sign, *(str(q) for q in initial), count, depth)


def regions():
    cover('small', '0', '.0625', '.18', '.38', 1)
    cover('end', '0', '.0625', '.5', '.5', -1)
    cover('down', '0', '.0625', '.38', '.5', -1)
    cover('D', '.0625', '.25', '0', '.06', -1)
    cover('D', '.0625', '.25', '.5', '.5', -1)
    cover('Jv', '.0625', '.25', '.06', '.24', 1)
    cover('Jv', '.0625', '.25', '.35', '.5', -1)
    cover('Jz', '.0625', '.25', '.24', '.35', -1)
    cover('Jvv', '.0625', '.25', '.24', '.35', -1)
    cover('D', '.0625', '.128', '.16', '.16', 1)
    cover('z', '.0625', '.128', '.06', '.16', 1)
    cover('z', '.128', '.25', '0', '.38', 1)
    cover('D', '.25', '4.5', '0', '.5', -1)


@lru_cache(maxsize=None)
def angular(t, n=512):
    # Integrate on the two halves of the positive line using right sums.
    # After clearing denominators, the square root is rounded upwards.
    i, j = t.numerator, t.denominator
    D = 4*j*j*n*n
    K = 10**12
    total = 0
    for k in range(1, n+1):
        for u, v in ((k, n), (n, k)):
            a = 4*j*(j*u*u+(i-j)*v*v)
            b = 5*i*(i-j)*v*v
            c = 80*i*i*j*j*u*u*v*v
            total += 2*D*K//(a+b+isqrt((a-b)**2+c)+1)
    return Q(total, n*K)


def cross_step(zl, zh, vl, vh):
    # Upper gap and lower level bounds for every step in the rectangle.
    G = wave(zh, vh, True).upper()+zh-wave(zl, vl, False).lower()-zl
    B = wave(zl, vl, True).lower()+zl

    # T <= t forces A >= B/t.
    def large(k):
        t = Q(k, 1000)
        factor = max(Q(0), 9-4*(1-2*vh)*B/(t*zh))
        return angular(t) > box(zh).sqrt().upper()*factor/5

    lo, hi = 1900, 8000
    if not large(lo):
        return False
    while lo+1 < hi:
        m = (lo+hi)//2
        if large(m):
            lo = m
        else:
            hi = m
    t = Q(lo, 1000)
    A = G/(t-1)
    if A <= zl:
        return True
    P = max(Q(0), zl-A*(1-2*vl))
    L3 = P*P/(A+zh)
    a, b = 0, 10**7
    while a+1 < b:
        m = (a+b)//2
        if Q(m, 10**7)**3 <= L3:
            a = m
        else:
            b = m
    L = Q(a, 10**7)
    assert 0 <= L**3 <= L3 < Q(b, 10**7)**3
    S = P*(1+L+L*L/3)
    F = 2*t/(1+4*zh/Q('9.869'))
    assert F > 3
    return t*(F*zl*(1+8*S/(5*(A-zl)))+(F-2)*S-P) > A+zh


def contacts():
    z = Q(1, 64)
    assert wave(z, Q(1, 2), True).upper()+z < Q(18, 5)
    stack = [(z, Q(1, 4), Q(0), Q(1, 2), 0)]
    count = depth = 0
    while stack:
        a, b, c, d, j = stack.pop()
        if cross_step(a, b, c, d):
            count += 1
            depth = max(depth, j)
            continue
        if j >= 26:
            raise ArithmeticError(a, b, c, d)
        if b-a > d-c:
            m = (a+b)/2
            stack.extend([(a, m, c, d, j+1), (m, b, c, d, j+1)])
        else:
            m = (c+d)/2
            stack.extend([(a, b, c, m, j+1), (a, b, m, d, j+1)])
    print("Excluded contacts for the gap", count, depth)


def switch():
    from caps import decimal
    a, b = Q(".1269991546023315430"), Q(".1269991546023315433")
    q, r = Q(".139131365016002918189"), Q(".139131365016002918440")
    h = Q(5, 10**21)
    half = Q(1, 2)
    for z, t, side in [(a, q, -1), (b, r, 1)]:
        for v, sign in [(t-h, -1), (t+h, 1)]:
            assert (data(z, z, v, v, 'D', True)*sign).lo > 0
        diff = data(z, z, t-h, t+h, 'gap', True)-data(z, z, half, half, 'gap', True)
        assert (diff*side).lo > 0
    v, w = Q(".139131365016002915"), Q(".139131365016002921")
    assert data(a, b, v, v, 'D', True).hi < 0 < data(a, b, w, w, 'D', True).lo
    xi = 2*span(a, b).sqrt()
    mean = 1-2*span(v, w)
    gap = 4*data(a, b, half, half, 'gap', True)
    assert Q(".71273881500120797") < xi.lower() <= xi.upper() < Q(".71273881500120799")
    assert Q(".7217372699679941") < mean.lower() <= mean.upper() < Q(".7217372699679942")
    assert Q("9.7659115823553608") < gap.lower() <= gap.upper() < Q("9.7659115823553610")
    print("transition in a/q", decimal(xi))
    print("positive mean at tie", decimal(mean))
    print("normalized gap at tie", decimal(gap))


def fold():
    from caps import decimal
    a, b = Q(".2327519749452404820"), Q(".2327519749452404840")
    q, r = Q(".28953426204625459698"), Q(".28953426204625459742")
    h = Q(1, 10**20)
    for z, t, side in [(a, q, 1), (b, r, -1)]:
        for v, sign in [(t-h, 1), (t+h, -1)]:
            assert (data(z, z, v, v, 'Jv', True)*sign).lo > 0
        assert (data(z, z, t-h, t+h, 'D', True)*side).lo > 0
    v, w = Q(".289534262046254550"), Q(".289534262046254650")
    assert data(a, b, w, w, 'Jv', True).hi < 0 < data(a, b, v, v, 'Jv', True).lo
    xi = 2*span(a, b).sqrt()
    assert Q(".96488750628296660") < xi.lower() <= xi.upper() < Q(".96488750628296662")
    print("coalescence in a/q", decimal(xi))
    print("coalescing switch", decimal(span(v, w)))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    switch()
    fold()
    contacts()
    regions()
