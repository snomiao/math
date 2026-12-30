"""Rational intervals for the limiting sup norm ratio problem.

The regular and reciprocal charts both use the closed unit square.
Exact differentiation propagates the two first partial derivatives.
"""
from fractions import Fraction as Q
from math import factorial

from certificate import Box, SCALE, box


class Jet:
    __slots__ = ("v", "a", "b")

    def __init__(self, v, a=0, b=0):
        self.v, self.a, self.b = box(v), box(a), box(b)

    def __neg__(self):
        return Jet(-self.v, -self.a, -self.b)

    def __add__(self, t):
        if not isinstance(t, Jet):
            return Jet(self.v+t, self.a, self.b)
        return Jet(self.v+t.v, self.a+t.a, self.b+t.b)

    __radd__ = __add__

    def __sub__(self, t):
        return self+(-t)

    def __rsub__(self, t):
        return -self+t

    def __mul__(self, t):
        if not isinstance(t, Jet):
            return Jet(self.v*t, self.a*t, self.b*t)
        return Jet(self.v*t.v, self.a*t.v+self.v*t.a, self.b*t.v+self.v*t.b)

    __rmul__ = __mul__

    def __truediv__(self, t):
        r = self.v/t.v
        return Jet(r, (self.a-r*t.a)/t.v, (self.b-r*t.b)/t.v)


def coeff(i):
    return [Q(1, factorial(2*i)), Q(1, factorial(2*i+1)),
            Q(2*i+2, factorial(2*i+3)), Q(2**(2*i+3), factorial(2*i+4)),
            Q(2**(2*i+2), factorial(2*i+3))]


N = 11
COEFF = [list(map(box, c)) for c in zip(*(coeff(i) for i in range(N+1)))]


def series(t, k):
    # C, S, A, J, K as functions of the squared argument.
    assert -3*SCALE <= t.v.lo <= t.v.hi <= SCALE
    c = COEFF[k]
    p, d = c[N], box(0)
    for i in range(N-1, -1, -1):
        d, p = d*t.v+p, p*t.v+c[i]
    b = 1 if k >= 3 else 3
    assert -b*SCALE <= t.v.lo
    err = box(2*coeff(N+1)[k]*b**(N+1)).hi
    p += Box(-err, err)
    de = err*(N+1)
    d += Box(-de, de)
    return Jet(p, d*t.a, d*t.b)


def at_least_half(T):
    T.v = Box(max(T.v.lo, SCALE//2), T.v.hi)
    return T


def evaluate(a, l, tail):
    if tail:
        # a = x/ell, l = ell
        x, m, u = a*l, l, a
    else:
        # a = x, l = ell/x
        x, m, u = a, a*l, Jet(1)
    b = 1-x
    t = m*m
    C, S, A, J, K = (series(t, i) for i in range(5))
    w = Jet(1) if tail else l
    V = b*b*w*w*J+u*u*S*S+2*b*w*u*K
    scale = l if tail else a
    R = at_least_half(b*b+scale*scale*V)
    H = w+u*b/R
    h = scale*H
    h.v = Box(h.v.lo, min(h.v.hi, 3*SCALE//2))
    c, s, B = (series(-h*h, i) for i in range(3))
    e = u*V/R*C*c-b*w*w*w*A*c-b*H*H*H*B*C-u*H*w*S*s
    return e, V, R, H


def verify(x, L, tail):
    E, V, R, H = evaluate(Jet(x, 1), Jet(L, 0, 1), tail)
    if E.v.hi < 0:
        return True
    if tail:
        return False
    if E.v.lo > 0:
        return True
    if E.b.hi >= 0:
        return False
    slope = E.a/(-E.b)

    def D(t):
        return t.a+t.b*slope

    psi = D(V)/(2*V.v)-D(R)/R.v
    g = 2+x*psi
    if g.lo <= 0:
        return False
    p = (3+x*psi)*(L+H.v)+x*(slope+D(H))-(V.v+(1-x)*x*D(V)/2)/R.v
    return p.lo > 0


def check(tail):
    count = depth = 0
    stack = [(0, SCALE, 0, SCALE, 0)]
    while stack:
        a, b, c, d, n = stack.pop()
        if verify(Box(a, b), Box(c, d), tail):
            count += 1
            depth = max(depth, n)
            continue
        if n > 32:
            raise ArithmeticError([t/SCALE for t in (a, b, c, d)])
        if b-a > d-c:
            m = (a+b)//2
            stack.extend([(a, m, c, d, n+1), (m, b, c, d, n+1)])
        else:
            m = (c+d)//2
            stack.extend([(a, b, c, m, n+1), (a, b, m, d, n+1)])
    print("reciprocal" if tail else "regular", count, depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check(True)
    check(False)
