"""Exact polynomial checks of the small-mean ratio expansion.

Integrate the two pieces separately in their local time and match
both initial data. Compare the remainders modulo the cut cubic to the
inputs of the CapRatio.correction theorem. Only rational coefficients
are used. The sparse polynomial type is shared with curvature.py.
"""
from fractions import Fraction as Q

from curvature import Poly, poly


t, L, v, lam, g = (Poly({tuple(int(i == j) for j in range(5)): 1}) for i in range(5))


def power(p, n):
    r = poly(1)
    for _ in range(n):
        r *= p
    return r


def sub(p, axis, value):
    total = Poly()
    for exp, a in p.items():
        term = list(exp)
        term[axis] = 0
        total += Poly({tuple(term): a})*power(value, exp[axis])
    return total


def at(p, x):
    return sub(p, 0, x)


def integrate(p):
    return Poly({(n+1, *rest): Q(a, n+1) for (n, *rest), a in p.items()})


def advance(z, slope=0):
    left = integrate(integrate(z[0]))+slope*t
    right = at(left, L)+at(left.diff(0), L)*t-integrate(integrate(z[1]))
    return left, right


def endpoint(z):
    return at(z[1], 1+L)


def integral(z):
    return at(integrate(z[1]), 1+L)-at(integrate(z[0]), L)


x2, x3 = L*L, L*L*L
R3 = (L+1)*(L+3)
third = Poly({(0, 0, 0, 0, 0): Q(1, 3)})
half = Poly({(0, 0, 0, 0, 0): Q(1, 2)})
R = R3*third


def remainder(p):
    p = sub(p, 2, R)
    quotient = -5*x2-2*L+2
    while any(e[1] >= 3 for e in p):
        new = Poly()
        for (a, n, b, c, d), coeff in p.items():
            if n < 3:
                new += Poly({(a, n, b, c, d): coeff})
            else:
                new += Poly({(a, n-3, b, c, d): coeff})*half*quotient
        p = new
    return p


def check():
    r = (t, t+L)
    f = advance((poly(1), poly(1)), 1)
    p = advance(f)
    i = advance(r)
    u = advance(p)
    A, B = [], []
    for a, b, c, y, z in zip(r, f, p, i, u):
        first = b*b+2*c-2*v*(b-a)
        next_term = (2*(1+lam)*(z+b*c)+lam*v*(2*y+2*b*a-2*c-b*b)
                     -lam*g*a*a-v*first)
        A.append(first)
        B.append(next_term)
    j = endpoint((p[0].diff(0), p[1].diff(0)))
    assert not 3*j+2*power(1+L, 3)-1
    assert not 3*at(A[0], L)-x2*(R3-3*v)
    E = ((1+lam)*endpoint((u[0].diff(0), u[1].diff(0)))
         +lam*v*endpoint((i[0].diff(0), i[1].diff(0)))
         -(1-lam)*v*v-lam*g*(2*L+1)-endpoint(f)*j)
    K = integral(A)
    assert not (15*K-10*power(L, 5)-50*power(L, 4)-(80-20*v)*x3
                -(50-30*v)*x2-10*L-5*v-1)
    assert not remainder(180*K-115*x2-210*L-122)
    assert not remainder(6*K.diff(1)-3*x2-18*L-14)
    assert not remainder(3*K.diff(2)-(2*L-1)*(2*L+3))
    assert not remainder(180*at(B[0], L)+x2*(
        180*g*lam-77*x2*lam+18*x2-230*L*lam+20*L-178*lam-28))
    assert not remainder(90*E+180*g*L*lam+90*g*lam-5*x2*lam+35*x2
                         -30*L*lam+30*L-28*lam-38)
    assert not remainder(15120*(integral(B)+endpoint(A)*j)
                         -15120*g*x2*lam+35280*g*lam-9573*x2*lam+23047*x2
                         -30894*L*lam+67386*L-25206*lam+54594)
    print("Verified the cut and end conditions, mass polynomial and six cubic remainders.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
