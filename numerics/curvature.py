"""Integer certificate for the endpoint curvature inequality.

The bounded variables are z, y, m/b, h/m. Splitting the square
(z, m/b) into two triangles resolves the simultaneous limit at zero.
All arrays have Python integer entries, including matrix products.
"""
from collections import defaultdict
from math import comb
import numpy as np


class Poly(dict):
    """Sparse integer polynomials in x, X, m, h, d."""

    def __neg__(self):
        return Poly({p: -a for p, a in self.items()})

    def __add__(self, other):
        result = defaultdict(int, self)
        for p, a in poly(other).items():
            result[p] += a
        return Poly({p: v for p, v in result.items() if v})

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-poly(other))

    def __rsub__(self, other):
        return poly(other)+(-self)

    def __mul__(self, other):
        result = defaultdict(int)
        other = poly(other)
        for (i, j, k, l, n), a in self.items():
            for (p, q, r, s, t), b in other.items():
                result[i+p, j+q, k+r, l+s, n+t] += a*b
        return Poly({p: v for p, v in result.items() if v})

    __rmul__ = __mul__

    def diff(self, axis):
        result = Poly()
        for p, a in self.items():
            if p[axis]:
                q = list(p)
                q[axis] -= 1
                result[tuple(q)] = a*p[axis]
        return result


def poly(c):
    if isinstance(c, Poly):
        return c
    assert isinstance(c, int)
    return Poly({(0, 0, 0, 0, 0): c}) if c else Poly()


def numerator(extra):
    x, X, m, h, d = (Poly({tuple(int(i == j) for j in range(5)): 1}) for i in range(5))
    u = X-m
    H = x+X*X
    A = x+m*m
    V = A+2*m*u
    Y = A+(m+h)*u
    L = x*u*u+Y*Y
    N = (A-m)*H-h*u*u
    D = d*L+N

    def dot(F):
        return 2*x*F.diff(0)+(X-H)*F.diff(1)

    main = A*L-2*m*V*(x*u+(h-m)*Y)
    corr = ((3*V+2*dot(V))*L-2*V*dot(L))*D-V*(dot(N)*L-N*dot(L))
    return (5*main+2*extra*m*V*L)*D*D+5*m*V*corr


def degree(v):
    return tuple(max(vals) for vals in zip(*v))


def convert(v):
    # z=sqrt(1-X), y=x/z^2, f=m, r=h/m, t=d*z.
    result = defaultdict(int)
    for (i, j, k, l, n), a in v.items():
        power = j
        for s in range(power+1):
            result[2*i+2+2*s-n, i, k+l, l, n] += a*comb(power, s)*(-1)**s
    return Poly({p: v for p, v in result.items() if v})


def array(v):
    assert all(min(p) >= 0 for p in v)
    a = np.zeros(tuple(d+1 for d in degree(v)), dtype=object)
    for p, val in v.items():
        a[p] = val
    return a


def matrix(deg, lo=0, hi=1, den=1):
    # Form (den*(1+t))^n F((lo+hi*t)/(den*(1+t))).
    n = deg
    mat = np.zeros((deg+1, n+1), dtype=object)
    for i in range(deg+1):
        for j in range(i+1):
            term = den**(n-i)*comb(i, j)*lo**(i-j)*hi**j
            for k in range(n-i+1):
                mat[i, j+k] += term*comb(n-i, k)
    return mat


def shift(deg):
    # t = (9+v)/10.
    mat = np.zeros((deg+1, deg+1), dtype=object)
    for i in range(deg+1):
        for j in range(i+1):
            mat[i, j] = 10**(deg-i)*comb(i, j)*9**(i-j)
    return mat


def trans(a, i, mat):
    return np.moveaxis(np.moveaxis(a, i, -1) @ mat, -1, i)


def box(a, steps):
    for i, args in enumerate(steps):
        op = shift(a.shape[i]-1) if args is None else matrix(a.shape[i]-1, *args)
        a = trans(a, i, op)
    return a


def triangle(w, option):
    result = Poly()
    for (z, y, f, r, t), c in w.items():
        if option == 0:
            result[z+f, y, f, r, t] = c
        elif option == 1:
            result[z, y, f+z, r, t] = c
    return result


def identity_check(v, extra):
    """Evaluate independently before substitution, including the derivatives."""
    for x, X, m, h, d in [(2, 3, 1, 4, 7), (7, 5, 4, 1, 6), (5, 6, 2, 1, 9)]:
        u = X-m
        H = x+X*X
        A = x+m*m
        Y = A+(m+h)*u
        V = A+2*m*u
        L = x*u*u+Y*Y
        N = (A-m)*H-h*u*u
        D = d*L+N
        du = X-H
        dV = 2*x+2*m*du
        dY = 2*x+(m+h)*du
        dL = 2*x*u*u+2*x*u*du+2*Y*dY
        dN = 2*x*H+(A-m)*(2*x+2*X*du)-2*h*u*du
        C = ((3*V+2*dV)*L-2*V*dL)*D-V*(dN*L-N*dL)
        target = (5*(A*L-2*m*V*(x*u+(h-m)*Y))+2*extra*m*V*L)*D*D+5*m*V*C
        assert target == sum(a*x**i*X**j*m**k*h**l*d**n for (i, j, k, l, n), a in v.items())


def certificate():
    if not __debug__:
        raise RuntimeError("run the certificate without -O")
    for extra in (0, 1):
        v = numerator(extra)
        assert degree(v) == (7, 7, 9, 6, 2)
        identity_check(v, extra)
        w = convert(v)
        assert degree(w) == (22, 7, 14+extra, 6, 2)
        if extra:
            w = Poly({p: c*27**p[2]*50**(15-p[2]) for p, c in w.items()})
        for opt in (0, 1):
            a = array(triangle(w, opt))
            b = box(a, [(), (2, 3), (), ((3, 4, 2) if extra else (0, 3, 2)), None])
            assert all(isinstance(v, int) for v in b.flat)
            assert b.min() >= 0
            nonzero = np.count_nonzero(b)
            assert nonzero == ((40320, 61792), (45696, 65688))[extra][opt]
            print(f"region {extra}, triangle {opt+1}, {nonzero} positive entries in {b.size}")


if __name__ == "__main__":
    certificate()
