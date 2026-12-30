"""Exact coefficient checks for the nonnegative-mean gap comparison.

Work in Z[x,l,w] up to the substitution l=(1+sqrt(2)*y)/(1+y).
The final coefficients are integer pairs in Z[sqrt(2)].
"""
from collections import defaultdict
from math import comb


class Poly(dict):
    """Sparse polynomials in x, l, w with integer coefficients."""

    def __neg__(self):
        return Poly({p: -a for p, a in self.items()})

    def __add__(self, other):
        z = defaultdict(int, self)
        for p, a in poly(other).items():
            z[p] += a
        return Poly({p: a for p, a in z.items() if a})

    __radd__ = __add__

    def __sub__(self, other):
        return self+(-poly(other))

    def __rsub__(self, other):
        return poly(other)+(-self)

    def __mul__(self, other):
        z = defaultdict(int)
        other = poly(other)
        for (i, j, k), a in self.items():
            for (u, v, r), b in other.items():
                z[i+u, j+v, k+r] += a*b
        return Poly({p: a for p, a in z.items() if a})

    __rmul__ = __mul__

    def diff(self, axis):
        z = Poly()
        for p, a in self.items():
            if p[axis]:
                q = list(p)
                q[axis] -= 1
                z[tuple(q)] = a*p[axis]
        return z


def poly(a):
    if isinstance(a, Poly):
        return a
    assert isinstance(a, int)
    return Poly({(0, 0, 0): a}) if a else Poly()


x = Poly({(1, 0, 0): 1})
l = Poly({(0, 1, 0): 1})
w = Poly({(0, 0, 1): 1})


def numerator(axis):
    """Clear the distinct positive factors of the logarithmic derivatives."""
    b2 = 2-l*l
    B = l*b2*(1+x*x)+2*x
    C = l*(1+x*x)+2*x
    N = (l*l-1)*l*x*x
    factors = [(x, 2), (1+l*x, 2), (B+N, 2), (B, 2), (C-N*w, 2),
               (l*x+b2, -2), (C, -2), (B+N*w, -3),
               (l*l*B+b2*N*w, -1), (1-x*x*w, -1)]
    # L = log(kernel^2). Compute L_x or 5 L_l - 2 w(1-w) L_w + 6 w - 4.
    den = poly(1)
    num = poly(0) if axis == 0 else 6*w-4
    for f, m in factors:
        term = f.diff(0) if axis == 0 else 5*f.diff(1)-2*w*(1-w)*f.diff(2)
        num = num*f+m*term*den
        den = den*f
    return num


def expand(v, axis, bound, deg):
    """Substitute t/(bound*(1+t)), multiplying by [bound*(1+t)]^deg."""
    out = defaultdict(int)
    for p, a in v.items():
        d = deg-p[axis]
        assert d >= 0
        q = list(p)
        for i in range(d+1):
            q[axis] = p[axis]+i
            out[tuple(q)] += a*comb(d, i)*bound**d
    return Poly({p: v for p, v in out.items() if v})


def radical(v, deg):
    """Multiply the result of substituting l by (1+y)^deg."""
    out = defaultdict(lambda: [0, 0])
    for (i, j, k), a in v.items():
        assert j <= deg
        for r in range(j+1):
            c = a*comb(j, r)*2**(r//2)
            for t in range(deg-j+1):
                out[i, r+t, k][r % 2] += c*comb(deg-j, t)
    return {p: (a, b) for p, (a, b) in out.items() if a or b}


def positive(a, b):
    """Strict positivity of a + b sqrt(2) by integer comparisons."""
    if a >= 0 and b >= 0:
        return a+b > 0
    if a < 0:
        return b > 0 and a*a < 2*b*b
    return a*a > 2*b*b


def expanded(axis):
    v = numerator(axis)
    deg = tuple(max(p[i] for p in v) for i in range(3))
    v = expand(v, 0, axis+1, deg[0])
    v = expand(v, 2, 1, deg[2])
    return deg, radical(v, deg[1])


def certificate():
    if not __debug__:
        raise RuntimeError("run the certificate without -O")
    for axis in (0, 1):
        degree, coeffs = expanded(axis)
        assert degree == ((15, 21, 4), (17, 21, 4))[axis]
        assert len(coeffs) == (1680, 1820)[axis]
        assert all(positive(a, b) for a, b in coeffs.values())
        print(f"Derivative {axis+1}, degrees {degree}, "
              f"verified {len(coeffs)} strictly positive coefficients.")


def quadrature_checks():
    """Compare the transformed integral to the weighted squares."""
    from math import sqrt, tanh
    import numpy as np
    from cells import at_slope, mode_integrals, quadrature

    r, weights = quadrature(164)
    w = 1-r*r
    worst = 0.
    for a in [.5, 1., 2., 4., 6.]:
        for p in [.08, .25, .5, .8, .95]:
            T = 1+p*(1/tanh(a/2)**2-1)
            cell = at_slope(a, 1, T, -1, 164)
            X = cell.cut*sqrt((T-1)/(T-cell.cut**2))
            D = sqrt(T-1+X**2)
            x = X/D
            b = tanh(a*(.5-cell.length))
            j = 1-b*b
            l = sqrt(1+j)
            U = j*x*x/(2*x/l+b*b*(1+x*x))
            C = j*x*x/(1+2*x/l+x*x)
            integrand = (2*x*(1+l*x)/(l*(l*x+b*b))*(1+U)*(1-C*w)/
                         ((1+U*w)**1.5*np.sqrt((1-x*x*w)*(1+U*w*b*b/(l*l)))))
            u, y = mode_integrals(cell, 164)
            diff = abs(1-weights@integrand-T*(u-y)/(cell.A*j*(1+D*D)))
            worst = max(worst, diff)
    print(f"25 integral comparisons, largest absolute error {worst:.3g}")
    assert worst < 1e-8


if __name__ == "__main__":
    certificate()
    quadrature_checks()
