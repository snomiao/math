"""Global rational certificate for the first Neumann ratio and gap.

The example uses a=1/2, variation one, and mean 1/10. Floating-point
quadrature only proposes cuts and brackets. All accepted inequalities
and coverage checks use integers, rational endpoints and math.isqrt.
Run with ordinary assertions enabled.
"""
from fractions import Fraction as Q
from math import isqrt

from cells import cell, first_root


SCALE = 10**31


class Box:
    """Outward enclosures with integer endpoints in units of 1/SCALE."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.lo, self.hi = lo, hi

    def __neg__(self):
        return Box(-self.hi, -self.lo)

    def __add__(self, w):
        w = box(w)
        return Box(self.lo+w.lo, self.hi+w.hi)

    __radd__ = __add__

    def __sub__(self, w):
        return self+(-box(w))

    def __rsub__(self, w):
        return box(w)+(-self)

    def __mul__(self, w):
        w = box(w)
        prod = (self.lo*w.lo, self.lo*w.hi, self.hi*w.lo, self.hi*w.hi)
        return Box(min(prod)//SCALE, -((-max(prod))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, w):
        if type(w) is int and w > 0:
            return Box(self.lo//w, -((-self.hi)//w))
        w = box(w)
        assert w.lo > 0
        inv = Box(SCALE**2//w.hi, -((-SCALE**2)//w.lo))
        return self*inv

    def __rtruediv__(self, w):
        return box(w)/self

    def sqrt(self):
        assert self.lo >= 0
        return Box(isqrt(self.lo*SCALE), isqrt(self.hi*SCALE)+1)

    def lower(self):
        return Q(self.lo, SCALE)

    def upper(self):
        return Q(self.hi, SCALE)


def box(v):
    if isinstance(v, Box):
        return v
    assert isinstance(v, (int, Q))
    z = SCALE*v.numerator
    return Box(z//v.denominator, -((-z)//v.denominator))


def inverse_tanh(v):
    """Series through v^47 and a geometric bound for the remaining terms."""
    assert 0 <= v.lo and v.hi < SCALE
    power, ratio, total = v, v*v, box(0)
    for j in range(24):
        total += power/(2*j+1)
        power *= ratio
    return total+Box(0, (power/(1-ratio)).hi)


def central(T, z, eta):
    """Integrate the two series with a uniform bound for both tails.

    U(w) = ((1-w)(1-d*w))^(-1/2), d = (1+eta/T)/(1+eta).
    Its coefficients lie in [0,1] by comparison with d=1.
    The scaled coefficients U_n*z^(2n) satisfy a three-term
    recurrence obtained by logarithmic differentiation of U.
    Multiply U by (1-w)/(1-w/T) for length and by its reciprocal
    for mass, with w=v^2. The resulting coefficients at n have
    absolute value at most n+1. After integration they contribute
    at most z^(2n+1) each, since (n+1)/(2n+1) <= 1.
    """
    assert T.lo > SCALE and eta.lo > 0 and 0 < z.lo <= z.hi < SCALE
    d = (1+eta/T)/(1+eta)
    z2 = z*z
    c1, c2 = z2*(1+d), z2*z2*d
    inv_t = 1/T
    prev, cur = box(0), box(1)
    length, mass = box(0), box(0)
    left, right = box(0), box(0)
    power = z
    for j in range(48):
        left = cur+z2*(left*inv_t-prev)
        right = cur+z2*(right-prev*inv_t)
        length += left/(2*j+1)
        mass += right/(2*j+1)
        nxt = ((2*j+1)*c1*cur-2*j*c2*prev)/(2*j+2)
        prev, cur = cur, nxt
        power *= z2
    tail = (power/(1-z2)).hi
    err = Box(-tail, tail)
    den = (T*(1+eta)).sqrt()
    return 2*(z*length+err)/den, eta*(z*mass+err)/(2*den)


def data(T, z, eta):
    """Quadratic free match, jump and contact values at a=1/2."""
    length, B = central(T, z, eta)
    root = T.sqrt()
    r = 1-z*z/T
    k = (1+eta*r/(1-z*z)).sqrt()
    left = root*(1-z*z)
    linear = (T-1)*z*(k+1/k)
    square = T*root-z*z/root
    b = 2*left/(linear+(linear*linear+4*square*left).sqrt())
    slope = k*z/root
    A = (slope+b)/(2*(1+slope*b))
    v, u = z/T+k*b/root, 1+slope*b
    M = (T*v*v-u*u)/(r*(1-b*b))
    return length+2*inverse_tanh(b), A, B, M


def certified(T, z, proposal=None):
    """Enclose the unique matching parameter before evaluating the graph."""
    assert 5 < T < 6
    if proposal is None:
        proposal = cell(.5, 1, float(T), float(z), 40).eta
    e = Q(str(float(proposal)))
    t, cut = box(T), box(z)
    for j in (12, 11, 10, 9):
        lo = box(e*(1-Q(1, 10**j)))
        hi = box(e*(1+Q(1, 10**j)))
        if (data(t, cut, lo)[0].lower() > Q(1, 2) and
                data(t, cut, hi)[0].upper() < Q(1, 2)):
            return data(t, cut, Box(lo.lo, hi.hi))[1:]
    raise AssertionError("could not bracket the half-cell length")


def check():
    if not __debug__:
        raise RuntimeError("run the certificate without -O")
    rho = box(Q(9, 11))
    ratio_lo, ratio_hi = Q("5.35350366"), Q("5.35350367")
    gap_lo, gap_hi = Q("6.0708"), Q("6.07083")
    pivot = Q("5.49")
    C = Q("4.08298")
    # C < coth(1/4), so throughout the search B_0/A_0 > 9/11.
    assert inverse_tanh(box(1/C)).lower() > Q(1, 4)
    assert 6 < C*C
    assert pivot*(C*C-pivot)/(C*C*(pivot-1)) > Q(9, 11)
    # The constant ground-state trial gives A' <= 11/16.
    A, B, M = certified(ratio_lo, Q("0.577475551757662"))
    assert (A*M+B).lower() > Q(11, 16)*max(0, (M+rho).upper())
    # Strict negativity gives a first root, persisting for nearby T.
    assert ratio_lo < ratio_hi < pivot
    A, B, _ = certified(ratio_hi, Q("0.57747555110570"))
    assert (B-rho*A).hi < 0
    T = Q("5.47026556")
    assert ratio_hi < T < pivot
    A, B, _ = certified(T, Q("0.207628552"))
    assert (B-rho*A).hi < 0 and (T-1)*A.upper()*40/11 < gap_hi

    # For T >= pivot use the single-level bound. Below pivot,
    # cover intervals backwards using a supporting line at each
    # upper endpoint u, valid for EVERY competing ratio <= u.
    assert (1-1/pivot)*C*20/11 > gap_lo
    u, count = pivot, 0
    while u > ratio_lo:
        c = first_root(.5, 1, float(u), 9/11, 32)
        A, B, M = certified(u, Q(str(float(c.cut))), c.eta)
        assert (M+rho).lo > 0
        d = ((A*M+B)/(M+rho)).lower()
        assert d > 0
        boundary = 1+gap_lo*11/(40*d)
        l = Q(int(boundary*10**12)+1, 10**12)
        assert 1 < l < u and (l-1)*40*d/11 > gap_lo
        u, count = l, count+1
        assert count <= 1000
    print("Neumann n=2, a=1/2, norm=1, mean=1/10")
    print(f"{ratio_lo} < ratio infimum < {ratio_hi}")
    print(f"{gap_lo} < gap infimum < {gap_hi}")
    print(f"Verified {count} covering intervals with rational bounds.")


if __name__ == "__main__":
    check()
