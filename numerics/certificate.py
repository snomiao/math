"""Global rational certificates for the two-mass cell problems.

The first example uses a=1/2, variation one, and mean 1/10. The second
locates the switch of the optimal mean. Floating-point quadrature only
proposes cuts and brackets in the independent coarse cover. All accepted
inequalities use integers, rational endpoints and math.isqrt.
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
    """Positive series with a geometric bound for the remaining terms."""
    assert 0 <= v.lo and v.hi < SCALE
    power, ratio, total = v, v*v, box(0)
    for j in range(24 if 5*v.hi < 2*SCALE else 240):
        total += power/(2*j+1)
        power *= ratio
    return total+Box(0, (power/(1-ratio)).hi)


def central(T, z, eta):
    """Integrate the three series with a uniform bound for all tails.

    U(w) = ((1-w)(1-d*w))^(-1/2), d = (1+eta/T)/(1+eta).
    Its coefficients lie in [0,1] by comparison with d=1.
    The scaled coefficients U_n*z^(2n) satisfy a three-term
    recurrence obtained by logarithmic differentiation of U. Track
    U_n-d*U_(n-1) separately to prevent amplification of roundoff.
    Multiply U by (1-w)/(1-w/T) for length and by its reciprocal
    for mass, with w=v^2. For the weighted upper square use
    w/(1-w) times U. The resulting coefficients at n have
    absolute value at most n+1. After integration they contribute
    at most z^(2n+1) each, since (n+1)/(2n+1) <= 1.
    """
    assert T.lo > SCALE and eta.lo > 0 and 0 < z.lo <= z.hi < SCALE
    d = (1+eta/T)/(1+eta)
    z2 = z*z
    inv_t = 1/T
    prev, cur = box(0), box(1)
    diff = box(1)
    length, mass, moment = box(0), box(0), box(0)
    left, right, weight = box(0), box(0), box(0)
    power = z
    for j in range(48 if 5*z.hi < 3*SCALE else 130):
        left = cur+z2*(left*inv_t-prev)
        right = cur+z2*(right-prev*inv_t)
        weight = z2*(weight+prev)
        length += left/(2*j+1)
        mass += right/(2*j+1)
        moment += weight/(2*j+1)
        diff = z2*((1-d)*cur+2*j*diff)/(2*j+2)
        nxt = d*z2*cur+diff
        prev, cur = cur, nxt
        power *= z2
    tail = (power/(1-z2)).hi
    err = Box(-tail, tail)
    den = (T*(1+eta)).sqrt()
    return (2*(z*length+err)/den, eta*(z*mass+err)/(2*den),
            eta*(z*moment+err)/(2*den*T*T))


def data(T, z, eta):
    """Quadratic free match, jump and contact values at a=1/2."""
    length, B, I = central(T, z, eta)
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
    upper_mass = A*v*v/(r*(1-b*b))-I
    return length+2*inverse_tanh(b), A, B, M, M*A+B-(T-1)*upper_mass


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
            return data(t, cut, Box(lo.lo, hi.hi))[1:4]
    raise AssertionError("could not bracket the half-cell length")


def matching(T, z, seed, radius, target=Q(1, 2)):
    """Bracket the matching parameter uniformly for every cut in z."""
    low, high = seed-radius, seed+radius
    assert data(T, z, box(low))[0].lower() > target
    assert data(T, z, box(high))[0].upper() < target
    return data(T, z, Box(box(low).lo, box(high).hi))[1:]


def branch(t, cut, eta, target=Q(1, 2), balance=Q(9, 11)):
    """Enclose the first root and the sign test m_y-m_u at a fixed ratio."""
    T, z, e = box(t), Q(cut), Q(eta)
    dz, de = Q("1e-22"), Q("1e-18")
    rho = box(balance)
    for sign in (-1, 1):
        p = box(z+sign*dz)
        # This loop only tightens the length bracket at one endpoint.
        low, high = e-de, e+de
        for _ in range(28):
            mid = (low+high)/2
            length = data(T, p, box(mid))[0]
            if length.lower() > target:
                low = mid
            elif length.upper() < target:
                high = mid
            else:
                raise ArithmeticError("length comparison unresolved")
        A, B, _, _ = matching(T, p, (low+high)/2, (high-low)/2, target)
        assert (sign*(B-rho*A)).hi < 0
    # The root lies inside. The slope condition selects the first root.
    Z = Box(box(z-dz).lo, box(z+dz).hi)
    A, B, M, difference = matching(T, Z, e, de, target)
    assert (M+rho).lo > 0
    return A, difference


def fine(pivot):
    """Use the unique crossing, independently of the coarse interval cover."""
    rho = box(Q(9, 11))
    lower, upper = "5.35350366047584905", "5.35350366047584907"
    z = box(Q("0.57747555172663778241755"))
    A, B, M, _ = matching(box(Q(lower)), z, Q("5.42412560852164828744569"), Q("1e-20"))
    assert (A*M+B).lower() > Q(11, 16)*max(0, (M+rho).upper())
    A, B, _, _ = matching(box(Q(upper)), z, Q("5.42412560852164824713864"), Q("1e-20"))
    assert (B-rho*A).hi < 0
    t0, t1 = "5.47026557610635550", "5.47026557610635551"
    assert 5 < Q(lower) < Q(upper) < Q(t0) < Q(t1) < pivot
    A0, m0 = branch(Q(t0), "0.20762850298462995362285008",
                    "46.43622480245844565654910084")
    A1, m1 = branch(Q(t1), "0.20762850298462992355624090",
                    "46.43622480245845927127525044")
    assert m0.hi < 0 < m1.lo
    # A_rho decreases. Bound (T_g-1) A_rho(T_g) between endpoint products.
    g0, g1 = "6.07082419037077851", "6.07082419037077855"
    assert Q(g0) < (Q(t0)-1)*A1.lower()*40/11
    assert Q(g1) > (Q(t1)-1)*A0.upper()*40/11
    print(f"{lower} < ratio infimum < {upper}")
    print(f"{t0} < ratio at the unique gap minimum < {t1}")
    print(f"{g0} < gap infimum < {g1}")


def relative_gap(target, tanh_half, left, right):
    """At zero mean enclose the sharp gap divided by the positive grid gap.

    The length returned by data() is a/q when the cell is rescaled to
    background 1/2. A is then half the dimensionless terminal slope.
    """
    s = Q(target)
    t = box(Q(tanh_half))+box(Q("1e-22"))*Box(-SCALE, SCALE)
    assert inverse_tanh(Box(t.lo, t.lo)).upper() < s/2
    assert inverse_tanh(Box(t.hi, t.hi)).lower() > s/2
    lo, hi = Q(left[0]), Q(right[0])
    # At balance one T_at is coth(s/2).
    assert 1 < lo < hi < 1/t.upper()
    A0, m0 = branch(lo, *left[1:], s, Q(1))
    A1, m1 = branch(hi, *right[1:], s, Q(1))
    assert m0.hi < 0 < m1.lo
    return 2*(Box(box(lo).lo, box(hi).hi)-1)*Box(A1.lo, A0.hi)*(2*t/(1-t*t))


def transition():
    low, high = "2.50492098941596", "2.50492098941597"
    g0 = relative_gap(
        low, "0.84897216078346387738326022",
        ("1.15600306735696185", "0.75844998942821328532387846", "1.86756413110964568799661711"),
        ("1.15600306735696187", "0.75844998942821282443633734", "1.86756413110964864162464367"))
    g1 = relative_gap(
        high, "0.84897216078346527361461130",
        ("1.15600306735696009", "0.75844998942821487162054817", "1.86756413110963299777793233"),
        ("1.15600306735696011", "0.75844998942821441073300705", "1.86756413110963595140595889"))
    assert Q(low) < Q(high) and g1.upper() < 1 < g0.lower()
    print(f"{low} < signed/grid transition in a/q < {high}")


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
    fine(pivot)
    transition()


if __name__ == "__main__":
    check()
