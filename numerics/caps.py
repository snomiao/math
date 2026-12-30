"""Outward bounds for the principal gap at the sup norm.

The constants for 0 < a/q <= 1/2, the switch, and the optimal
gap at a/q = 1/2 are checked using integers and rational arithmetic.
"""
from fractions import Fraction as Q
from math import factorial, isqrt

from certificate import Box, box


def ceil_root(x, scale=10**5):
    k = isqrt(x.numerator*scale**2//x.denominator)
    if k*k*x.denominator < x.numerator*scale**2:
        k += 1
    return Q(k, scale)


def threshold():
    # The angular integral at T = 27/8, d = 4. Both summands
    # decrease, so right sums give lower bounds.
    t = Q(27, 8)
    a, b = (t-1)/4, t*(t-1)/4

    def lower(h, k, x):
        return 2/(h+k+ceil_root((h-k)**2+t*t*x*x))

    total = Q(0)
    for i in range(1, 33):
        x = Q(i, 32)
        total += lower(1+a*x*x, b*x*x, x)+lower(a+x*x, b, x)
    assert total/32 > Q("1.005")
    assert 4*Q(15, 8)**2*(1-1/t) > Q("9.87")
    print(f"Angular right sum > 1.005, ratio threshold > {t}")


def trig(x, hyperbolic=False, degree=16):
    """Return sin and cos or sinh and cosh, with Taylor remainders."""
    x = box(x)
    assert x.lower() >= 0 and x.upper() < Q(3, 2)
    e = box(5*Q(3, 2)**(degree+1)/factorial(degree+1))
    sin, cos, term = box(0), box(1), box(1)
    for i in range(1, degree+1):
        term = term*x/i
        if i % 2:
            sin += term
            if not hyperbolic:
                term = -term
        else:
            cos += term
    err = Box(-e.hi, e.hi)
    return sin+err, cos+err


def table():
    sn, cs = trig(Q(15, 16))
    sh, ch = trig(Q(15, 16), True)
    assert (cs*ch-sn*sh).lo > 0
    ends = [18, 20, 22, 25, 30, 35, 40, 45, 47, 50]
    bounds = [17, 21, 28, 40, 65, 100, 170, 240, 330]
    assert len(ends) == len(bounds)+1
    for lo, hi, d in zip(ends, ends[1:], bounds):
        v, w, D = Q(lo, 100), Q(hi, 100), Q(d, 100)
        k = box(D/4).sqrt()
        h = box(D/4+Q(1, 8)).sqrt()
        j = box((Q("9.87")+D)/4).sqrt()
        sn, cs = trig(k*(1-w))
        sh, ch = trig(h*w, True)
        assert cs.lo > 0 and ch.lo > 0 and (k*sn*ch-h*sh*cs).lo > 0
        sn, cs = trig(j*(1-v))
        sh, ch = trig(j*v, True)
        assert cs.lo > 0 and ch.lo > 0 and (cs*ch-sn*sh).lo > 0
    print(f"Verified {len(bounds)} exclusions covering [9/50,1/2].")


def match(t, v, upper):
    z = Q(1, 16)
    k, h = box(t-z).sqrt(), box(t+z).sqrt()
    sn, cs = trig(k*(1-v), degree=40)
    sh, ch = trig(h*v, True, degree=40)
    return k*sn/cs-h*(ch/sh if upper else sh/ch)


def bracket(f, lo, hi, n):
    assert f(lo).hi < 0 and f(hi).lo > 0
    for _ in range(n):
        mid = (lo+hi)/2
        value = f(mid)
        if value.hi < 0:
            lo = mid
        elif value.lo > 0:
            hi = mid
        else:
            raise AssertionError("unresolved interval sign")
    return lo, hi


def level(v, upper):
    a, b = (Q("2.52"), Q("2.58")) if upper else (Q(".063"), Q(".09"))
    lo, hi = bracket(lambda t: match(t, v, upper), a, b, 78)
    return Box(box(lo).lo, box(hi).hi)


def moment(t, v, upper):
    z = Q(1, 16)
    k2, h2 = t-z, t+z
    h = h2.sqrt()
    sh, ch = trig(h*v, True, degree=40)
    p = h*(ch/sh if upper else sh/ch)
    return (1-2*v+p*p*((1-v)/k2+v/h2))/2+z*p/(k2*h2)


def critical(v):
    a, b = level(v, False), level(v, True)
    return b*moment(a, v, False)-a*moment(b, v, True)


def decimal(t, digits=22):
    p = 10**digits
    lo, hi = int(t.lower()*p), int(t.upper()*p)+1

    def show(n):
        return f"{n//p}.{n%p:0{digits}d}"

    return f"({show(lo)}, {show(hi)})"


def optimal():
    # The stationary equation has just one root in (0,9/50).
    lo, hi = Q(".0861010073246077630708"), Q(".0861010073246077630711")
    assert critical(lo).hi < 0 and critical(hi).lo > 0
    v = Box(box(lo).lo, box(hi).hi)
    a = Box(level(lo, False).lo, level(hi, False).hi)
    b = Box(level(lo, True).lo, level(hi, True).hi)
    gap, mean = 4*(b-a), 1-2*v
    assert Q(".82779798535078447385") < mean.lower()
    assert mean.upper() < Q(".82779798535078447386")
    assert Q("9.83876263423615266318") < gap.lower()
    assert gap.upper() < Q("9.83876263423615266319")
    print("switch", decimal(v))
    print("A", decimal(a))
    print("B", decimal(b))
    print("optimal mean", decimal(mean))
    print("sharp gap", decimal(gap))


if __name__ == "__main__":
    threshold()
    table()
    optimal()
