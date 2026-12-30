"""Enclose the free-endpoint profile at fixed mean fraction one half.

The substitution t=exp(-x^2/2) removes both endpoint singularities.
The entire quotient at zero is evaluated with a Taylor remainder.
"""

from math import factorial

from flint import acb, arb, ctx


def moment(c, ell, j):
    assert arb(1) / 20 < c < 1 and 0 <= ell <= 8 and j in (0, 2)
    coeff = [arb((-1) ** i) / factorial(i + 1) for i in range(24)]

    def integrand(x, analytic, near):
        y = x * x
        e = (-y).exp()
        if near:
            q = coeff[-1]
            for a in reversed(coeff[:-1]):
                q = a + y * q
        else:
            q = (1 - e) / y
        return (-(j + 1) * y / 2).exp() / (c * q + ell * e).sqrt(analytic=analytic)

    tol = arb("1.e-23")
    v = sum(
        acb.integral(
            lambda x, analytic, f=f: integrand(x, analytic, f),
            a,
            b,
            rel_tol=tol,
            abs_tol=tol,
        )
        for a, b, f in [(0, 1, True), (1, 12, False)]
    )
    assert v.real.is_finite() and v.imag.contains(0)
    # The radicand exceeds 1/40 on [0,1], so an inverse square root
    # has Lipschitz constant below 127. Tail <= 5*exp(-72).
    one = arb(1)
    error = arb(127) / factorial(25) + 5 * (-arb(72)).exp()
    assert (one - (-one).exp() - one / factorial(25)) / 20 > one / 40
    assert 40 * arb(40).sqrt() / 2 < 127 and 20 / (one - (-arb(144)).exp()) < 25
    return v.real + arb(0, error.upper())


def test(ell, c):
    k = arb(1) / arb(2).sqrt()
    c = arb(c)
    for _ in range(5):
        r = moment(c, ell, 2) / 2 - c
        h = arb("1e-8")
        der = (moment(c + h, ell, 2) - moment(c - h, ell, 2)) / (4 * h) - 1
        c = (c - r / der).mid()
    c = arb(c, "1e-19")
    assert moment(c.lower(), ell, 2) / 2 > c.lower()
    assert moment(c.upper(), ell, 2) / 2 < c.upper()
    R = moment(c, ell, 0)
    lam = c + ell - ell * (k * k / c).log()
    cost = k * R + lam / k
    print("ell", ell.str(17))
    for x in (c, R, lam, cost):
        print(x.str(24))
    return c, R, lam, cost


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    ctx.prec = 180

    def bracket(x, s, digits=14):
        low = arb(s)
        assert low < x < low + arb(10) ** (-digits)

    rows = [
        ("0", ".55", "2.14502939711102", "2.27514724881254"),
        (".25", ".48", "1.99485288073432", "2.41818701179757"),
        ("1", ".4", "1.68436041596370", "2.66194726291037"),
        ("4", ".25", "1.17600680520279", "1.97133805481294"),
    ]
    for e, seed, width, value in rows:
        _, R, _, cost = test(arb(e), seed)
        bracket(R, width)
        bracket(cost, value)
    # Dilation at the stationary endpoint gives twice the kinetic
    # energy as ell+R/2. The derivative is minus entropy divided by k.
    for i in range(2):
        ell = arb("1.50370416511507") + i * arb("1e-14")
        _, R, lam, cost = test(ell, ".3175")
        slope = (lam - (ell + R / 2) / 2) * arb(2).sqrt() / ell
        print("slope", slope)
        assert (-1) ** i * slope > 0
        bracket(cost, "2.70288573903870")
        # The left tangent gives an upper bound at the maximum.
        if not i:
            bracket(cost + slope * arb("1e-14"), "2.70288573903870")
    for i in range(2):
        ell = arb("6.79199302229866") + i * arb("1e-14")
        *_, cost = test(ell, ".16694")
        assert (-1) ** i * cost > 0
