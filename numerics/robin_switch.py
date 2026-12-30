"""Rigorous coexistence of gap minimizers, for 1 <= p <= 1.0001.

Every input in the support table is a rational trial parameter.
Neither stationarity nor a computed nonlinear root is assumed. All
strict comparisons use Arb ball arithmetic. Run with assertions on.
"""

import itertools

from flint import arb, ctx

# Columns are the ratio, M, eta, and the two outward angles.
LEFT = """
1.230 .070679 22.966150 1.101271 -.422511
1.240 .110277 23.218338 1.077023 -.428002
1.260 .118152 22.741918 1.039642 -.434032
1.290 .130442 22.196786 .989036 -.439984
1.320 .143334 21.815957 .943839 -.443036
1.360 .161511 21.510322 .890337 -.443747
"""
RIGHT = """
1.360 .183944 23.299578 .889884 -.391413
1.440 .227675 23.220549 .800115 -.390697
1.550 .297110 23.984378 .702775 -.379270
1.700 .412298 26.265644 .600672 -.354861
1.900 .613281 31.362860 .497385 -.317216
2.100 .891681 39.278051 .416295 -.278961
2.300 1.293626 51.393832 .348432 -.241591
2.500 1.915035 70.809504 .288399 -.204951
"""
A = arb(1) / 2


def parse(row):
    return [arb(x) for x in row.split()]


def support(row, panels=32):
    """Lower bound on M times the positive mass plus the negative mass."""
    t, m, eta, p, q = row
    assert t > 1 and m > -1 and eta > 0 and p + q > 0
    J = A * A * (1 + (1 + eta) / t)
    out = -J
    for h, b in ((p, 0), (q, 25)):
        u, v = h.cosh(), h.sinh()
        D = 1 - (t - 1) * v * v
        assert D > 0
        k = (1 + eta / D).sqrt()
        y = ((1 + m) * D / eta).sqrt()
        c = (1 + y * y).sqrt()
        U, V = c * u + y * k * v, c * v + y * k * u
        P, Q = y * u + c * k * v, y * v + c * k * u
        assert U > 0 and V > 0 and Q > 0 and t * P * P < Q * Q
        Z = V**2 / t - U**2
        if Z * (b * b - A * A) > J and Z > 0:
            e = (A * A + J / Z).sqrt()
            assert b > e > A
            tail = Z * e + J * ((A / e).atanh() - (A / b).atanh()) / A
        else:
            assert Z < 0 or Z * (b * b - A * A) < J
            tail = Z * b
        d = y.asinh()
        out += tail + A / t * (
            -(t * u * u - v * v) * (y * c - d)
            + (D + eta) * (y * c + d)
            - 2 * k * (t - 1) * u * v * y * y
        )
    # The integrand is concave, hence the chord sum is a lower bound.
    step = (p + q) / panels
    for i in range(panels + 1):
        D = 1 - (t - 1) * (-p + i * step).sinh() ** 2
        assert D > 0
        out += A / t * step * (D * (D + eta)).sqrt() * (1 if i in (0, panels) else 2)
    return out


def check_rows(text, r, gap, count=20):
    rows = [parse(row) for row in text.strip().splitlines()]
    margins = []
    for x, y in itertools.pairwise(rows):
        assert x[0] < y[0]
        for j in range(1, count + 1):
            row = [(a * (count - j) + b * j) / count for a, b in zip(x, y)]
            left = row[0] - (y[0] - x[0]) / count
            m = row[1]
            assert m > 0 and r > 0
            margins.append(support(row) * (left - 1) / (m + r) - gap)
    assert all(x > arb(".01") for x in margins)
    return len(margins)


def upper(r, family):
    rho, width, slack = arb(r), arb("1e-5"), arb(".00065")
    if family == 1:
        p, y, mid = arb(".175"), arb(".873"), 8
        interior = [arb(".419")]
    else:
        p, y, mid = arb(".06059"), 1 - width, 27
        interior = parse(".3301 .3843 .4580 .5490")
    sites = [arb(0)] + interior + [y]
    mass = (
        [p * (1 - slack)]
        + [(slack - rho) / len(interior)] * len(interior)
        + [(1 - p) * (1 - slack)]
    )
    assert (1 + rho - 2 * slack) * (-width.log() / 10000).exp() < 1 + rho

    # Use the first and second roots below 35. The two positive
    # steps have 35 times width less than one, so testing functions
    # vanishing at both of their starts excludes any third root.
    def residual(level):
        def transfer(d, coef, u, v):
            if coef > 0:
                z = coef.sqrt()
                c, s = (z * d).cosh(), (z * d).sinh() / z
            else:
                assert coef < 0
                z = (-coef).sqrt()
                c, s = (z * d).cos(), (z * d).sin() / z
            return c * u + s * v, coef * s * u + c * v

        x, f, g = arb(0), arb(1), arb(0)
        for i, (t, w) in enumerate(zip(sites, mass)):
            if i:
                assert t > x
                f, g = transfer(t - x, A * A, f, g)
            f, g = transfer(width, A * A - level * w / width, f, g)
            x = t + width
        if family == 1:
            f, g = transfer(1 - x, A * A, f, g)
        return g + 25 * f

    assert residual(arb(0)) > 0
    assert residual(arb(mid)) < 0 and residual(arb(35)) > 0
    assert 35 * width < 1
    edges = []
    for a, b, sign in ((0, mid, 1), (mid, 35, -1)):
        lo, hi = arb(a), arb(b)
        for _ in range(24):
            t = (lo + hi) / 2
            value = sign * residual(t)
            if value > 0:
                lo = t
            else:
                assert value < 0
                hi = t
        edges.append((lo, hi))
    return rho, edges[1][1] - edges[0][0]


MIDDLE = """
1.300 .1363 22.8 .976 -.412
1.360 .172668 22.4165 .890169 -.41668
1.440 .218 22.5 .800 -.42
1.500 .256 23.0 .746 -.417
"""


def main():
    ctx.prec = 160
    cuts = (
        ".09",
        ".095",
        ".098",
        ".10",
        ".102",
        ".103",
        ".104",
        ".105",
        ".106",
        ".108",
        ".11",
    )
    tests = [upper(r, 1 if j < 6 else 2) for j, r in enumerate(cuts)]
    low, high = arb(".09"), arb(".11")
    assert tests[0][1] < arb("5.49") and tests[-1][1] < arb("5.17")

    # At rho=.09 all ratios through 1.222 are impossible.
    assert support(parse("1.222 -.09 22 1.10 -.4")) > arb(".10")
    left = parse(LEFT.strip().splitlines()[0])
    assert support(left) * arb(".222") / (left[1] + low) > arb("5.52")
    nl = check_rows(LEFT, low, arb("5.49"))

    # At rho=.11 the one-level lower bound covers all T >= 2.5.
    d = (A / 25).atanh() / A
    l = (1 + d) / 3
    assert d < l
    K = 3 * A / (A * l).tanh()
    assert K * (1 - 1 / arb("2.5")) > arb("5.2")
    nr = check_rows(RIGHT, high, arb("5.17"))

    # Scale the left trial to the smaller mean, and bound the
    # support inequality from below with the larger rho.
    nm = 0
    for (l, gap), (r, _) in itertools.pairwise(tests):
        upper_gap = gap * (1 - l) / (1 - r)
        assert upper_gap < arb("5.52")
        nm += check_rows(MIDDLE, r, upper_gap, 90)

    delta = A / (A.cosh() * (A * A.cosh() + 25 * A.sinh()) * A).sqrt()
    assert (1 + delta) / (1 - delta) > arb("1.36")
    assert arb("5.17") / arb(".91") > arb("5.52")
    print("11 step brackets, endpoint subintervals", nl, nr)
    print(nm, "rectangles exclude all minimizing ratios in [1.30,1.50]")


if __name__ == "__main__":
    main()
