"""Two simultaneous strict global minima of the first Robin gap.

Use a common negative mass. Positive mass is one. The proof has
three parts: a square system for equal stationary values, lower
comparisons with positive second derivative near these candidates,
and a covering by lower comparisons for all other ratios.
"""

import itertools

from flint import arb, arb_mat, arb_series, ctx
from robin_chain_cert import derivative, integrate_jet, scalar_integrals
from robin_switch import support

SEED = """.10086119086575902
1.2144515324005507 .0818668541656445 24.61908243869583 1.3917075246347055 -.388349324946024
1.9518646049976995 .6462944759668918 31.84946535035343 .4942984809037091 -.32447914709962117 6.041538045572254"""


def parse(line):
    return [arb(s) for s in line.split()]


def fields(T, M, H, v):
    D = 1 - (T - 1) * v * v
    u = (1 + v * v).sqrt()
    k = (1 + H / D).sqrt()
    h = ((1 + M) * D / H).sqrt()
    c = (1 + h * h).sqrt()
    U, V, P, Q = (
        c * u + h * k * v,
        c * v + h * k * u,
        h * u + c * k * v,
        h * v + c * k * u,
    )
    return D, u, k, h, c, U, V, P, Q


def quantities(z, small):
    T, _, H, x, y = z[:5]
    return [scalar_integrals(T, H, t, small) for t in (x, y)]


def branch(z, rho, table, tests=False):
    """Matching, tail if present, length, mass balance and stationarity."""
    a = arb(1) / 2
    T, M, H, x, y = z[:5]
    L = 0
    A = 0
    B = 0
    my = 0
    out = []
    tail = len(z) == 6
    e = z[-1] if tail else arb(25)
    J = a * a * (1 + (1 + H) / T)
    if tests:
        assert T > 1 and M + rho > 0 and 0 < rho < 1 and H > 0 and x + y > 0
    for j, (v, b) in enumerate(((x, 0), (y, e))):
        D, _, k, h, c, U, V, P, Q = fields(T, M, H, v)
        if tests:
            assert D > 0 and U > 0 and V > 0 and Q > 0 and T * P * P < Q * Q
        Z = V * V / T - U * U
        if tests and not j:
            assert Z < 0
        out.append(V * (P + b * U / a) - k / (T - 1))
        m = a * k / ((T - 1) * U * V)
        l, w, u = integrate_jet(v, T, H, table[j])
        L += l + (h + c).log() / a
        B += w
        A += m
        my += m * V * V / T - u
    if tail:
        if tests:
            assert a < e < 25 and Z > 0
        out.append((e * e - a * a) * Z - J)
        L += (((e + a) / (e - a)).log() - ((25 + a) / (25 - a)).log()) / (2 * a)
    elif tests:
        assert Z < 0 or (25 * 25 - a * a) * Z < J
    if tests:
        assert A > 0 and my > 0 and B > 0
    out.extend([L - 1, B - rho * A, M + rho - (T - 1) * my / A])
    return out, (T - 1) * A


def full(vec, tables, tests=False):
    low, g = branch(vec[1:6], vec[0], tables[0], tests)
    high, h = branch(vec[6:], vec[0], tables[1], tests)
    return low + high + [g - h], g


def system(z, small=False, tests=False):
    """For the Jacobian, columns follow the order in SEED."""
    tables = [quantities(z[1:6], small), quantities(z[6:], small)]
    f, g = full(z, tables, tests)
    D = []
    for j in range(12):
        jets = [arb_series([x, int(j == i)]) for i, x in enumerate(z)]
        cols, _ = full(jets, tables)
        D.append([derivative(x) for x in cols])
    return arb_mat([[x] for x in f]), g, arb_mat(D).transpose()


def bracket(x, lo, n=18):
    y = arb(lo)
    assert y < x < y + arb(10) ** (-n)


def crossing():
    """Bound the scaled residual and derivative of one Newton step."""
    c = [x.mid() for x in parse(SEED)]
    for _ in range(2):
        f, _, D = system(c, True)
        step = D.solve(f)
        c = [(x - step[j, 0]).mid() for j, x in enumerate(c)]
    w = [arb("1e-23") * t for t in (1, 1, 1, 40, 2, 2, 2, 2, 40, 1, 1, 10)]
    box = [arb(x, r) for x, r in zip(c, w)]
    f, _, _ = system(c, True)
    _, g, D = system(box, False, True)
    Y = arb_mat([[D[i, j].mid() for j in range(12)] for i in range(12)]).inv()
    step = Y * f
    err = arb_mat([[int(i == j) for j in range(12)] for i in range(12)]) - Y * D
    q = max(
        (
            (abs(step[i, 0]) + sum(w[j] * abs(err[i, j]) for j in range(12))) / w[i]
        ).upper()
        for i in range(12)
    )
    print("Contraction bound", q.str(6))
    assert q < arb("4e-12")
    bracket(box[0], ".100861190865758885")
    bracket(g, "5.395412422008390393")
    bracket(box[1], "1.214451532400550939")
    bracket(box[6], "1.951864604997698532")
    assert all(0 < box[i] < 1 for i in (2, 7))
    print("Negative mass", box[0].str(22), "gap", g.str(22))
    for i, j in ((1, 0), (6, 5)):
        print("coordinates", *[s.str(22) for s in box[i : i + 5]])
        slope = -g / (box[0] + box[i + 1])
        bracket(slope, "-29.52701" if i == 1 else "-7.22127", 5)
        print("slope", slope.str(12))
        # Jacobians of the matching problems at fixed ratio and mass.
        n = 4 if i == 1 else 5
        block = arb_mat([[D[j + p, i + 1 + k] for k in range(n)] for p in range(n)])
        v = block.solve(arb_mat([[-D[j + p, i]] for p in range(n)]))
        assert all(v[k, 0].is_finite() for k in range(n))
        print("tangent", *[v[k, 0].str(12) for k in range(n)])
    return box, g


def val(x):
    return x[0] if isinstance(x, arb_series) else x


def lower(z, rho, integral, tail):
    """Taylor coefficients of the lower bound from the trial curves."""
    T, M, H, x, y = z[:5]
    tau = T - 1
    a = arb(1) / 2
    J = a * a * (1 + (1 + H) / T)
    L = 2 * a / T * integral - J
    assert val(T) > 1 and val(M) > -rho and val(H) > 0 and val(x + y) > 0
    for j, t in enumerate((x, y)):
        D, u, k, h, c, U, V, P, Q = fields(T, M, H, t)
        assert val(D) > 0 and val(U) > 0 and val(V) > 0 and val(Q) > 0
        assert val(Q * Q - T * P * P) > 0
        Z = V * V / T - U * U
        if not j:
            assert val(Z) < 0
        else:
            switch = (625 - a * a) * Z - J
            if tail:
                assert val(Z) > 0 and val(switch) > 0
                e = (a * a + J / Z).sqrt()
                assert a < val(e) < 25
                L += Z * e + J * (
                    ((e + a) / (e - a)).log() - ((25 + a) / (25 - a)).log()
                ) / (2 * a)
            else:
                assert val(Z) < 0 or val(switch) < 0
                L += 25 * Z
        d = (c + h).log()
        L += (
            a
            / T
            * (
                -(T * u * u - t * t) * (h * c - d)
                + (D + H) * (h * c + d)
                - 2 * k * tau * u * t * h * h
            )
        )
    return tau * L / (M + rho)


def quad_jet(z, n):
    """Use interval ranges on each panel for all coefficients."""
    t, _, H, x, y = z
    total = 0
    for i in range(n):
        r = (arb(i, arb(1) / 2) + arb(1) / 2) / n
        v = (x + y) * r - x
        d = 1 - (t - 1) * v * v
        assert val(d) > 0
        total += (d * (d + H) / (1 + v * v)).sqrt()
    return (x + y) * total / n


def curvature(box, radius, hi, panels=256):
    vec = box[6:11] if hi else box[1:6]
    slope = parse(
        "1 1.2178 33.81243 -.471218 .212786"
        if hi
        else "1 97.163 1429.425 -23.82508 -6.90743"
    )
    z = [arb_series([x + radius * d, d]) for x, d in zip(vec, slope)]
    return lower(z, box[0], quad_jet(z, panels), hi)


def local(box, hi, r, order, slabs, N, n):
    """After subtracting the exact tangent, divide the Taylor bound by h^2."""
    ctx.cap = order + 1
    a = curvature(box, 0, hi, N)
    nums = [a[j] * r ** (j - 2) for j in range(2, order)]
    rem = arb(0)
    for i in range(slabs):
        shift = r * arb(2 * i + 1 - slabs, 1) / slabs
        v = curvature(box, shift, hi, n)
        assert v[order].is_finite()
        rem = max(rem, (abs(v[order]) * r ** (order - 2)).upper())
    answer = nums[0] - sum(abs(v) for v in nums[1:]) - rem
    return answer.lower(), rem


# The rows give T, M, eta, theta0 and theta1. They are trial
# curves for lower bounds, with no need for exact matching.
ROWS = """
1.21355000 -0.0456549436 22.7364073731 1.1513224099 -0.3691790259
1.21370000 -0.0124909751 23.2274558001 1.1466158846 -0.3721032467
1.21390000 0.0190268935 23.6931276441 1.1421289494 -0.3746665793
1.21400000 0.0322904488 23.8888292319 1.1402372947 -0.3756853562
1.21415000 0.0502831990 24.1540768891 1.1376683934 -0.3770127502
1.21424000 0.0602504397 24.3009037796 1.1362441115 -0.3777216651
1.21467000 0.1021815206 24.9178065529 1.1302448116 -0.3805062719
1.21470000 0.1048437643 24.9569345483 1.1298635843 -0.3806726318
1.21475000 0.1092207602 25.0212552330 1.1292367428 -0.3809435143
1.21480000 0.1094387392 25.0225024088 1.1291033591 -0.3809821843
1.21500000 0.1095179401 25.0154757782 1.1286639782 -0.3810928037
1.21600000 0.1099142779 24.9805604353 1.1264735873 -0.3816418328
1.22000000 0.1115052156 24.8444634681 1.1178188675 -0.3837713993
1.24000000 0.1195980424 24.2426183048 1.0769266475 -0.3929538012
1.27000000 0.1321935105 23.5472140552 1.0219910326 -0.4028939495
1.30000000 0.1453742756 23.0491280933 0.9732963929 -0.4092626551
1.35000000 0.1687407173 22.5520020868 0.9028975437 -0.4141304260
1.42000000 0.2046358150 22.3707151786 0.8210819974 -0.4128994559
1.50000000 0.2506497311 22.6982085379 0.7444739674 -0.4046262903
1.60000000 0.3165452733 23.7194563664 0.6662006044 -0.3887766499
1.70000000 0.3930678567 25.3173449838 0.6015085066 -0.3699575814
1.78000000 0.4631217652 26.9901798622 0.5568676890 -0.3539768145
1.85000000 0.5318357527 28.7501956131 0.5218196284 -0.3397506294
1.90000000 0.5857040817 30.1875123393 0.4986802505 -0.3295667968
1.93000000 0.6201340329 31.1267348641 0.4854577386 -0.3234704972
1.98000000 0.6813576945 32.8290175423 0.4644037673 -0.3133556929
2.00000000 0.7072895468 33.5606619366 0.4562981349 -0.3093301196
2.05000000 0.7760567915 35.5264438990 0.4367480770 -0.2993261440
2.12000000 0.8828650741 38.6397675188 0.4109057601 -0.2854788037
2.20000000 1.0226494102 42.7977400993 0.3832251880 -0.2698886491
2.40000000 1.4865586329 57.0157276767 0.3205255344 -0.2318835624
2.55000000 2.0033694645 73.2754344012 0.2776117748 -0.2039358487
2.64000000 2.4297464920 86.8715133289 0.2528289885 -0.1871670874
"""

SCALE = 10**8


def cover(lo, hi, rho, g, rows):
    """Work from right to left. Every accepted step is checked again."""
    i = hi
    total = 0
    while i > lo:
        k = next(j for j, (n, _) in enumerate(rows) if n >= i)
        if k == 0:
            t, shape = rows[0]
        else:
            a, p = rows[k - 1]
            t, q = rows[k]
            shape = [(x * (t - i) + y * (i - a)) / (t - a) for x, y in zip(p, q)]
            t = i
        assert t >= i
        M = shape[0]
        assert M + rho > 0
        panels = 256 if i <= 121550000 else 64 if i < 123000000 else 32
        U = support([arb(t) / SCALE, *shape], panels) / (M + rho)
        assert U > 0
        j = max(lo, SCALE + int((SCALE * g / U).upper().floor().unique_fmpz()) + 1)
        assert j < i and (arb(j) / SCALE - 1) * U > g
        i = j
        total += 1
    return total


def outside(box, g):
    rho = box[0]
    start, end = 121344000, 264000000
    assert (
        support(
            [
                arb(start) / SCALE,
                -rho,
                *parse("21.9162065619 1.1591150431 -0.3637555579"),
            ],
            512,
        )
        > 0
    )
    a = arb(1) / 2
    d = (a / 25).atanh() / a
    L = (1 + d) / 3
    assert d < L
    K = 3 * a / (a * L).tanh()
    T = arb(end) / SCALE
    assert K * (1 - 1 / T) > g
    C = K / 3
    assert (C * C - a * a) * T / (T - 1) * 3 / (2 * C) - 2 * C > rho * K / T
    rows = []
    for line in ROWS.strip().splitlines():
        x = line.split()
        rows.append((int(x[0].replace(".", "")), [arb(t) for t in x[1:]]))
        assert len(x[0].split(".")[1]) == 8
    assert all(i < j for (i, _), (j, _) in itertools.pairwise(rows))
    r, s, u, v = 121424000, 121467000, 192700000, 197670000
    for idx, p, q, radius in ((1, r, s, ".00022"), (6, u, v, ".025")):
        assert (
            box[idx] - arb(radius)
            < arb(p) / SCALE
            < box[idx]
            < arb(q) / SCALE
            < box[idx] + arb(radius)
        )
    for lo, hi, budget in ((start, r, 16), (s, u, 470), (v, end, 340)):
        count = cover(lo, hi, rho, g, rows)
        assert count <= budget
        print("subintervals", lo, hi, count)


def boundary(box, g):
    """Vary b0 or b1 with a fixed. Use the traces at the actual ends."""

    def traces(z):
        T, M, H, x, y = z[:5]
        J = (1 + (1 + H) / T) / 4
        for j, c in enumerate((x, y)):
            _, _, _, _, _, U, V, _, _ = fields(T, M, H, c)
            if j == 1 and len(z) == 6:
                yield J / (625 - arb(1) / 4)
            else:
                yield V * V / T - U * U

    l0, l1 = traces(box[1:6])
    h0, h1 = traces(box[6:])
    rho = box[0]
    low, high = box[2] + rho, box[7] + rho
    assert 0 < low < high
    for l, h, d in ((l0, h0, "-1.91214"), (l1, h1, "-.02229")):
        shift = (high * l - low * h) / (high - low)
        bracket(shift, d, 5)
        print("Derivative of crossing mass", shift.str(14))
    s = (1 - rho) / (1 + rho)
    bracket(s, ".816759475758359998")
    bracket((1 + rho) * g, "5.939600144104065084")
    print("Unit budget, mean", s.str(21), "gap", ((1 + rho) * g).str(21))
    for denom, d in ((low, "16.42707"), (high, "1.54771")):
        slope = (1 + rho) ** 2 * g / 2 * ((1 + rho) / denom - 1)
        bracket(slope, d, 5)
        print("Slope in normalized mean", slope.str(14))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    ctx.prec = 220
    ctx.cap = 2
    box, g = crossing()
    boundary(box, g)
    outside(box, g)
    for hi, r, slabs, N in ((False, ".00022", 32, 2048), (True, ".025", 64, 512)):
        a, rem = local(box, hi, arb(r), 9, slabs, N, 32)
        print("Radius", r, "quadratic bound", a.str(6), "remainder cost", rem.str(6))
        assert a > (arb(".5") if hi else arb(4000))
