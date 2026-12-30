"""Interval proof of changes of support in a six-peak Robin ratio problem.

The incoming residual includes contact at a midpoint of zero negative
mass. At this event an equivalent outgoing parametrization starts with
zero contact length. Both implicit derivatives are validated.
"""

from flint import acb, arb, arb_mat, arb_series, ctx

SEEDS = [
    (
        0,
        (2, 2),
        "60.68351982330013 314.4219267165331 0.08596844004033462 0.0142197270507967 0.002066422016809295 0.01421972705079669",
    ),
    (
        1,
        (1, 2),
        "50.99654203814841 279.3116663852081 0.2237459128730225 -0.003947601567143084 0.01906006224779774 0.01906006224779776",
    ),
    (
        0,
        (1, 1),
        "33.11332583870243 199.4840083752366 0.4934966643097921 0.03797081906095988 0.02124032429706084 0.03797081906095989",
    ),
    (
        1,
        (0, 1),
        "26.82293055607522 167.5771480110526 0.5958594331969883 -0.02975757416624739 0.05247361784808596 0.05247361784808599",
    ),
]

RANGES = [
    ("0.085968440040334376", "60.68351982330011", "27.343", "17.348"),
    ("0.223745912873021872", "50.99654203814838", "26.056", "12.485"),
    ("0.493496664309792140", "33.11332583870243", "34.403", "24.152"),
    ("0.595859433196987892", "26.82293055607523", "36.566", "21.539"),
]


# Variables T, eta, rho, x_left, x_right, x_N with x = sinh(theta).


def derivative(x):
    return x[1] if isinstance(x, arb_series) else arb(0)


def scalar_integrals(T, H, x, small):
    """Length, mass, and negative contribution to the squared y norm.

    Integrate from the node to sinh(theta) = x. Compute partial derivatives
    under the integral sign at fixed endpoint and add the endpoint derivative.
    """
    a = arb(1) / 2
    tau = T - 1

    def fields(z, analytic=False):
        z2 = z * z
        d = 1 - tau * z2
        D = d * (d + H) * (1 + z2)
        den = D.sqrt(analytic=analytic) if isinstance(D, acb) else D.sqrt()
        l = d / (a * den)
        m = a * H / (d * den)
        j = m * z2 / T
        return [
            l,
            m,
            j,
            l * (-z2 / 2) * (1 / d - 1 / (d + H)),
            m * z2 / 2 * (3 / d + 1 / (d + H)),
            j * (z2 / 2 * (3 / d + 1 / (d + H)) - 1 / T),
            -l / (2 * (d + H)),
            m * (1 / H - 1 / (2 * (d + H))),
            j * (1 / H - 1 / (2 * (d + H))),
        ]

    def integrate(index):
        tol = arb("1e-39" if small else "1e-13")

        def f(z, analytic):
            return x * fields(z * x, analytic)[index]

        r = acb.integral(f, 0, 1, rel_tol=tol, abs_tol=tol)
        assert r.imag.contains(0) and r.real.is_finite()
        return r.real

    vals = [integrate(i) for i in range(9)]
    return [vals[:3], vals[3:6], vals[6:9], fields(x)[:3]]


def quantities(z, small):
    T, H, _, x, y, v = z
    return [scalar_integrals(T, H, t, small) for t in (x, y, v)]


def integrate_jet(x, T, H, table):
    a, b, c, d = table
    if not isinstance(x, arb_series):
        return a
    return [
        arb_series([f, dt * derivative(T) + dh * derivative(H) + dx * derivative(x)])
        for f, dt, dh, dx in zip(a, b, c, d)
    ]


def equations(z, changing, counts, ints, after=False, tests=False):
    T, H, rho, x, y, v = z
    a = arb(1) / 2
    tau = T - 1
    M = -rho
    if tests:
        assert 0 < rho < 1 and T > 1 and H > tau * (1 + M)
        assert v > 0
        if sum(counts) == 4:
            assert x + y > 0
        for i, xi in enumerate((x, y)):
            if i != changing:
                assert xi + v > 0
            elif not after:
                assert xi > 0

    def side(i, s, steps, e):
        D = 1 - tau * s * s
        if tests:
            assert D > 0
        u = (1 + s * s).sqrt()
        k = (1 + H / D).sqrt()
        h = ((1 + M) * D / H).sqrt()
        c = (1 + h * h).sqrt()
        U, V = c * u + h * k * s, c * s + h * k * u
        p, q = a * (h * u + c * k * s), a * (h * s + c * k * u)
        L, B, J = integrate_jet(s, T, H, ints[i])
        L += (c + h).log() / a
        A = 0
        margin = s + v if after else None
        for j in range(steps + 1):
            b = V * q - U * p
            E = (q / V - T * p / U) / tau
            if tests:
                assert U > 0 and V > 0 and q > 0 and b > 0
                assert T * p * p < q * q
            if j == steps:
                mu = (q / V - p / U) / tau
                A += mu
                J -= mu * V * V / T
                if tests:
                    assert mu > 0
                break
            mu = 2 * b / (T * V * V - U * U)
            A += mu
            J -= mu * V * V / T
            p -= mu * U
            q -= T * mu * V
            w = 2 * a * b / (q * q - p * p + a * a * M)
            if tests:
                assert mu > 0 and q < 0 and T * p * p < q * q and 0 < w < 1
            L += ((1 + w) / (1 - w)).log() / (2 * a)
            slack = 1 + M - b * w / (a * (1 + (1 - w * w).sqrt()))
            if i == changing and j == 0 and not after:
                margin = slack
            elif tests:
                assert slack > 0
            c = 1 / (1 - w * w).sqrt()
            U, p = c * (U + w * p / a), c * (p + a * w * U)
            V, q = -c * (V + w * q / a), -c * (q + a * w * V)
        return E - e, L, A, B, -J, margin

    rows = [
        side(0, x, counts[0], arb(3) / 5),
        side(1, y, counts[1], arb(4) / 5),
        side(2, v, 0, 0),
    ]
    pieces = rows[:2] + [rows[-1]] * (2 * (4 - sum(counts)))
    L, A, B, my = [sum(r[i] for r in pieces) for i in range(1, 5)]
    margin = rows[changing][-1]
    if tests:
        assert my > 0 and A > 0 and B > 0
    switch = z[3 + changing] - v
    return [r[0] for r in rows] + [L - 1, B - rho * A, switch, margin, -A / my]


def jacobian(z, i, counts, small=False, after=False, tests=False):
    arrays = quantities(z, small)
    f = equations(z, i, counts, arrays, after, tests)
    jets = []
    for j in range(6):
        vec = [arb_series([v, int(k == j)]) for k, v in enumerate(z)]
        jets.append([derivative(y) for y in equations(vec, i, counts, arrays, after)])
    return f, arb_mat(jets).transpose()


def block(A, n=6):
    return arb_mat([[A[j, k] for k in range(6)] for j in range(n)])


def certify(changing, counts, row, window):
    c = [arb(x).mid() for x in row.split()]
    for _ in range(2):
        f, D = jacobian(c, changing, counts, True)
        step = block(D).solve(arb_mat([[x] for x in f[:6]]))
        c = [(x - step[j, 0]).mid() for j, x in enumerate(c)]
    r = arb("1e-23")
    w = [r * i for i in (100, 500, 1, 1, 1, 1)]
    box = [arb(x, v) for x, v in zip(c, w)]
    F, _ = jacobian(c, changing, counts, True)
    f, D = jacobian(box, changing, counts, False, False, True)
    D0 = block(D)
    Y = arb_mat([[D0[i, j].mid() for j in range(6)] for i in range(6)]).inv()
    step = Y * arb_mat([[x] for x in F[:6]])
    err = arb_mat([[int(i == j) for j in range(6)] for i in range(6)]) - Y * D0
    residual = max(
        (
            (abs(step[i, 0]) + sum(w[j] * abs(err[i, j]) for j in range(6))) / w[i]
        ).upper()
        for i in range(6)
    )
    print("rho,T,bound", box[2].str(22), box[0].str(22), residual.str(3), flush=True)
    assert residual < arb(1) / 4

    def implicit(D, side):
        mat = arb_mat(
            [[D[j, k] if j < 5 else int(k == 2) for k in range(6)] for j in range(6)]
        )
        vel = mat.solve(arb_mat([[int(j == 5)] for j in range(6)]))

        def rate(j):
            return sum(D[j, k] * vel[k, 0] for k in range(6))

        assert side * rate(6) > 0
        print(
            "slope, slack rate, curvature",
            vel[0, 0].str(12),
            rate(6).str(9),
            rate(7).str(10),
            flush=True,
        )
        return rate(7)

    left = implicit(D, -1)
    box[3 + changing] = -box[5]
    counts = list(counts)
    counts[changing] -= 1
    g, E = jacobian(box, changing, counts, False, True, True)
    assert all(x.contains(0) for x in g[:5])
    right = implicit(E, 1)
    assert left > right
    for x, s, step in zip(
        (box[2], box[0], left, right), window, ("1e-18", "1e-14", ".001", ".001")
    ):
        assert arb(s) < x < arb(s) + arb(step)


if __name__ == "__main__":
    ctx.prec = 220
    ctx.cap = 2
    for row, window in zip(SEEDS, RANGES, strict=True):
        certify(*row, window)
