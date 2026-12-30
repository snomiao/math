"""Prove a change of boundary support in a sharp Robin ceiling.

The positive mass is one and the negative mass is one tenth. Find
the ratio ceiling where the right atom first has zero end derivative
of the cost. Derivatives are for analytic extensions on each side.
"""

from flint import arb, arb_mat, arb_series, ctx
from robin_chain_cert import derivative
from robin_corner import bracket, branch, fields, parse, quantities

SEED = """1.2159428007018773 0.10919497719560844 24.901819569367831
1.3805260026260304 -0.39390914212206385"""


def evaluate(z, small):
    table = quantities(z, small)

    def system(x, b, r):
        v, g = branch(x + [b], r, table)
        T, M = x[:2]
        A = g / (T - 1)
        my = A * (M + r - v[5]) / (T - 1)
        # Rows for the two Robin ends, length, mass and Gamma.
        return [v[0], v[1], v[3], v[4], -v[2], -my / (M + r), A]

    a = arb(1) / 2
    b = arb(25)
    r = arb(1) / 10
    f = system(z, b, r)
    cols = []
    for i in range(7):
        params = [arb_series([v, int(i == j)]) for j, v in enumerate([*z, b, r])]
        if i == 5:
            # Derivative of e(t) at exterior length zero.
            params[5] = arb_series([b, a * a - b * b])
        values = system(params[:5], *params[5:])
        cols.append([derivative(v) for v in values])
    D = arb_mat(cols).transpose()
    H = arb_mat([[D[i, j] for j in range(5)] for i in range(5)])
    return arb_mat([[v] for v in f[:5]]), H, D, f[6], f[5]


def certify():
    ctx.prec = 220
    ctx.cap = 2
    c = parse(SEED)
    for _ in range(2):
        f, H, *_ = evaluate(c, True)
        u = H.solve(f)
        c = [(x - u[j, 0]).mid() for j, x in enumerate(c)]
    radii = [arb("1e-22") * v for v in (1, 10, 100, 5, 1)]
    box = [arb(x, r) for x, r in zip(c, radii)]
    f = evaluate(c, True)[0]
    _, H, D, A, slope = evaluate(box, False)
    Y = arb_mat([[H[i, j].mid() for j in range(5)] for i in range(5)]).inv()
    I = arb_mat([[int(i == j) for j in range(5)] for i in range(5)])
    E = I - Y * H
    u = Y * f
    factor = max(
        (
            (abs(u[i, 0]) + sum(abs(E[i, j]) * radii[j] for j in range(5))) / radii[i]
        ).upper()
        for i in range(5)
    )
    print("Contraction", factor.str(8))
    assert factor < arb(1) / 4
    T, M, eta, x, y = box
    assert T > 1 and M > 0 and eta > 0 and x + y > 0 and A > 0 and slope < 0
    for j, t in enumerate([x, y]):
        d, _, k, h, c, U, V, P, Q = fields(T, M, eta, t)
        assert (
            d > 0
            and k > 0
            and h > 0
            and U > 0
            and V > 0
            and Q > 0
            and T * P * P < Q * Q
        )
        Z = V * V / T - U * U
        assert Z > 0 if j else Z < 0
    B = arb_mat([[D[i, j] for j in range(1, 5)] for i in range(4)])

    def response(j):
        v = B.solve(arb_mat([[-D[i, j]] for i in range(4)]))

        def row(i):
            return D[i, j] + sum(D[i, k + 1] * v[k, 0] for k in range(4))

        return row(4), row(5)

    g, high = response(0)
    d, cross = response(5)
    r = response(6)[0]
    rho = arb(1) / 10
    assert d > 0 and g < 0
    low = high - g * cross / d
    assert (cross - g / (M + rho)).contains(0)
    beta = (1 + M) / 2
    center = d / (2 * A * 25 * M)
    width = -d * beta / (2 * 25 * M * g)
    shift = width + (1 - rho) * r / (2 * g)
    bracket(T, "1.215942800909294468")
    bracket(A, "25.10546881365371559", 17)
    bracket(M, "0.109194977156416314")
    bracket(g, "-46421.839", 3)
    bracket(d, "292093.183", 3)
    bracket(r, "-64414.993", 3)
    bracket(high, "36054.705", 3)
    bracket(low, "787.423", 3)
    bracket(center, "2130.985135", 6)
    bracket(width, "0.639152245", 9)
    bracket(shift, "1.2635727", 7)
    for label, v in zip(
        (
            "T",
            "A",
            "M",
            "Gamma_T",
            "D",
            "Gamma_rho",
            "high",
            "low",
            "height",
            "width",
            "shift",
        ),
        (T, A, M, g, d, r, high, low, center, width, shift),
    ):
        print(label, v.str(23))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    certify()
