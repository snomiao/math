"""Enclose the near-one motion of three optimal-mean transitions.

Use a unit background on the rescaled half cell. Restore physical
units before computing the entropy of the density.
"""

from math import factorial

from flint import acb, arb, arb_mat, arb_series, ctx
from robin_chain_cert import derivative, integrate_jet, scalar_integrals
from robin_corner import bracket, fields, parse
from robin_edge_cert import integral

SEEDS = [
    ("1", "1.156003067356961 0.4574967233555053 1.867564131109644 0.9952446286149792"),
    (".5", "1.084872567583154 0.800844674896674 0.8262766371767165 0.8622307287938016"),
    (".1", "1.01873560953334 0.9713406406438465 0.1517433136786675 0.7548709011337208"),
]


def residual(z, r, table, test=False):
    t, M, h, x = z
    D, _, k, d, c, U, V, P, Q = fields(t, M, h, x)
    L, B, m = integrate_jet(x, t, h, table)
    # The table uses a=1/2. Here the length unit makes a=1.
    xi = L + 2 * (d + c).log()
    A = k / ((t - 1) * U * V)
    my = A * V * V / t - 2 * m
    S = (xi.exp() - (-xi).exp()) / 2
    if test:
        assert t > 1 and M > 0 and h > 0 and x > 0 and D > 0
        assert U > 0 and V > 0 and Q > 0 and Q * Q > t * P * P
        assert my > 0 and A > 0 and M < 1 and M + r > 1
        assert xi > 0 and t * (1 - t * (xi / 2).tanh() ** 2) > r * (t - 1)
        return xi, A, U, V
    return [
        V * P - k / (t - 1),
        2 * B - r * A,
        A * (M + r) - (t - 1) * my,
        A * (t - 1) * (1 + r) * S / 2 - 1,
    ]


def system(z, r, small):
    table = scalar_integrals(z[0], z[2], z[3], small)
    F = arb_mat([[s] for s in residual(z, r, table)])
    cols = []
    for j in range(4):
        jets = [arb_series([v, int(i == j)]) for i, v in enumerate(z)]
        cols.append([derivative(v) for v in residual(jets, r, table)])
    return F, arb_mat(cols).transpose(), table


def certify(r, seed):
    z = parse(seed)
    for _ in range(2):
        f, J, _ = system(z, r, True)
        w = J.solve(f)
        z = [(x - w[j, 0]).mid() for j, x in enumerate(z)]
    radii = [arb("1e-22") * a for a in (1, 80, 50, 50)]
    box = [arb(x, s) for x, s in zip(z, radii)]
    f = system(z, r, True)[0]
    _, J, table = system(box, r, False)
    Y = arb_mat([[J[i, j].mid() for j in range(4)] for i in range(4)]).inv()
    E = arb_mat([[int(i == j) for j in range(4)] for i in range(4)]) - Y * J
    delta = Y * f
    q = max(
        (
            (abs(delta[i, 0]) + sum(radii[j] * abs(E[i, j]) for j in range(4)))
            / radii[i]
        ).upper()
        for i in range(4)
    )
    assert q < arb(1) / 4
    # Evaluate the scalar length with a tighter quadrature at the center
    # and the enclosed derivative over the box.
    xi, A, U, V = residual(box, r, table, True)
    l0 = scalar_integrals(z[0], z[2], z[3], True)
    center = residual(z, r, l0, True)[0]
    errors = arb(0)
    for j in range(4):
        v = [arb_series([x, int(i == j)]) for i, x in enumerate(box)]
        t, M, h, x = v
        _, _, _, d, c, *_ = fields(t, M, h, x)
        L = integrate_jet(x, t, h, table)[0]
        errors += abs(derivative(L + 2 * (d + c).log())) * radii[j]
    xi = center + arb(0, errors.upper())
    print("rho", r.str(4), "contraction", q.str(4), "xi", xi.str(23))
    return box, xi, A, U, V


def terms(r, seed, I):
    (t, M, h, x), a, A, U, V = certify(r, seed)
    D = 1 - (t - 1) * x * x
    beta = (1 + M) / 2
    c = 2 * a * A * (t * V * V - U * U)

    def integrand(s, analytic):
        v = x * s
        d = 1 - (t - 1) * v * v
        Q = (d * (d + h) * (1 + v * v)).sqrt(analytic=analytic)
        return x * h * (a * h / (2 * A * d * d)).log(analytic=analytic) / (A * d * Q)

    tol = arb("1e-15")
    value = acb.integral(integrand, 0, 1, abs_tol=tol, rel_tol=tol)
    assert value.real.is_finite() and value.imag.contains(0)
    S = value.real + (c / beta).log() - 2 - (1 + r) * (1 + r).log()
    S0 = (4 * a / a.tanh()).log() - 2
    J = 1 + (1 + h) / t
    d = J / (2 * A * (M + r)) - 1 / a.tanh()
    K = beta / (M + r)
    assert d > 0 and 0 < K < 1
    B = h / (A * D * D) * (beta * D / (2 * h)).sqrt()
    vals = [a, (K - 1) / d, (K * (1 + S) - 1 - S0) / d, -2 * K * I * B / (3 * d)]
    for w in vals:
        print(w.str(22))
    return vals


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    ctx.prec = 220
    ctx.cap = 2
    assert (-arb(1)).exp() - arb(2) / factorial(27) > arb(1) / 3
    assert arb(6) / factorial(27) + 65 * (-arb(64)).exp() < arb("2e-26")
    I = integral() + arb(0, "2e-26")
    bracket(I, "1.162956367782940783")
    bounds = [
        ("2.504920989415963514", "-4.1951382620", "-5.6782353953", "-3.2737568547"),
        ("3.459339069888275150", "-7.5542314219", "-15.8146961954", "-8.9548969410"),
        ("5.276367054828419342", "-34.6835698479", "-133.9370185556", "-86.6725144677"),
    ]
    for (r, x), estimated in zip(SEEDS, bounds, strict=True):
        values = terms(arb(r), x, I)
        for i, (y, lo) in enumerate(zip(values, estimated, strict=True)):
            bracket(y, lo, 10 if i else 18)
