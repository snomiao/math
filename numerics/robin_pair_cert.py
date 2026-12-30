"""Four-dimensional interval certificates for unequal Robin ends.

Coordinates are T, eta and the two signed hyperbolic sines of the
outward angles. A shared interval contraction verifies existence.
Global minimality comes from the trial inequality in the paper.
"""

from flint import acb, arb, arb_mat, arb_series, ctx

DATA = [
    (
        "0.6",
        "0.8",
        "0.75",
        "1.74374289019550042150528588238450078946531324",
        "14.7982345989187133659691874125601879028825538",
        "0.648169736120262504042075926994685713481467912",
        "0.587900055789162747516633681122963696805217233",
    ),
    (
        "0.6",
        "0.8",
        "1.0",
        "1.45842101429930350484024145587589095805085012",
        "13.7276581873280547013493845144376379491385322",
        "1.38393253576263983021842717052137977541409007",
        "1.3298587037290968583862648050738266085193278",
    ),
    (
        "0.0",
        "25.0",
        "0.1",
        "1.21463182560611734289036688969933739969534309",
        "21.8153677347512962849140677079272584695988244",
        "1.43186476408166539839632124854029361593772291",
        "-0.375767198891466267173262391387627662508364834",
    ),
    (
        "0.0",
        "25.0",
        "0.11",
        "1.20143840047093145909776257001878786181532906",
        "22.984955130865764502205699694393213526530461",
        "1.48784889693210281152463108024508658413128498",
        "-0.3306843192739934256533754933142706205965254",
    ),
]


def system(params, vec, panels=None):
    b0, b1, rho = params
    t, eta, x, y = vec
    a, s = arb(1) / 2, (1 - rho).sqrt()
    residual = []
    length, mass = -1, 0
    for v, e in ((x, b0), (y, b1)):
        u = (1 + v * v).sqrt()
        D = 1 - (t - 1) * v * v
        k = (1 + eta / D).sqrt()
        h = (D / eta).sqrt() * s
        c = (1 + h * h).sqrt()
        U, V, P = c * u + h * k * v, c * v + h * k * u, h * u + c * k * v
        residual.append(V * (P + e * U / a) - k / (t - 1))
        length += (c + h).log() / a
        mass -= rho * a * k / ((t - 1) * U * V)

    def pair(z, analytic=False):
        v = z * (x + y) - x
        D = 1 - (t - 1) * v * v
        L = D * (D + eta) * (1 + v * v)
        den = L.sqrt(analytic=analytic) if isinstance(L, acb) else L.sqrt()
        factor = (x + y) / (a * den)
        return D * factor, a * a * eta * factor / D

    if panels is None:

        def integrate(index):
            def fn(z, analytic):
                return pair(z, analytic)[index]

            value = acb.integral(fn, 0, 1, abs_tol=arb("1e-42"), rel_tol=arb("1e-42"))
            assert value.imag.contains(0) and value.real.is_finite()
            assert value.real.rad() < arb("1e-36")
            return value.real

        length += integrate(0)
        mass += integrate(1)
    else:
        for i in range(panels):
            z = (arb(i, arb(1) / 2) + arb(1) / 2) / panels
            l, m = pair(z)
            length += l / panels
            mass += m / panels
    return residual + [length, mass]


def certify(row, panels):
    params = [arb(t) for t in row[:3]]
    center = [arb(x).mid() for x in row[3:]]
    radius = arb("1e-26")
    width = [radius * h for h in (1, 32, 2, 2)]
    box = [arb(x, r) for x, r in zip(center, width)]
    b0, b1, rho = params
    T, eta, x, y = box
    assert T > 1 and eta > 0 and x + y > 0
    if b1 > 1:
        assert y < 0
    for v in (x, y):
        D = 1 - (T - 1) * v * v
        assert D > 0
        h = ((1 - rho) * D / eta).sqrt()
        c = (1 + h * h).sqrt()
        u, k = (1 + v * v).sqrt(), (1 + eta / D).sqrt()
        assert c * u + h * k * v > 0 and c * v + h * k * u > 0
    a = arb(1) / 2
    delta = a / ((a * a.cosh() + b0 * a.sinh()) * (a * a.cosh() + b1 * a.sinh())).sqrt()
    assert T < (1 + delta) / (1 - delta)
    F = arb_mat([[y] for y in system(params, center)])
    D = arb_mat(4, 4)
    for i in range(4):
        jet = [arb_series([z, int(i == k)]) for k, z in enumerate(box)]
        for j, val in enumerate(system(params, jet, panels)):
            D[j, i] = val[1]
    inverse = arb_mat([[D[i, j].mid() for j in range(4)] for i in range(4)]).inv()
    correction = inverse * F
    error = arb_mat([[int(i == j) for j in range(4)] for i in range(4)]) - inverse * D
    bound = max(
        (
            (abs(correction[i, 0]) + sum(abs(error[i, j]) * width[j] for j in range(4)))
            / width[i]
        ).upper()
        for i in range(4)
    )
    lo = row[3][:22]
    assert arb(lo) < T < arb(lo) + arb("1e-20")
    print(
        f"b={row[:2]} rho={row[2]} ratio in {lo}+(0,1e-20), bound {bound.str(5)}",
        flush=True,
    )
    assert bound < arb(1) / 4


if __name__ == "__main__":
    ctx.prec = 220
    ctx.cap = 2
    for row in DATA:
        certify(row, 4096)
