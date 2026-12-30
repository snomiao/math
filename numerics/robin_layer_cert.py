"""Ball enclosures for the first correction to a signed Robin gap.

All masses refer to the normalization P = 1. The validated crossing
box is recomputed from the two stationary values.
"""

from flint import acb, arb, ctx
from robin_corner import bracket, crossing, fields


def coeff(z, g, r):
    a = arb(1) / 2
    t, M, h, x, y = z[:5]
    beta = (1 + M) / 2
    A = g / (t - 1)
    kappa = g / (M + r)
    tol = arb("1e-14")

    def integrand(s, analytic):
        v = (x + y) * s - x
        D = 1 - (t - 1) * v * v
        n = a * a * h / (A * D * D)
        L = D / (a * (D * (D + h) * (1 + v * v)).sqrt(analytic=analytic))
        return (x + y) * n * n.log(analytic=analytic) * L

    out = acb.integral(integrand, 0, 1, rel_tol=tol, abs_tol=tol)
    assert out.imag.contains(0) and out.real.is_finite()
    S = out.real - (1 + r) * (1 + r).log()
    masses = []
    for i, (v, b) in enumerate(((x, 0), (y, 25))):
        _, _, k, _, _, U, V, _, _ = fields(t, M, h, v)
        mass = a * k / ((t - 1) * U * V * A)
        H = t * V * V - U * U
        assert H > 0 and mass > 0
        masses.append(mass)
        d = A * H
        L = d * mass - 2 * b * M
        if i == 1 and len(z) == 6:
            L = arb(0)
            val = mass * ((d * mass * mass / beta).log() - 1)
        else:
            assert L > 0

            def f(x):
                return x * (x.log() - 1)

            val = mass * (mass / beta).log() + (f(L + mass * d) - f(L)) / d
        print("layer mass,d,L,term", *[v.str(12) for v in [mass, d, L, val]])
        S += val
    assert (sum(masses) - 1).contains(0)
    return kappa, kappa * beta, kappa * beta * S


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    ctx.prec = 220
    ctx.cap = 2
    box, g = crossing()
    rho = box[0]
    (l, b, c), (h, e, f) = [coeff(z, g, rho) for z in (box[1:6], box[6:])]
    assert l > h > 0
    for value, lower in [
        (c, "19.02438338"),
        (f, "5.26947978"),
        ((c - f) / (l - h), "0.61665314"),
        ((l * f - h * c) / (l - h), "0.81646127"),
    ]:
        bracket(value, lower, 8)
    print("leading and next values", *[x.str(16) for x in [b, c, e, f]])
    print(
        "mass",
        ((1 - rho) / 2).str(14),
        ((c - f) / (l - h)).str(14),
        "gap",
        (g / 2).str(14),
        ((l * f - h * c) / (l - h)).str(14),
    )


if __name__ == "__main__":
    main()
