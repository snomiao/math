"""Interval proof for the two negative transitions at the Robin corner.

Use the same joint box as the measure proof. For the universal
integral the power series only replaces the quotient on [0,1].
"""

from math import factorial

from flint import acb, arb, ctx
from robin_corner import bracket, crossing


def integral():
    coef = [arb(2 * (-1) ** i) / factorial(i + 2) for i in range(25)]

    def near(x, analytic):
        q = coef[-1]
        for c in reversed(coef[:-1]):
            q = q * x + c
        return (-x).exp() / q.sqrt(analytic=analytic)

    def integrand(x, analytic):
        e = (-x).exp()
        return x * e / (2 * (x + e - 1)).sqrt(analytic=analytic)

    tol = arb("1e-24")
    out = acb.integral(near, 0, 1, rel_tol=tol, abs_tol=tol) + acb.integral(
        integrand, 1, 64, rel_tol=tol, abs_tol=tol
    )
    assert out.imag.contains(0) and out.real.is_finite()
    return out.real


def shape(z, g):
    t, M, h, x, y = z[:5]
    b = (1 + M) / 2
    A = g / (t - 1)
    a = arb(1) / 2
    ds = []
    for r in (x, y):
        D = 1 - (t - 1) * r * r
        f = a * a * h / (A * D * D)
        U = a * a * h / D
        d = (b / (2 * U)).sqrt()
        ds.append(f * d)
        print("f,d", f.str(12), d.str(12))
    return sum(ds)


def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    ctx.prec = 220
    ctx.cap = 2
    # Inverse square root is 3-Lipschitz on [1/3, infinity).
    assert (-arb(1)).exp() - arb(2) / factorial(27) > arb(1) / 3
    assert arb(6) / factorial(27) + 65 * (-arb(64)).exp() < arb("2e-26")
    I = integral() + arb(0, "2e-26")
    bracket(I, "1.162956367782940783")
    box, g = crossing()
    rho = box[0]
    z = box[1:6]
    z2 = box[6:]
    l, h = [g / (w[1] + rho) for w in (z, z2)]
    D = -l * (1 + z[1]) * I * shape(z, g) / 3
    F = -h * (1 + z2[1]) * I * shape(z2, g) / 3
    assert l > h > 0
    print("Integral", I)
    for value, low in [
        (D, "-2.08774065954791"),
        (F, "-3.91373594000379"),
        ((D - F) / (l - h), "0.08186213117908"),
        ((l * F - h * D) / (l - h), "-4.50488445036455"),
    ]:
        bracket(value, low, 14)
        print("Order 3/2", value)


if __name__ == "__main__":
    main()
