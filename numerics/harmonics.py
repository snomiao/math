"""Exact checks of the fourth-order comparison at a periodic crossing.

The energies use units 4 pi^2. In the symbolic case q denotes an
arbitrary even index at least 6. The three convolution tests with
frequencies 1 and q-1 have just one additional resonance at q=4.
"""

from itertools import product

import sympy as sp

p, t, ratio, q = sp.symbols("p t ratio q")


def critical(n):
    return (n - 1) / ((n + 1) * (2 * n - 1))


def coefficients(n, x, y):
    """Compute the fourth coefficient for amplitudes x and y, divided by D.

    Set t=z/L. Substitute c*z**2/L**2=E before eliminating t.
    Divide all the homogeneous energy terms by L**2. The reduced
    curvature M in this function is D/L**2.
    """
    E = critical(n)
    L = n**2 / (4 * (1 - t))
    M = sp.factor(E + 1 / (n**2 - 1))
    unit = sp.Integer(1)
    modes = {unit: x, -unit: x, n - 1: y, 1 - n: y}

    def d(i, h):
        return 0 if i == 0 or i == -h else 1 / (i * (i + h))

    def curvature(j):
        return sp.factor(E / j**2 - (d(j, n) + d(-j, n)) / 2)

    def Q(h, b):
        return sp.factor(sum(modes[i] * modes[-i] * d(i, h) ** b for i in modes) / 2)

    def fourth(h, r):
        squares = Q(h, 1)
        turns = (
            sum(value * d(i, h) * d(i + j, h) * d(i + j + k, h) for i, j, k, value in walks) / 4
        )
        return 2 * L * r * squares**2 + (L * r) ** 2 * (squares * Q(h, 2) - sp.factor(turns))

    # The common factor 1/sqrt(2) of the four coefficients
    # contributes a factor 1/4 to walks with four steps.
    walks = [
        (i, j, k, modes[i] * modes[j] * modes[k] * modes[-i - j - k])
        for i, j, k in product(modes, repeat=3)
        if -i - j - k in modes
    ]
    W4 = sum(value for i, j, k, value in walks) / 4
    value = (
        fourth(n, 1)
        - E * fourth(0, t)
        + ratio * L * t * Q(0, 1) * M * (x * x + y * y)
        - M * (p - 2) * (p - 3) / 12 * W4
    )
    # The positive two-step sums are 2, n-2, n and 2(n-1).
    for freq in dict.fromkeys([sp.Integer(2), n - 2, n, 2 * (n - 1)]):

        def variation(h, frequency=freq):
            return sp.factor(
                sum(
                    modes[i]
                    * modes.get(frequency - i, 0)
                    * (
                        d(i, h) * d(frequency, h)
                        + d(i, h) * d(i - frequency, h)
                        + d(-frequency, h) * d(i - frequency, h)
                    )
                    for i in modes
                )
                / 2
            )

        prod = sum(modes[i] * modes.get(freq - i, 0) for i in modes) / 2
        grad = sp.factor(L * (-variation(n) + E * t * variation(0)) - M * (p - 2) * prod)
        if freq == n:
            # Both higher eigenvalues must coincide.
            v = -L * sum(modes[i] * modes.get(-i - n, 0) * d(i, n) for i in modes) / 2
            value += 2 * (curvature(n) - M) * v**2 + 2 * grad * v
        else:
            value += grad**2 / (2 * sp.factor(M - curvature(freq)))
    return sp.factor(value / M)


def expand(n):
    a = coefficients(n, sp.Integer(1), sp.Integer(0))
    b = coefficients(n, sp.Integer(0), sp.Integer(1))
    c = sp.factor(coefficients(n, sp.Integer(1), sp.Integer(1)) - a - b)
    if n == q:
        # k=n-1 > 3 prevents any quartic phase term.
        return a, b, c, sp.Integer(0)
    other = sp.factor(coefficients(n, sp.Integer(1), sp.Integer(-1)) - a - b)
    return a, b, sp.factor((c + other) / 2), sp.factor((c - other) / 2)


def mixed(n):
    return ((4 * n**2 - 14 * n + 14) * (p**2 - p) + 4 * n**2 - 17 * n + 17) / (
        4 * (n - 3) * (2 * n - 3)
    ) + ratio * (n**2 - 2 * n + 2) / (8 * (n - 1))


def check_positive(a, b, c):
    J = (q - 3) * (q - 1) ** 2 * (2 * q - 3)
    E = critical(q)
    for j, r, f, count, constant, smallest in [
        (a, 1, 192 * J * (q + 1), 21, 39540, 6),
        (b, 1, 192 * J * (2 * q - 1), 20, 49452, 48),
        (a, 0, 48 * J * (q + 1) ** 2 * (1 - t) ** 2, 73, 24045, sp.Rational(27, 50)),
        (b, 0, 48 * J * (q - 1) ** 2 * (2 * q - 1) ** 2 * (1 - t) ** 2, 87, 319869, 24),
    ]:
        expr = sp.cancel(f * (c - 2 * j).subs(ratio, r))
        if r:
            expr = sp.cancel(expr.subs(t, E))
        else:
            expr = sp.cancel(expr.subs(t, 3 * t / (10 * (1 + t))) * (1 + t) ** 2)
        poly = sp.Poly(expr.subs({q: q + 4, p: p + 1}), q, p, t, domain=sp.QQ)
        assert len(poly.terms()) == count
        assert poly.coeff_monomial(1) == constant and constant > 0
        assert min(poly.coeffs()) == smallest and smallest > 0
        print(
            "ratio" if r else "gap",
            "first" if j == a else "last",
            count,
            "terms, constant",
            constant,
            "minimum",
            smallest,
        )


def main():
    a, b, c, _ = expand(q)
    # The mixed expression simplifies with t free in the gap case.
    E = critical(q)
    assert sp.cancel((c - mixed(q)).subs(ratio, 0)) == 0
    assert sp.cancel((c - mixed(q)).subs({ratio: 1, t: E})) == 0
    check_positive(a, b, c)
    n = sp.Integer(4)
    A, B, C, H = expand(n)
    for before, after in [(a, A), (b, B), (c, C)]:
        assert sp.cancel(before.subs(q, n) - after) == 0
    threshold = (58 + 5 * sp.sqrt(105)) / 86
    ratio_poly = (2 * p - 1) * (43 * p - 29) / 60
    gap_poly = sp.Rational(43, 60) * (2 * p - 1) * (p - threshold)
    assert sp.simplify(H.subs({ratio: 1, t: critical(n)}) - ratio_poly) == 0
    assert sp.simplify(H.subs({ratio: 0, t: sp.sqrt(critical(n))}) - gap_poly) == 0
    print("Fourth harmonic, exceptional gap exponent", threshold)


if __name__ == "__main__":
    main()
