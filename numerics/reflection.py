"""Eighth-order phase test at the fourth periodic index.

The degree-eight computation uses independent signed Fourier variables.
The only surviving scalar monomial at that degree for U[1]=U[-3]=1
is U[1]**6 * U[-3]**2. Arithmetic is exact until the printed decimals.
"""

from collections import defaultdict
from fractions import Fraction as F
from math import sqrt

from sixth import B, M, Q, add, coefficients, cost, multiply, p, schur, z


def schur_complex(v, n):
    # Simultaneously impose both off-diagonal equations.
    energies = [B]
    waves = {l: [{0: Q(1)}] for l in (4, -4)}
    prods = {l: [{}] for l in (4, -4)}
    for i in range(1, n + 1):
        for l in (4, -4):
            d = defaultdict(Q)
            for j in range(1, i):
                add(d, multiply(v[j], waves[l][i - j]), 1)
            v[i][-l] = -d[-l]
            prods[l].append(d)
        coeff = []
        for l in (4, -4):
            prod, wave = prods[l], waves[l]
            add(prod[i], v[i], 1)
            assert not prod[i][-l]
            f = defaultdict(Q)
            for j in range(i):
                add(f, prod[i - j], energies[j])
                if j:
                    add(f, wave[i - j], energies[j])
            coeff.append(-f[0])
            wave.append({j: h / (j * (j + l)) for j, h in f.items() if h and j * (j + l)})
        assert coeff[0] == coeff[1]
        energies.append(coeff[0])
    return energies


def higher_value(variables, n):
    v = [{} for _ in range(n + 1)]
    for (order, freq), h in variables.items():
        v[order][freq] = Q(h)
    high = schur_complex(v, n)
    low = schur(v, 0, n)
    P = cost(v, n)
    return [(h - l) / M - r for h, l, r in zip(high, low, P, strict=True)], P


def eighth():
    # Terms of order five and above first affect the stationary value at order ten.
    var = {(1, 1): 1, (1, -3): 1}
    for order in (2, 3, 4):
        changes = {}
        old = higher_value(var, 2 * order)[0][-1]
        for j in range(order, -3 * order - 1, -4):
            if abs(j) in (0, 1, 3, 4):
                continue
            # With the remaining 8-order inputs, only positive frequencies
            # up to 8-order can balance a negative frequency.
            if j < 0 and -j > 8 - order:
                continue
            f = higher_value(var | {(order, -j): 1}, 2 * order)[0][-1] - old
            D = z * z / (j * j) + B * B / (16 - j * j)
            changes[order, j] = f / (2 * (1 - D / M))
        var.update(changes)
        for (m, j) in changes:
            value = higher_value(var, 2 * m)[0][-1]
            assert higher_value(var | {(m, -j): var.get((m, -j), 0) + 1}, 2 * m)[0][-1] == value
    G, P = higher_value(var, 8)
    assert G[4] == 0 and G[6] == 0
    assert P[4] * 2 == Q(F(-270701, 22188), F(-6531, 7396))
    return G[8]


def drift():
    """Vary z at fixed p with the multiplier equal to D_3."""

    def delta(x):
        return (x + 4) ** 2 * F(5, 84) - x * x * F(5, 36)

    def cleared(x):
        L = x + 4
        m = x * x / 9 + L**2 / 7
        a = 3 * x * x / 2
        b = L * L / 30
        w = p / 2 - 1
        u = ((x * a - L * b) / 2 - m * w) / delta(x)
        X = a + x * u / 2
        Y = b - L * u / 6
        W = w + u
        A = 2 * x / 27 * (5 * X + 8 * u * x)
        B = -2 * L / 21 * (5 * Y - 8 * u * L / 15)
        C = (p / 3 - 1) * W + (2 * p / 3 - 1) * u
        return delta(x) * ((x * A - L * B) / 2 - m * C)

    # After multiplication by D_3-D_2 the polynomial has degree at most six.
    assert cleared(z) == 0
    d = (
        sum(
            weight * (cleared(z + i) - cleared(z - i))
            for i, weight in enumerate([45, -9, 1], start=1)
        )
        / 60
    )
    value = d / delta(z) / (16 * (z / 9 - (z + 4) / 105))
    assert value == Q(F(-2525485, 710016), F(-62495, 236672))
    return value


def certificate():
    rows, _, _ = coefficients()
    a, c, b, d1, d3, e = rows
    A = c - 2 * a
    B = c - 2 * b
    K = A + B
    assert A > 0 and B > 0
    alpha = -e / 4
    D = drift()
    C = eighth()
    assert C == Q(
        F(-4652003732818474321, 29361871657230336), F(-65164802576559523, 4194553093890048)
    )
    l0 = d3 / 8 + alpha * 2 * b - D * B
    l1 = d1 / 8 + alpha * c + D * A
    assert l0 == Q(111425910901, 10474704439) / 41353816896
    assert l1 == Q(-9899905345, -917604571) / 3938458752
    T = l0 / (l0 - l1)
    tau = K * T - B
    kappa = C / 4 + alpha * d3 / 8 + alpha**2 * b + ((d1 - d3) / 8 + alpha * B) ** 2 / (2 * K)
    assert (
        kappa
        == Q(-937808005204222138997429749, -94051950847706191578036311)
        / 474896543361761147732410368
    )
    assert kappa > F(-4005, 1000) and Q(-4004) / 1000 > kappa
    assert T > F(51908, 100000) and Q(51909) / 100000 > T
    assert tau > F(23102, 10000) and Q(23103) / 10000 > tau

    def width(t, slope):
        # Squared coefficient in the expansion of the width.
        return 16 * kappa**2 * t**3 * (1 - t) / slope**2

    wt = width(T, (l1 - l0) / K)
    assert wt > F(31473, 10000) ** 2 and Q(F(31474, 10000) ** 2) > wt
    dp = (2 * p - 1) * F(43, 60)
    wp = width(B / K, dp)
    shift = -(l0 + (l1 - l0) * B / K) / dp
    assert wp > F(13213, 10000) ** 2 and Q(F(13214, 10000) ** 2) > wp
    assert shift > F(-27621, 10000) and Q(F(-27620, 10000)) > shift
    return kappa, T, tau, wt, shift, wp


def main():
    kappa, T, tau, wt, shift, wp = certificate()
    print(f"Phase curvature coefficient {float(kappa):.10f}, first share {float(T):.10f}")
    print(f"Background center {float(tau):.10f}, width {sqrt(float(wt)):.10f}")
    print(f"Exponent shift {float(shift):.10f}, width {sqrt(float(wp)):.10f}")


if __name__ == "__main__":
    main()
