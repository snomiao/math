"""Harmonic resonances at the lower periodic member.

Compute the stationary Fourier gradient by coefficient extraction in
two formal variables. The first mode is positive and the second negative.
Residues supply a squarefreeness and common-factor certificate. Real balls
isolate every admissible root in the indicated range of indices and
verify the two signs there. The two tests share the same recurrence.
"""

import itertools
from functools import cache
from math import isqrt

from flint import arb, arb_poly, ctx, nmod, nmod_poly


def gradient(q, t, p, ratio, inv, r, imax, jmax, base=1):
    """The monomial x^i y^j has frequency base*i-r*j and degree i+j.

    inv operates on scalars. Every division is independent of p. In
    the modular test p is an indeterminate. In the sign test p is
    an interval containing one root.
    """
    k = q - 1
    L = q * q * inv(4 * (1 - t))
    z = t * L
    cz = L if ratio else z
    D = cz * z + L**2 * inv(q * q - 1)
    m = imax + 1
    count = m * (jmax + 1)

    def array(initial=0):
        return [initial] + [0] * (count - 1)

    h, W, cost, G = array(), array(), array(), array()
    X, Y = array(1), array(1)
    U, V = array(), array()
    A, B = array(z), array(L)
    C0, C1 = array(cz), array(L)
    freq = [base * i - r * j for j in range(jmax + 1) for i in range(imax + 1)]
    degree = [i + j for j in range(jmax + 1) for i in range(imax + 1)]
    for j in range(jmax + 1):
        for i in range(imax + 1):
            a = i + m * j
            # At second degree in y only the term with i=k is needed.
            if not a or (j == 2 and i > k):
                continue
            n = freq[a]
            d = degree[a]
            h[a] = int(d == 1)
            # Proper ordered splittings a=b+(a-b). No carries occur.
            pairs = [u + m * v for v in range(j + 1) for u in range(i + 1)][1:-1]
            const = [b for b in pairs if not freq[b]]
            W[a] = h[a] + inv(d) * sum((p * degree[b] - d) * h[b] * W[a - b] for b in pairs)
            if not n:
                # The eigenvalue derivative is minus the level times
                # the pairing with the normalized square. Apply the
                # Euler derivative in both variables, including for
                # the norm functional.
                for energy, F in [(A, X), (B, Y)]:
                    F[a] = -sum(h[b] * F[a - b] for b in pairs)
                    total = 0
                    for b in [0, *const]:
                        c = a - b
                        idx = (u + m * v for v in range(c // m + 1) for u in range(c % m + 1))
                        total += energy[b] * sum(degree[s] * h[s] * F[c - s] for s in idx)
                    energy[a] = -total * inv(d)
                if ratio:
                    C0[a] = C1[a] = (
                        z * B[a] - L * A[a] - sum(C0[b] * A[a - b] for b in const)
                    ) * inv(z)
                else:
                    C0[a], C1[a] = A[a], B[a]
                cost[a] = 2 * inv(d) * sum(degree[b] * h[b] * W[a - b] for b in pairs)
                continue

            # Product equations before the new h coefficient is chosen.
            source = []
            for energy, F, J in [(A, X, U), (B, Y, V)]:
                J[a] = n * h[a] + sum((2 * n - freq[b]) * h[b] * F[a - b] for b in pairs)
                source.append(energy[0] * J[a] + sum(energy[b] * J[a - b] for b in const))
            if abs(n) == q:
                # The resonant higher equation fixes h. The free
                # component of Y is then fixed by the gradient.
                h[a] = -source[1] * inv(L * n)
                U[a] += n * h[a]
                V[a] += n * h[a]
                W[a] += h[a]
                source[0] += z * n * h[a]
            X[a] = 2 * source[0] * inv(n**3)
            if abs(n) != q:
                Y[a] = 2 * source[1] * inv(n * (n * n - q * q))
            g = (
                cz * X[a]
                - L * Y[a]
                - 2 * D * W[a]
                + sum(C0[b] * X[a - b] - C1[b] * Y[a - b] for b in const)
            )
            if abs(n) == q:
                Y[a] = g * inv(L)
            elif abs(n) in (1, k):
                G[a] = g * inv(2 * D)
            else:
                # Enforce stationarity on the eliminated complement.
                gap = (n * n - 1) * (k * k - n * n) * inv(n * n * (q * q - n * n))
                h[a] = g * inv(2 * D * gap)
                X[a] += 2 * z * h[a] * inv(n * n)
                Y[a] += 2 * L * h[a] * inv(n * n - q * q)
                W[a] += h[a]
                U[a] += n * h[a]
                V[a] += n * h[a]
            U[a] += 2 * n * X[a]
            V[a] += 2 * n * Y[a]
    return G, cost


def coefficients(q, t, p, ratio, inv, curvature):
    """S=2K times the next phase slope. H=8K times the phase curvature coefficient."""
    k = q - 1
    high = 2 * k if curvature else k
    X, _ = gradient(q, t, p, ratio, inv, 1, k + 1, 1)
    Y, cost = gradient(q, t, p, ratio, inv, k, high, 2)
    Z, _ = gradient(q, t, p, ratio, inv, k, 2, 1, base=k)
    m = high + 1
    f, u, v = Y[k], X[-1], Y[k + 2 * m]
    alpha = -cost[k + m] * inv(2)
    a = X[k + 2 + 2] * inv(4)
    b = Z[-1] * inv(4)
    c = ((4 * q * q - 14 * q + 14) * (p * p - p) + 4 * q * q - 17 * q + 17) * inv(
        4 * (q - 3) * (2 * q - 3)
    )
    if ratio:
        c += (q * q - 2 * q + 2) * inv(8 * (q - 1))
    P = c - 2 * a
    Q = c - 2 * b
    K = P + Q
    S = P * v + Q * u + 2 * alpha * (2 * K * b + Q * Q)
    H = None
    if curvature:
        C = Y[2 * k + m]
        H = 2 * K * (C + 2 * alpha * v + 4 * alpha**2 * b) + (u - v + 2 * alpha * Q) ** 2
    return f, S, H, K


@cache
def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def reduction(q, ratio):
    # For rational t use its actual residue. For a quadratic extension
    # either square root gives a homomorphism on our coefficient ring.
    n = (q - 1) * (q + 1) * (2 * q - 1)
    for modulus in range(100003, 105000, 4):
        if not prime(modulus) or modulus <= 4 * q:
            continue
        one = nmod(1, modulus)
        E = (q - 1) * one / ((q + 1) * (2 * q - 1))
        if ratio:
            t = E
        elif isqrt(n) ** 2 == n:
            t = (q - 1) * one / isqrt(n)
        else:
            t = E ** ((modulus + 1) // 4)
            if t * t != E:
                continue
        p = nmod_poly([0, 1], modulus)

        def invert(x, unit=one):
            return unit / x

        f, S, _, _ = coefficients(q, t, p, ratio, invert, False)
        if f.degree() != q - 2 or f.gcd(f.derivative()).degree():
            continue
        assert S.degree() <= q + 2 and f(one / 2) == 0
        quotient = f // (p - one / 2)
        if quotient.gcd(S).degree() == 0:
            return modulus
    raise AssertionError((q, ratio, "No good prime"))


def inverse(x):
    return 1 / arb(x)


def leading(q, t, ratio):
    """One-sided phase recurrence, independently of the two-variable code."""
    p = arb_poly([0, 1])
    z = q * q * t / (4 * (1 - t))
    L = z + arb(q * q) / 4
    cz = L if ratio else z
    D = cz * z + L * L / (q * q - 1)
    u = [0, 1]
    X = [1, 2 * z]
    Y = [1, 2 * L / (1 - q * q)]
    W = [0, 1]
    for j in range(2, q):
        x = 2 * z / j**3 * sum((2 * j - i) * u[i] * X[j - i] for i in range(1, j))
        y = (
            2
            * L
            / (j * (j * j - q * q))
            * sum((2 * j - i) * u[i] * Y[j - i] for i in range(1, j))
        )
        w = sum((p * i * inverse(j) - 1) * u[i] * W[j - i] for i in range(1, j))
        f = (cz * x - L * y) * inverse(2 * D) - w
        if j == q - 1:
            return f
        u.append(f * j**2 * (q * q - j * j) * inverse((j * j - 1) * ((q - 1) ** 2 - j * j)))
        X.append(x + 2 * z / j**2 * u[j])
        Y.append(y + 2 * L / (j * j - q * q) * u[j])
        W.append(w + u[j])
    raise ValueError("The phase requires q >= 4")


def sign(x):
    if x > 0:
        return 1
    if x < 0:
        return -1
    if x == 0:
        return 0
    raise ArithmeticError("Indeterminate coefficient sign")


def isolate(F):
    """Isolate every real root above 1 with Descartes' rule.

    Each node uses the change of variable p=(a+c*x)/(b+d*x), x>0.
    Its children split at x=1. Test the shared endpoint explicitly.
    """
    translate = arb_poly([1, 1])

    def node(coeff, a, b, c, d):
        signs = [v for v in map(sign, coeff) if v]
        changes = sum(x != y for x, y in itertools.pairwise(signs))
        if changes == 0:
            return
        if changes == 1 and d:
            yield arb(a) / b, arb(c) / d
            return
        left = arb_poly(coeff[::-1])(translate).coeffs()[::-1]
        right = arb_poly(coeff)(translate).coeffs()
        assert len(left) == len(right) == len(coeff)
        assert sign(left[-1]) == sign(right[0]) != 0
        yield from node(left, a, b, a + c, b + d)
        yield from node(right, a + c, b + d, c, d)

    initial = F(translate).coeffs()
    assert sign(initial[0]) and sign(initial[-1])
    yield from node(initial, 1, 1, 1, 0)


def refine(f, a, b, steps):
    left = sign(f(a))
    assert left * sign(f(b)) < 0
    for _ in range(steps):
        c = (a + b) / 2
        test = sign(f(c))
        assert test
        if test == left:
            a = c
        else:
            b = c
    return a.union(b)


def classify(q, ratio):
    ctx.prec = 260 + q * 12
    E = arb(q - 1) / ((q + 1) * (2 * q - 1))
    t = E if ratio else E.sqrt()
    f = leading(q, t, ratio)
    assert f.degree() == q - 2 and f[q - 2] > 0 and f(arb(1) / 2).contains(0)
    roots = []
    for a, b in isolate(f):
        root = refine(f, a, b, 110 + q * 6)
        phase, S, H, K = coefficients(q, t, root, ratio, inverse, True)
        assert root > 1 and K > 0 and f(root).contains(0) and phase.contains(0)
        assert sign(S) == sign(f.derivative()(root)) != 0
        assert sign(H)
        roots.append((root, sign(H)))
    assert all(x[0] < y[0] for x, y in itertools.pairwise(roots))
    n = sum(s < 0 for _, s in roots)
    assert [s for _, s in roots] == [-1] * n + [1] * (len(roots) - n)
    return len(roots), n


GAP = (
    (1, 1),
    (3, 3),
    (5, 5),
    (7, 6),
    (9, 8),
    (10, 8),
    (12, 9),
    (14, 10),
    (16, 11),
    (18, 12),
    (20, 12),
    (22, 13),
    (24, 14),
    (26, 14),
    (28, 15),
    (30, 16),
    (32, 16),
    (34, 17),
    (36, 18),
    (38, 18),
    (40, 19),
    (42, 19),
    (44, 20),
    (46, 20),
    (48, 21),
    (50, 21),
    (52, 22),
    (54, 23),
    (56, 23),
    (58, 24),
    (60, 24),
)
RATIO = (
    (0, 0),
    (1, 1),
    (3, 3),
    (4, 4),
    (6, 5),
    (8, 7),
    (9, 7),
    (11, 8),
    (13, 9),
    (14, 9),
    (16, 10),
    (18, 11),
    (20, 12),
    (21, 12),
    (23, 13),
    (25, 13),
    (27, 14),
    (28, 14),
    (30, 15),
    (32, 15),
    (34, 16),
    (36, 17),
    (37, 16),
    (39, 17),
    (41, 18),
    (43, 18),
    (45, 19),
    (47, 20),
    (48, 19),
    (50, 20),
    (52, 21),
)


def main():
    maximum = 0
    for q in range(4, 201, 2):
        for ratio in [False, True]:
            modulus = reduction(q, ratio)
            maximum = max(maximum, modulus)
    print("Both reductions through 200, largest prime", maximum, flush=True)
    for ratio, expected in [(False, GAP), (True, RATIO)]:
        result = []
        for q in range(4, 65, 2):
            counts = classify(q, ratio)
            assert counts == expected[q // 2 - 2]
            result.append(counts)
        print(
            "Ratio" if ratio else "Gap",
            "roots, negative curvature",
            sum(a for a, _ in result),
            sum(b for _, b in result),
            flush=True,
        )


if __name__ == "__main__":
    main()
