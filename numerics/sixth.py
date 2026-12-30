"""Exact expansion at the exceptional fourth periodic index.

The formal variable scales Fourier coefficients at 1 and 3 (both
signs are present). All operations use the field Q(sqrt(105)).
"""

from collections import defaultdict
from fractions import Fraction as F


class Q:
    """Arithmetic of a+b sqrt(105) with exact signs."""

    def __init__(self, a=0, b=0):
        if isinstance(a, Q):
            self.a, self.b = a.a, a.b
        else:
            self.a, self.b = F(a), F(b)

    def __add__(self, y):
        y = Q(y)
        return Q(self.a + y.a, self.b + y.b)

    __radd__ = __add__

    def __neg__(self):
        return Q(-self.a, -self.b)

    def __sub__(self, y):
        return self + (-Q(y))

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        y = Q(y)
        return Q(self.a * y.a + 105 * self.b * y.b, self.b * y.a + self.a * y.b)

    __rmul__ = __mul__

    def __truediv__(self, y):
        y = Q(y)
        d = y.a**2 - 105 * y.b**2
        a = self * Q(y.a, -y.b)
        return Q(a.a / d, a.b / d)

    def __rtruediv__(self, y):
        return Q(y) / self

    def __pow__(self, k):
        if k == 0:
            return Q(1)
        return self * self ** (k - 1)

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self, y):
        return not (self - y)

    def __gt__(self, y):
        s = self - y
        if s.a >= 0:
            return s.b > 0 or s.a * s.a > 105 * s.b * s.b
        return s.b > 0 and s.a * s.a < 105 * s.b * s.b

    def __float__(self):
        return float(self.a) + float(self.b) * 105**0.5


p = Q(58, 5) / 86
t = Q(0, 1) / 35
B = 4 / (1 - t)
z = t * B
M = B * B * F(16, 105)


def add(a, b, r):
    for j, y in b.items():
        if y:
            a[j] += r * y


def multiply(a, b):
    c = defaultdict(Q)
    for j, x in a.items():
        if x:
            for k, y in b.items():
                if y:
                    c[j + k] += x * y
    return c


def schur(v, q, n):
    """Eliminate the modes with nonzero divisor at base frequency q/2.
    For q=4 both diagonal entries agree and the off diagonal must
    vanish. A coefficient of the fourth harmonic enforces this.
    """
    energy = [z + F(q * q, 4)]
    wave = [{0: Q(1)}]
    prod = [{}]
    for i in range(1, n + 1):
        # Lower degree convolutions, excluding the new v[i].
        d = defaultdict(Q)
        for j in range(1, i):
            add(d, multiply(v[j], wave[i - j]), 1)
        if q:
            off = -d[-q]
            v[i][q] = v[i][-q] = off
        add(d, v[i], 1)
        assert not q or not d[-q]
        prod.append(d)
        f = defaultdict(Q)
        for j in range(i):
            add(f, prod[i - j], energy[j])
            if j:
                add(f, wave[i - j], energy[j])
        energy.append(-f[0])
        wave.append({j: h / (j * (j + q)) for j, h in f.items() if h and j * (j + q)})
    return energy


def cost(v, n):
    W = [{}]
    for i in range(1, n + 1):
        W.append(dict(v[i]))
    c = [Q(0) for _ in range(n + 1)]
    multiplier = Q(1)
    for m in range(2, n + 1):
        U = [defaultdict(Q) for _ in range(n + 1)]
        for i in range(m, n + 1):
            for j in range(1, i):
                add(U[i], multiply(W[i - j], v[j]), 1)
            c[i] += multiplier * U[i][0]
        multiplier *= (p - m) / (m + 1)
        W = U
    return c


def series(input_modes, n):
    v = [{} for _ in range(n + 1)]
    for (order, freq), h in input_modes.items():
        v[order][freq] = v[order][-freq] = Q(h)
    high = schur(v, 4, n)
    low = schur(v, 0, n)
    P = cost(v, n)
    G = [(h - l) / M - r for h, l, r in zip(high, low, P, strict=True)]
    assert G[2] == 0 and all(G[j] == 0 and P[j] == 0 for j in range(1, n + 1, 2))
    return G, P


def optimize(r, n=6):
    # Leading coefficient is 1 at ±1 and r at ±3.
    modes = {(1, 1): Q(1), (1, 3): Q(r)}
    for order, frequencies in [(2, (2, 6)), (3, (5, 7, 9))]:
        if n < 2 * order:
            break

        def value(y, degree=2 * order):
            return series(y, degree)[0][-1]

        f = value(modes)
        new = {}
        change = Q(0)
        for freq in frequencies:
            key = order, freq
            fp = value(modes | {key: 1})
            fm = value(modes | {key: -1})
            a = (fp + fm) / 2 - f
            b = (fp - fm) / 2
            assert -a > 0
            new[key] = -b / (2 * a)
            change -= b * b / (4 * a)
        modes.update(new)
        assert value(modes) == f + change
    return series(modes, n)


def coefficients():
    G1, P1 = optimize(1)
    G2, P2 = optimize(2)
    H1, L1 = optimize(-1)
    H2, L2 = optimize(-2)
    assert G1[4] == H1[4] and G2[4] == H2[4]
    X = optimize(0, 4)[0][4]
    Z = ((G2[4] - X) / 4 - (G1[4] - X)) / 3
    Y = G1[4] - X - Z
    r2 = (Y - 2 * X) / (Y - 2 * Z)
    assert r2 > 0
    # G4= X+Yr^2+Zr^4. Difference at signs r and -r is
    # linear in r and r^3 for G6, linear in r for P4.
    at_one = (G1[6] - H1[6]) / 2
    d2 = (G2[6] - H2[6]) / 4
    d3 = (d2 - at_one) / 3
    d1 = at_one - d3
    P4 = (P1[4] - L1[4]) / 2
    assert 2 * P4 == (P2[4] - L2[4]) / 2
    S = 2 * (1 + r2)
    C4 = X + Y * r2 + Z * r2**2
    sign = (d1 + d3 * r2 - 2 * C4 * P4 / S) / S**3
    rows = [X / 4, Y / 4, Z / 4, d1, d3, P4]
    expected = [
        Q(F(-746957, 665640), F(-35753, 266256)),
        Q(F(11817, 14792), F(165, 7396)),
        Q(F(-158891, 2795688), F(-151897, 5591376)),
        Q(F(634332603667, 5907688128), F(64313340511, 5907688128)),
        Q(F(-118026376567, 13784605632), F(-22982215969, 41353816896)),
        Q(F(-270701, 22188), F(-6531, 7396)),
    ]
    assert rows == expected
    assert sign > F(147, 1000) and Q(148) / 1000 > sign
    return rows, r2, sign


def check():
    _, r2, sign = coefficients()
    print("Six coefficient pairs agree in Q(sqrt(105)).")
    print(
        f"First share {float(1 / (1 + r2)):.11f}, signed coefficient {float(sign):.11f}, "
        f"phase difference {float(sign * 2) * float(r2) ** 0.5:.11f}"
    )


if __name__ == "__main__":
    check()
