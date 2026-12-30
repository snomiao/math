"""Rational existence certificates for the antiperiodic gap transitions.

Only integer and rational arithmetic enters the acceptance test.
The program computes a preconditioner by rational elimination and checks
the image of each whole box by the mean value theorem.  Run with
assertions enabled, as for certificate.py.
"""

from fractions import Fraction as Q
from math import factorial

from certificate import SCALE, Box, box


def mag(x):
    return max(abs(x.lo), abs(x.hi))


def unit(index):
    return [box(int(i == index)) for i in range(5)]


class Jet:
    """The value and five partials, outward rounded in units of 1/SCALE."""

    def __init__(self, x, dx=None):
        self.x = box(x)
        self.dx = unit(-1) if dx is None else dx

    def __neg__(self):
        return Jet(-self.x, [-u for u in self.dx])

    def __add__(self, y):
        if not isinstance(y, Jet):
            return Jet(self.x + y, self.dx)
        return Jet(self.x + y.x, [u + v for u, v in zip(self.dx, y.dx)])

    __radd__ = __add__

    def __sub__(self, y):
        return self + (-y)

    def __rsub__(self, y):
        return -self + y

    def __mul__(self, y):
        if not isinstance(y, Jet):
            return Jet(self.x * y, [a * y for a in self.dx])
        return Jet(self.x * y.x, [a * y.x + self.x * b for a, b in zip(self.dx, y.dx)])

    __rmul__ = __mul__

    def __truediv__(self, y):
        if not isinstance(y, Jet):
            return Jet(self.x / y, [a / y for a in self.dx])
        z = self.x / y.x
        return Jet(z, [(a - z * b) / y.x for a, b in zip(self.dx, y.dx)])

    def __rtruediv__(self, y):
        return Jet(y) / self

    def sqrt(self):
        z = self.x.sqrt()
        return Jet(z, [a / (2 * z) for a in self.dx])


def atan_unit(q):
    series = sum(Q((-1) ** i, (2 * i + 1) * q ** (2 * i + 1)) for i in range(32))
    return box(series) + Box(0, box(Q(1, 65 * q**65)).hi)


PI = 16 * atan_unit(5) - 4 * atan_unit(239)


def trig(z, sign):
    """Sign +1 for hyperbolic, -1 for circular functions."""
    assert mag(z.x) <= 6 * SCALE
    c, s, term = box(1), box(0), box(1)
    for n in range(1, 72):
        term = term * z.x / n
        if n % 2:
            s += term
        else:
            term *= sign
            c += term
    assert 2 * 6**72 * SCALE < factorial(72)
    s += Box(-1, 1)
    c += Box(-1, 1)
    return (Jet(c, [sign * s * v for v in z.dx]), Jet(s, [c * v for v in z.dx]))


def polynomial_product(a, b):
    out = [Jet(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def polynomial_derivative(a):
    return [v * i for i, v in enumerate(a) if i > 0]


def check_disk(a):
    """Verify bounds on the closed disk |w| <= 2."""
    tail = sum(mag(z.x) * 2**i for i, z in enumerate(a) if i > 0)
    assert a[0].x.lo - tail >= SCALE // 1000
    assert mag(a[0].x) + tail <= 100 * SCALE
    for j in range(5):
        assert sum(mag(z.dx[j]) * 2**i for i, z in enumerate(a)) <= 100 * SCALE


def integrals(s, nu, gamma, X):
    """The four quadratures on the nonconstant interval, with all partials.

    With t=X*z and w=2*z*z-1 the inverse speed is F=sqrt(P/Q).
    Integrate the Taylor series by the exact moments of w.  check_disk
    bounds P, Q and R away from zero, and the P and Q square roots
    are single valued there.  Thus |F|<400 and |dF|<4e7.  For F, F/R
    and F/P^2 the same disk bounds give <1e15 for values and partials.
    The degree-160 Cauchy tail on [-1,1] is below one rounding unit.
    """
    v = X * X
    P = [1 - v / 2, -v / 2]
    R = [s + v / 2, v / 2]
    den = polynomial_product(R, [P[0] + gamma, P[1]])
    for i in range(2):
        den[i] += s * nu * nu * P[i]
    for poly in (P, R, den):
        check_disk(poly)
    # 2 P Q F' = (P' Q - P Q') F
    a = polynomial_product(P, den)
    b = [
        x - y
        for x, y in zip(
            polynomial_product(polynomial_derivative(P), den),
            polynomial_product(P, polynomial_derivative(den)),
        )
    ]
    values = [Jet(0)] * 4
    F = [(P[0] / den[0]).sqrt()]
    angle, once, twice = Jet(0), Jet(0), Jet(0)
    moment = box(1)
    for n in range(161):
        if n:
            moment = (1 - 2 * n * moment) / (2 * n + 1)
            g = sum(
                (b[i] - a[i + 1] * (2 * (n - i - 1))) * F[n - i - 1]
                for i in range(min(n, 3))
            )
            F.append(g / (2 * n * a[0]))
        angle = (F[n] - R[1] * angle) / R[0]
        once = (F[n] - P[1] * once) / P[0]
        twice = (once - P[1] * twice) / P[0]
        next_moment = (1 - (2 * n + 2) * moment) / (2 * n + 3)
        values[0] += F[n] * moment
        values[1] += angle * moment
        values[2] += twice * moment
        values[3] += twice * ((moment + next_moment) / 2)
    assert 10**15 * SCALE < 2**160
    tail = Jet(Box(-1, 1), [Box(-1, 1)] * 5)
    return [X * (z + tail) * c for z, c in zip(values, [1, nu * s, gamma, gamma * v])]


def equations(point, radius, q, rho):
    """Dimensionless coordinates s, nu, gamma, X, H.  The last equation
    requires equality with the positive grid at the same variation."""
    s, nu, gamma, X, H = [
        Jet(box(z) + Box(-radius, radius), unit(i)) for i, z in enumerate(point)
    ]
    assert min(z.x.lo for z in [s, nu, gamma, X, H]) > 0
    assert X.x.hi < SCALE and 0 < rho <= 1 and q >= 3 and q % 2 == 1
    phi = Jet(PI / (2 * q))
    cos_phi, _ = trig(phi, -1)
    T = 1 + s
    v = X * X
    cut, theta, B, Bt = integrals(s, nu, gamma, X)
    assert cut.x.lo > 0 and (H - cut).x.lo > 0
    assert theta.x.lo > 0 and (phi - theta).x.lo > 0
    C, S = trig(H - cut, 1)
    cos_rem, sin_rem = trig(phi - theta, -1)
    speed = ((s + v) * (1 + gamma / (1 - v)) + s * nu * nu).sqrt()
    D = (s + v).sqrt()
    R = D * C + X * speed * S / D
    I = nu * s * S / D
    dR = D * S + X * speed * C / D
    dI = nu * s * C / D
    Y = X * C + speed * S
    dY = X * S + speed * C
    W = R * R + I * I
    A = (R * dR + I * dI) / W
    assert A.x.lo > 0 and R.x.lo > 0 and I.x.lo > 0
    return [
        B - A * rho,
        I * cos_rem - R * sin_rem,
        dY - T * A * Y,
        A * (W - Y * Y / T) - s * (B + Bt / T),
        s * A * (1 + rho) * trig(2 * H, 1)[1] - 2 * cos_phi * cos_phi,
    ]


def approx_inverse(F):
    mat = []
    for i, z in enumerate(F):
        row = [Q(y.lo + y.hi, 2 * SCALE) for y in z.dx]
        mat.append(row + [Q(int(i == j)) for j in range(5)])
    for i in range(5):
        pivot = mat[i][i]
        assert pivot
        mat[i] = [v / pivot for v in mat[i]]
        for j in range(5):
            if j != i:
                a = mat[j][i]
                mat[j] = [v - a * u for v, u in zip(mat[j], mat[i])]
    return [[box(v) for v in row[5:]] for row in mat]


def certify(point, q, rho):
    radius = SCALE // 10**18
    J = equations(point, radius, q, rho)
    F = equations(point, 0, q, rho)
    C = approx_inverse(F)
    # Check that x-C*F(x) maps the closed box into its interior.
    bound = 0
    for i, row in enumerate(C):
        displacement = sum(z * f.x for z, f in zip(row, F))
        norm = sum(
            mag(k - sum(z * f.dx[j] for z, f in zip(row, J)))
            for j, k in enumerate(unit(i))
        )
        cost = mag(displacement) * SCALE + norm * radius
        assert cost < radius * SCALE
        bound = max(bound, Q(cost, radius * SCALE))
    y = 2 * box(point[-1]) + Box(-2 * radius, 2 * radius)
    digit = 10**16
    lo = y.lower() * digit
    u = lo.numerator // lo.denominator
    assert Q(u, digit) < y.lower() and y.upper() < Q(u + 1, digit)

    def decimal(z):
        return f"{z // digit}.{z % digit:016d}"

    print(
        q,
        rho,
        decimal(u),
        "< switch <",
        decimal(u + 1),
        "image/radius <",
        Q(bound.numerator * 10000 // bound.denominator + 1, 10000),
    )


# Centers in units of 10^-24, from floating continuation followed by
# Newton refinement.  Only the enclosure test is needed for the proof.
CENTERS = [
    (
        3,
        Q(1),
        [
            144018059942791587147012,
            1053463981709176428089380,
            2306436542352240914993282,
            394126211254939218150667,
            1120784041664675054978155,
        ],
    ),
    (
        3,
        Q(1, 2),
        [
            78535260223855798410007,
            788827378526369891223736,
            947682045381502282392936,
            251477111555717930680519,
            1613743821817288879654333,
        ],
    ),
    (
        3,
        Q(1, 10),
        [
            17386442917267206453937,
            617773901524132650404132,
            167865898886193446262240,
            103396311736957399525022,
            2529815924725665310719980,
        ],
    ),
    (
        5,
        Q(1),
        [
            151797653626414431441984,
            565714359871128629078244,
            2002924804116195854137857,
            393592937779033351510053,
            1206887696740995989426785,
        ],
    ),
    (
        5,
        Q(1, 2),
        [
            82650429854988373721602,
            435845049083504838397801,
            865719697484245040737960,
            251383273828596237368531,
            1689141959850552827218321,
        ],
    ),
    (
        5,
        Q(1, 10),
        [
            18263151730145789408459,
            346510765003834055690358,
            157114534435323840478934,
            103388554113133391566212,
            2600137377497347681799087,
        ],
    ),
    (
        7,
        Q(1),
        [
            153872345224192009827729,
            392908103184473376141694,
            1934004994339407588210742,
            393364501308013835775116,
            1229442424662006119712377,
        ],
    ),
    (
        7,
        Q(1, 2),
        [
            83746897781505644164845,
            304760610429102033609883,
            845875104568263844807114,
            251301152478801434112405,
            1709150018339768081265148,
        ],
    ),
    (
        7,
        Q(1, 10),
        [
            18496358267765917615209,
            243204218991751993263006,
            154428715587756715917919,
            103362364520771452451241,
            2618900085021332615450782,
        ],
    ),
    (
        9,
        Q(1),
        [
            154717787318193312911468,
            302173534941667607943735,
            1907138873882795245982661,
            393261469159923076259235,
            1238592477735388563913940,
        ],
    ),
    (
        9,
        Q(1, 2),
        [
            84193597694967892737510,
            235007046305870965829663,
            838006518024836006787017,
            251261040517868336502045,
            1717294975732606623307748,
        ],
    ),
    (
        9,
        Q(1, 10),
        [
            18591320464247995057571,
            187820786027488119661507,
            153354516476320403990710,
            103348874964489730866348,
            2626549506748583211697513,
        ],
    ),
]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run this certificate with assertions enabled")
    for q, rho, center in CENTERS:
        certify([Q(v, 10**24) for v in center], q, rho)
