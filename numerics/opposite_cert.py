"""Zero-mean upper ratio for opposite signs at background 1/2.

An existence certificate for each threshold. Integrate the residuals
at the center using complex balls and enclose their derivatives over
the whole box by real ball arithmetic on equal subintervals. The
norm test also proves invertibility of the preconditioner. All square roots in complex integration use
the analyticity flag so a branch cut cannot be crossed silently.
"""

from flint import acb, arb, arb_mat, arb_series, ctx

CENTERS = {
    "n": [
        "1.36771712393551728953107521094926543251057927",
        "0.693585817593179528415832638753927335128621465",
    ],
    "p": [
        "1.17173997927959517312600411490560563179336043",
        "0.842370141152091163460177582756228543650443233",
    ],
    "a": [
        "3.01681337239026704628065788428312879157599249",
        "5.45126511150203712203556394750069146065494502",
        "2.36110768383642847287191302307283238060637891",
    ],
    "r": [
        "1.93288257873844784631953409837879826544787945",
        "0.636235895984765861827509237541788097517695081",
        "0.459769197213332873681930395296757672858581908",
        "0.330901331655150183960757666695635271116754861",
    ],
}
NAMES = {"n": "Neumann", "p": "Periodic", "a": "Antiperiodic", "r": "Robin"}
PANELS = 512


def integrands(k, j, y, s, c, analytic):
    def root(u):
        return u.sqrt(analytic=analytic) if isinstance(u, acb) else u.sqrt()

    T = y[0]
    r = 0 if k == "a" else y[j + 1]
    omega = y[2] if k == "a" else 0
    C = (1 - r * r) * c * c
    U = r * r + (1 - r * r) * s * s
    D = 1 + T * C
    h = (1 + T) / D
    if k == "a":
        R = T * U / 4 + omega * omega * (h - 1) + y[1]
        m = T * C / root(D * R)
    elif k == "r":
        R = T * U / 4 + y[-1]
        m = T * C * s * root((1 - r * r) / (D * U * R))
    else:
        R = T * (1 - r * r) * s * s / 4
        m = 2 * T * C / root(D * T * U)
    return m, (R + (T * U - 1) / 4 - omega * omega * h) * m, omega * h * m


def integral(k, j, y, i):
    def integrand(t, analytic):
        s, c = t.sin_cos()
        return integrands(k, j, y, s, c, analytic)[i]

    val = acb.integral(
        integrand, 0, arb.pi() / 2, rel_tol=arb("1e-38"), abs_tol=arb("1e-38")
    )
    assert val.imag.contains(0)
    assert val.real.is_finite() and val.real.rad() < arb("1e-33")
    return val.real


def parts(k, j, y, deriv):
    if not deriv:
        length = integral(k, j, y, 0)
        cost = integral(k, j, y, 1)
        phase = integral(k, j, y, 2) if k == "a" else 0
    else:
        length = cost = phase = 0
        dt = arb.pi() / (2 * PANELS)
        for i in range(PANELS):
            z = arb(i, arb(1) / 2) + arb(1) / 2
            s, c = (z * dt).sin_cos()
            a, b, d = integrands(k, j, y, s, c, False)
            length += a * dt
            cost += b * dt
            if k == "a":
                phase += d * dt
    if k == "r":
        T, r, b = y[0], y[j + 1], arb(3 + j) / 5
        cost += b * (T * r * r - 1)
        phase = (b * b - arb(1) / 4) * T * r * r + b * b * r * r / (1 - r * r) - y[-1]
    return length, cost, phase


def system(k, y, deriv=False):
    length, cost, aux = parts(k, 0, y, deriv)
    if k == "r":
        l2, c2, q = parts(k, 1, y, deriv)
        return length + l2 - 1, cost + c2, aux, q
    if k == "a":
        return 2 * length - 1, 2 * cost, 2 * aux - arb.pi()
    return (1 if k == "n" else 2) * length - 1, cost


def certify(k):
    center = [arb(x).mid() for x in CENTERS[k]]
    n = len(center)
    radius = arb("1e-24")
    box = [arb(x, radius) for x in center]
    assert box[0] > 0
    if k == "a":
        assert all(i > 0 for i in box)
    else:
        assert 0 < box[1] < 1
    if k == "r":
        assert 0 < box[2] < 1 and box[3] > 0
    F = arb_mat([[v] for v in system(k, center)])
    J = arb_mat(n, n)
    for col in range(n):
        jet = [arb_series([x, int(col == i)]) for i, x in enumerate(box)]
        for row, v in enumerate(system(k, jet, True)):
            J[row, col] = v[1]
    I = arb_mat([[int(i == j) for i in range(n)] for j in range(n)])
    R = arb_mat([[J[i, j].mid() for j in range(n)] for i in range(n)]).inv()
    B = I - R * J
    offset = R * F
    bound = max(
        (abs(offset[i, 0]) / radius + sum(abs(B[i, j]) for j in range(n))).upper()
        for i in range(n)
    )
    low = CENTERS[k][0][:22]
    assert arb(low) < box[0] < arb(low) + arb("1e-20")
    print(NAMES[k], low, "+ (0, 1e-20), normalized image <=", bound.str(10))
    assert bound < arb({"n": 30, "p": 22, "a": 175, "r": 97}[k]) / 1000


if __name__ == "__main__":
    ctx.prec = 200
    ctx.cap = 2
    for k in CENTERS:
        certify(k)
