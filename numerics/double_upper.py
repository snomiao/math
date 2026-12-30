"""Test the supremum for a lower periodic member at fixed positive mean.

All variables refer to the Neumann and Dirichlet problems obtained on
the rescaled half circle. Both original levels are four times the
computed levels. These are floating point checks, without certification.
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root
from upper import jacobian, quadrature


def high(a, m, ratio):
    z, T = a * a, m * np.pi
    B0 = z + T * T
    g = 1 if ratio else z / B0
    r = np.sqrt(4 * z * g * T**2 / (B0 - g * z))

    def eq(b):
        return (
            1 / (2 * T) + 2 * T * r * (1 - b) / (np.tanh(r * b) * (4 * T * T + r * r))
        ) * np.sin(2 * T * b) + r * r * (1 - b) * np.cos(2 * T * b) / (4 * T * T + r * r)

    b = brentq(eq, 1 / (4 * m), 1 / (2 * m), xtol=1e-15)
    C = r * (1 - b) / np.sinh(r * b)
    ell = 1 - b
    D = ell * (2 * ell * ell / 3 - 1 / (2 * T * T) - ell / (T * np.tan(2 * T * b)))
    return r, b, C, D


def initial(a, m, s, ratio):
    z, T = a * a, m * np.pi
    B0 = z + T * T
    g0 = 1 if ratio else z / B0
    r, b, C, D = high(a, m, ratio)
    e = 1 - s
    k = a * np.sqrt(e)
    gap = T * np.sqrt(1 + e)
    g = g0 * (1 - e * z * D) if ratio else g0
    loss = e * C * (B0 - g0 * z) / T**2
    chi = np.arcsinh(np.sqrt((g + loss) / g0) * np.sinh(r * b / 2))
    return np.log([k, gap, g / (1 - g), loss / (1 - loss), chi])


def phases(a, m, s, ratio, p, order=96, data=False):
    # The last variable is the upper end of a transformed arc.
    # Write loss=1-nu. The change sinh(xi) = sqrt(scale) sinh(x)
    # regularizes both small loss and small harmonic amplitude g.
    k, h, og, ol, chi = np.exp(p)
    z = a**2
    A = z + k * k
    B = A + h * h
    J = np.sqrt(k * k + h * h)
    kap = 1 if ratio else A / B
    g, loss = og / (1 + og), ol / (1 + ol)
    om0 = a * h / np.sqrt(A * (1 + ol))
    D0 = h * h + A / (1 + og)
    scale = loss / (g + loss)
    coeff = (z / (1 + og) + om0**2) * D0

    def state(x):
        S = np.sinh(x)
        U = np.sqrt(1 + scale * S * S)
        M = np.sqrt(1 + g * scale * S * S)
        D = D0 + h * h * g * scale * S * S
        dx = np.sqrt(D / (g + loss + g * S * S)) * np.cosh(x) / (a * h * U)
        return U, M, dx, coeff / D**2

    x, w = quadrature(order)
    U, M, dx, V = state(chi * x)
    W = w * chi * dx
    b = W.sum()
    phi = om0 * (W @ (1 / M**2))
    u, y, dx1, Vb = state(chi)
    p1 = scale * np.sinh(chi) * np.cosh(chi) / (dx1 * u * u)
    r1 = g * (u / y) ** 2 * p1
    om = om0 / y**2
    # The angular inequality selects the principal arctangent and
    # removes extraneous roots from later half waves.
    angle = np.arctan(2 * r1 * om / (J**2 - om**2 + r1 * r1)) / 2
    D = r1 + om * np.tan(angle)
    l1 = np.arctan(p1 / k) / k
    l2 = ((m - 0.5) * np.pi + np.arctan(D / J)) / J
    la = J * l2
    ma = u**2 * (l1 + (1 + l1 * p1) * p1 / k**2) / 2
    S2 = np.sin(2 * la) / (2 * J)
    mb = y**2 * (
        (l2 + S2) / 2 + r1 * (np.sin(la) / J) ** 2 + (r1 * r1 + om**2) * (l2 - S2) / (2 * J**2)
    )
    mu, my = ma + W @ (V * U**2), mb + W @ (V * M**2)
    if data:
        return A, B, g, loss, chi, b, phi, mu, my, state(0)[3], Vb, p1, r1, om, om0
    orth = phi - np.pi / 2 + angle
    return np.array(
        [
            np.log(l1 / l2),
            b + l2 - 1,
            np.log((W @ V + l2) / (s * (b + l2))),
            np.log(g * mu / (kap * my)),
            orth,
        ]
    )


def solve(a, m, s, ratio, start):
    def fun(p):
        return phases(a, m, s, ratio, p)

    r = root(fun, start, jac=lambda p: jacobian(fun, p), options={"xtol": 1e-11})
    err = max(abs(phases(a, m, s, ratio, r.x, order=160)))
    A, B, g, loss, _chi, b, phi, _mu, _my, v0, vb, _p1, r1, om, _om0 = phases(
        a, m, s, ratio, r.x, data=True
    )
    sig = np.linalg.svd(jacobian(fun, r.x), compute_uv=False)
    assert A > a * a
    assert B > A and 0 < g < 1 and 0 < loss <= 1 and 0 < vb <= v0 <= a * a / A * (1 + 2e-12)
    assert err < 1e-8 and np.pi / 4 < phi < np.pi / 2 + 2e-11 and 1 - s < b < 1, (
        a,
        m,
        s,
        ratio,
        err,
        phi,
        b,
    )
    assert phi > np.pi / 4 and om > 0 and r1 > 0
    return r.x, err, sig[-1]


def path(a, m, ratio):
    samples = [
        0.999,
        0.995,
        0.99,
        0.98,
        0.95,
        0.9,
        0.8,
        0.7,
        0.6,
        0.5,
        0.4,
        0.3,
        0.2,
        0.1,
        0.05,
        0.02,
        0.01,
        0.005,
        0.002,
        0.001,
    ]
    last = None

    def logit(x):
        return np.log(x / (1 - x))

    old = prev = par = None
    top = 1 - min(0.001, (2e-5 if a >= 45 and ratio else 0.002) / (1 + a * a))
    for target in [top] + samples if top > samples[0] else samples:
        if last is None:
            grid = [target]
        else:
            count = int(np.ceil((logit(last) - logit(target)) / 0.14))
            grid = [
                1 / (1 + np.exp(-x))
                for x in np.linspace(logit(last), logit(target), count + 1)[1:-1]
            ] + [target]
        for s in grid:
            if old is None:
                start = initial(a, m, s, ratio)
            else:
                start = par + (par - old) * (
                    (logit(s) - logit(last)) / (logit(last) - logit(prev))
                )
            old = par if last is not None else None
            prev = last
            par, err, sig = solve(a, m, s, ratio, start)
            last = s
        if target in samples:
            yield s, par, err, sig


def spatial(a, m, s, ratio, par):
    """Use three spatial mode equations and their integral constraints.

    The density in this integration is obtained from the second derivative
    of the switching profile, without the transformed contact coordinate.
    """
    A, B, _g, _, _, b, phi, mu, my, v0, vb, p, rho, om, om0 = phases(
        a, m, s, ratio, par, data=True
    )
    z = a * a
    E = np.array([A, B, B])
    kap = 1 if ratio else A / B
    ell = 1 - b
    start = 1 / np.sqrt([mu, my, my])
    start[2] = 0.0

    def integrate(fun, x, y, u):
        r = solve_ivp(
            fun, (x, y), u, method="DOP853", dense_output=True, rtol=2e-13, atol=3e-15
        )
        assert r.success
        return r

    def weight(values):
        u, y, f, du, dy, df = values[:6]
        return (dy * dy + df * df - kap * du * du + z * (y * y + f * f - kap * u * u)) / (
            B * (y * y + f * f) - kap * A * u * u
        )

    def field(x, values, active):
        V = weight(values) if active else 1.0
        F = values[:3]
        return np.r_[
            values[3:6],
            (z - E * V) * F,
            V * F**2,
            2 * x * F**2 / b**2 if active else np.zeros(3),
            V,
        ]

    state = np.r_[start, 0.0, 0.0, om0 / np.sqrt(my), np.zeros(7)]
    S = integrate(lambda x, y: field(x, y, True), 0.0, b, state)
    Y = S.y[:, -1]
    end = integrate(lambda x, y: field(x, y, False), b, 1.0, Y).y[:, -1]
    # The even and odd terminal conditions give the two independent
    # solutions with the same periodic level after reflection.
    mass = end[6:9]
    assert np.all(mass > 0)
    angle = np.arctan2(Y[2], Y[1])
    w0 = weight(state)
    w1 = weight(Y)
    t, w = quadrature(112)
    grid = S.sol(t * b)
    U, F, G = grid[:3]
    assert min(weight(grid)) > 0
    err = list(
        np.r_[
            end[[3, 4, 2]],
            mass[0] - 1,
            mass[1] + mass[2] - 1,
            end[-1] - s,
            angle - phi,
            w0 - v0,
            w1 - vb,
            Y[3] / Y[0] - p,
            Y[2] * Y[5] / (Y[1] ** 2 + Y[2] ** 2) + Y[1] * Y[4] / (Y[1] ** 2 + Y[2] ** 2) - rho,
            (Y[1] * Y[5] - Y[2] * Y[4]) / (Y[1] ** 2 + Y[2] ** 2) - om,
            F * F + G * G - kap * U * U - (start[1] ** 2 - kap * start[0] ** 2),
        ]
    )

    # Add atoms alpha at 0 and -1-alpha at b to the unit-mass
    # density 2x/b^2 to match the two higher level derivatives.
    def difference(data):
        return data[1] / mass[1] - data[2] / mass[2]

    alpha = -difference(Y[9:12] - Y[:3] ** 2) / difference(start**2 - Y[:3] ** 2)
    n = (Y[9:12] + alpha * start**2 - (alpha + 1) * Y[:3] ** 2) / mass
    err.extend(n[1:] - kap * n[0])
    # The even solution may be very close to zero at the interface.
    # Integrate on nested intervals on the scale of its distance to a zero.
    length = min(b, abs(Y[1] / Y[4]))
    nsplit = int(np.ceil(np.log2(b / length)))
    edges = np.r_[0.0, b * np.exp2(np.arange(-nsplit, 1))]
    t1, w1 = quadrature(36)
    centers = b - (edges[:-1, None] + np.diff(edges)[:, None] * t1)
    weights = (np.diff(edges)[:, None] * w1).ravel()
    samp = S.sol(centers.ravel())
    primitive = samp[9:12] + alpha * start[:, None] ** 2 - n[:, None] * samp[6:9]
    slopes = Y[3:6] / Y[:3]
    first = (ell + slopes * (1 + ell * slopes) / (E - z)) / 2
    second = (ell + (2 * ell * slopes - 1) * first) / (2 * (E - z))
    inner = (primitive / samp[:3]) ** 2 @ weights
    predicted = 2 * E * n**2 - 2 * E**2 * (inner + second * Y[:3] ** 2 * n**2 / 2) / mass

    def variation(x, vals, contact):
        V, H = (weight(S.sol(x)), 2 * x / b**2) if contact else (1.0, 0.0)
        C = vals.reshape(2, 4, 3)
        fields, D = C
        R = np.empty_like(C)
        R[0] = D
        R[1] = (z - E * V) * fields
        R[1, 1:3] -= E * (H - n * V) * fields[:2]
        R[1, 2] += E * n * H * fields[0]
        R[1, 3] -= E * V * fields[0]
        return R.ravel()

    C = np.zeros((2, 4, 3))
    C[0, 0] = start
    C[1, 0] = state[3:6]
    C[1, 1] = -E * alpha * start
    C[1, 2] = E * n * alpha * start
    C = (
        integrate(lambda x, y: variation(x, y, True), 0.0, b, C.ravel())
        .y[:, -1]
        .reshape(2, 4, 3)
    )
    C[1, 1] += (alpha + 1) * E * C[0, 0]
    C[1, 2] += (alpha + 1) * E * (C[0, 1] - n * C[0, 0])
    C = (
        integrate(lambda x, y: variation(x, y, False), b, 1.0, C.ravel())
        .y[:, -1]
        .reshape(2, 4, 3)
    )
    boundary = C[1].copy()
    boundary[:, 2] = C[0, :, 2]
    actual = -2 * E * boundary[2] / boundary[3]
    c = B / A if ratio else 1.0
    assert mass[1:] @ actual[1:] - c * actual[0] < 0
    err.extend((boundary[:2] / boundary[3]).ravel())
    err.extend((actual - predicted) / (1 + abs(predicted)))

    # Independent evaluations of the constants in the curvature estimate.
    theta = rho / p
    w1 = 1 / (1 - theta) + 2 / theta
    w2 = 1 / (1 - theta) + 4 / theta
    R = p * ell
    coeff = Y[1:3] ** 2 / sum(Y[1:3] ** 2)
    e = (first[1:] @ coeff) / ell
    delta = first[0] / ell - kap * e
    margin = (
        w1 * delta**2
        + kap**2 / theta * R * (second[1:] @ coeff) / ell**3
        - A / B * R * second[0] / ell**3
    )
    assert margin > 0
    if not ratio:
        bound = (1 - A / B) * e**2 * w1 + (17 / 30) * R * w2
        cost = 2 * (A / B) * p / ell**2 * b * (w @ ((grid[6] / U) ** 2)) / Y[0] ** 2
        assert cost < bound and (1 - A / B) * bound < margin
    return max(map(abs, err))


def split_test(a, m, s, ratio, par):
    """Test a shift with rotation and the second order correction.

    Tile four reflected half-circles, each of length one. Units here
    are those of the folded equation. Shift the first two halves only.
    The two correction densities have zero mass by antisymmetry in
    the arc parameter and by reflection, respectively.
    """
    A, B, g, loss, chi, b, _, mu, my, v0, vb, _, _, _, om0 = phases(
        a, m, s, ratio, par, data=True
    )
    z = a * a
    scale = loss / (g + loss)
    rot = (z + om0**2) / B

    def contact(x):
        S = np.sinh(x)
        U2 = 1 + scale * S * S
        D = B - g * A + g * (B - A) * scale * S * S
        V = (z * (1 - g) + om0**2) * (B - g * A) / D**2
        dx = np.sqrt(D / ((g + loss + g * S * S) * (B - A) * z * U2)) * np.cosh(x)
        return V, dx, -4 * g * (B - A) * scale * S * np.cosh(x) * V / D, U2

    def transfer(E):
        # Base, relative energy derivative, first and second Taylor
        # coefficients of the shift, and the two correction directions.
        C = np.zeros((6, 2, 2))
        C[0] = np.eye(2)

        def jump(mass):
            C[2:4, 1] -= E * mass * C[[0, 2], 0]

        def arc(length, sign, active):
            def field(t, matrices):
                if sign:
                    x = t if sign > 0 else chi - t
                    V, dx, dV, _ = contact(x)
                else:
                    V, dx, dV, x = 1.0, 1.0, 0.0, 0.0
                Y = matrices.reshape(6, 2, 2)
                R = np.empty_like(Y)
                R[:, 0] = Y[:, 1] * dx
                R[:, 1] = ((z - E * V) * dx) * Y[:, 0]
                R[1, 1] -= E * V * dx * Y[0, 0]
                if active and sign:
                    R[2:4, 1] -= E * dV * sign * Y[[0, 2], 0]
                    r = x / chi
                    w = 30 * r * r * (1 - r) ** 2 / chi
                    R[4, 1] -= E * w * (2 * r - 1) * Y[0, 0]
                    R[5, 1] -= E * w * sign * Y[0, 0]
                return R.ravel()

            out = solve_ivp(
                field, (0.0, length), C.ravel(), method="DOP853", rtol=2e-13, atol=2e-15
            )
            assert out.success
            C[:] = out.y[:, -1].reshape(6, 2, 2)

        for active in [True, False]:
            if active:
                jump(v0 - rot)
            arc(chi, 1, active)
            if active:
                jump(1 - vb)
            arc(2 * (1 - b), 0, False)
            if active:
                jump(vb - 1)
            arc(chi, -1, active)
            if active:
                jump(rot - v0)
        return C

    base, den, linear, *ground = np.trace(transfer(A), axis1=1, axis2=2)
    level, energy, first, *higher = transfer(B)
    sigma = np.array([-energy[1, 0], om0**2 * energy[0, 1]]) / (4 * my * B)
    assert np.all(sigma > 0)
    error = max(
        abs((base - 2) / den),
        abs(linear / den),
        abs(sum(sigma) - 1),
        np.max(abs(level - np.eye(2))),
        np.max(abs(first)),
    )
    c = B / A if ratio else 1.0
    projected = np.array(
        [
            -B * np.linalg.solve(energy, H) + c * A * G / den * np.eye(2)
            for H, G in zip(higher, ground, strict=True)
        ]
    )
    traces = np.diagonal(projected, axis1=1, axis2=2) @ sigma
    # The predicted gain is the ground form of a pair of opposite
    # point loads. The two equal arcs connect the cuts in parallel.
    t, w = quadrature(160)
    _, dx, _, u2 = contact(chi * t)
    k = np.sqrt(A - z)
    integral = chi * (w @ (dx / u2)) + np.sin(2 * k * (1 - b)) / (2 * k * contact(chi)[3])
    gain = c * (z - A * rot) ** 2 * integral / (4 * mu)
    assert gain > 0 and traces[0] > 0

    # Cancel the difference between the diagonal entries and one
    # off-diagonal entry. The other must vanish by self-adjointness.
    system = np.array([projected[:, 0, 0] - projected[:, 1, 1], projected[:, 0, 1]])
    correct = np.linalg.solve(system[:, 1:], -system[:, 0])
    lifted = np.einsum("i,ijk->jk", np.r_[1.0, correct], projected)
    residual = np.max(abs(lifted / gain - np.eye(2)))
    return error, max(abs(traces[0] / gain - 1), residual), max(abs(traces[1:]))


def near_zero(a, m, s, ratio, par):
    A, B, g, _, _, b, _, _, _, v0, vb, *_ = phases(a, m, s, ratio, par, data=True)
    z = a * a
    T = (m - 0.5) * np.pi
    P = a * np.tanh(a)
    x, w = quadrature(128)
    c = 1 / (1 + np.cosh(a) ** 2) if ratio else 0.0
    N = w @ (1 / (1 + c * np.sinh(a * x) ** 2))
    omega = np.pi / (2 * N)
    coeff = (z * (1 - c) + omega**2) / T**2
    if ratio:
        ref = 1 + N / P * (z + omega**2 / (1 - c)) - 2 * T * T / 3
        actual = B / A - T * T / (P * s)
    else:
        ref = 2 * z + np.pi**2 / 2 - P
        actual = s * (B - A) - T * T / s
    end = coeff / (1 + c * np.sinh(a * b) ** 2) ** 2
    return max(
        abs(actual - ref) / (1 + abs(ref)),
        abs(v0 / (coeff * s * s) - 1),
        abs(vb / (end * s * s) - 1),
        abs(g - c),
    )


def near_one(a, m, s, ratio, par):
    A, B, _, _, _, b, _, _, _, v0, *_ = phases(a, m, s, ratio, par, data=True)
    z = a * a
    T = m * np.pi
    delta = 1 - s
    _r, length, C, D = high(a, m, ratio)
    if ratio:
        ref = (z + T * T) * D / 2
        actual = (B / A - (z + T * T) / z) / delta**2
    else:
        ref = z * z * D / 2
        actual = (B - A - T * T / s) / delta**2
    assert ref > 0 and actual > 0
    return max(
        abs((b / length) - 1), abs((1 - v0) / (delta * (1 + C)) - 1), abs(actual / ref - 1)
    )


def slope_test(a, m, s, ratio, par):
    A, B, g, _, _, _, _, mu, my, *_ = phases(a, m, s, ratio, par, data=True)
    kap = 1 if ratio else A / B
    d = 1 / my - kap / mu
    slope = (B / A if ratio else B) * d

    def value(t):
        p, _, _ = solve(a, m, t, ratio, par)
        x, y, *_ = phases(a, m, t, ratio, p, data=True)
        return y / x if ratio else y - x

    step = 0.0002 * min(s, 1 - s)
    diff = (
        value(s + 2 * step) - 8 * value(s + step) + 8 * value(s - step) - value(s - 2 * step)
    ) / (12 * step)
    assert slope > 0 and abs(g - kap * my / mu) < 1e-11
    if not ratio:
        assert s * slope > B - A
    return abs(diff / slope - 1)


def main():
    inner = [(0.25, 1), (0.5, 1), (1, 1), (1, 2), (2, 1), (3, 1), (4, 2)]
    outer = [
        (0.05, 1),
        (5, 1),
        (8, 1),
        (10, 1),
        (10, 3),
        (10, 10),
        (20, 1),
        (30, 3),
        (50, 1),
        (100, 2),
    ]
    errors, singular, second, slope, small, large = [], [], [], [], [], []
    shifts = []
    for a, m in inner + outer:
        for ratio in [True, False]:
            for s, par, err, sig in path(a, m, ratio):
                errors.append(err)
                singular.append(sig)
                if (a, m) not in inner:
                    continue
                if s in [0.3, 0.5, 0.7]:
                    shifts.append(split_test(a, m, s, ratio, par))
                if s in [0.1, 0.3, 0.5, 0.7, 0.9]:
                    second.append(spatial(a, m, s, ratio, par))
                    slope.append(slope_test(a, m, s, ratio, par))
                    if a == 0.25 and s in [0.1, 0.5, 0.9]:
                        A, B, _, _, _, b, phi, *_ = phases(a, m, s, ratio, par, data=True)
                        print(
                            "R" if ratio else "G",
                            f"s={s}, length={b:.10f}, phi={phi:.10f}, "
                            f"sharp value={B / A if ratio else 4 * (B - A):.10f}",
                        )
                if s == 0.001:
                    t = s / 10
                    start = par + np.log([np.sqrt(10), 10, 1 if ratio else 0.1, 0.1, 1])
                    p, _, _ = solve(a, m, t, ratio, start)
                    small.append(near_zero(a, m, s, ratio, par))
                    assert near_zero(a, m, t, ratio, p) < 0.14 * small[-1]
                if s == 0.999:
                    t = 1 - 0.0001
                    p, _, _ = solve(a, m, t, ratio, initial(a, m, t, ratio))
                    large.append(near_one(a, m, s, ratio, par))
                    assert near_one(a, m, t, ratio, p) < 0.14 * large[-1]
    print(
        f"{len(errors)} systems, max residual {max(errors):.3g}, "
        f"smallest sampled singular value {min(singular):.3g}"
    )
    print(
        f"{len(second)} spatial tests, max residual {max(second):.3g}, "
        f"relative slope discrepancy {max(slope):.3g}"
    )
    print(
        f"{len(small)} tests per endpoint, max normalized error "
        f"{max(small):.3g} at .001 and {max(large):.3g} at .999"
    )
    first, lift, trace = np.max(shifts, axis=0)
    print(
        f"{len(shifts)} shifts, max first residual {first:.3g}, "
        f"relative correction discrepancy {lift:.3g}, trace error {trace:.3g}"
    )
    assert first < 3e-9 and lift < 2e-6 and trace < 1e-7
    assert max(second) < 2e-8 and max(slope) < 2e-7
    assert max(small) < 0.03 and max(large) < 0.01


if __name__ == "__main__":
    main()
