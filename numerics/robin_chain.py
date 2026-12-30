"""Sharp lower ratios and fixed-ceiling levels at arbitrary Robin indices.

Solve four matching equations, check the admissibility tests, then
shoot both modes from one physical endpoint independently. This is
a floating point diagnostic, not the interval proof for n = 2.
"""

from math import asinh, atanh, cosh, exp, log, sinh, sqrt, tanh

import numpy as np
from robin_pair import end
from robin_sites import solve
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq, root


def initial(data):
    a, b0, b1, n = data
    T, sites, _ = solve(*data)
    gaps = np.diff(sites)
    (ix,) = np.where(max(gaps) - gaps < 1e-9)
    i, j = ix[0], ix[-1]
    C = a / np.tanh(a * gaps)
    w = np.r_[b0, C] + np.r_[C, b1]
    w[1:-1] *= 0.5
    delta = (T - 1) / (T + 1)
    # Common endpoint slope after fixing the lowest F value at -1.
    b = a / tanh(a * gaps[i] / 2)
    u = np.sqrt(b / (2 * delta * w))
    v = (u[i] - u[i + 1]) / (2 * cosh(a * gaps[i] / 2))
    eta = (1 - (T - 1) * v * v) / sinh(a * gaps[i] / 2) ** 2
    right = (u[j + 1] - u[j]) / (2 * cosh(a * gaps[j] / 2))
    return (int(i), int(n - 2 - j)), np.array(
        [log(T - 1), log(eta), asinh(v), asinh(right)]
    )


def evaluate(data, rho, counts, z, ceiling=None, check=False):
    a, b0, b1, n = data
    if ceiling is None:
        T, M = 1 + exp(z[0]), -rho
    else:
        T, M = ceiling, exp(z[0]) - rho
    tau, eta = T - 1, exp(z[1])
    J = a * a * (1 + (1 + eta) / T)
    num = n - 1 - sum(counts)
    angle = end(a, 0.0, T, M, eta).theta
    assert num > 0

    def D(t):
        return 1 - tau * sinh(t) ** 2

    def dx(t):
        u = D(t)
        return sqrt(u / (u + eta)) / a

    def mass(t):
        return a * a * eta * dx(t) / D(t) ** 2

    def half(t):
        v, u = sinh(t), cosh(t)
        k = sqrt(1 + eta / D(t))
        s = sqrt((1 + M) * D(t) / eta)
        c = sqrt(1 + s * s)
        return (
            c * u + s * k * v,
            c * v + s * k * u,
            a * (s * u + c * k * v),
            a * (s * v + c * k * u),
            asinh(s) / a,
        )

    def side(t, count, b):
        U, V, p, q, d = half(t)
        length = d + quad(dx, 0, t)[0]
        negative = quad(mass, 0, t)[0]
        history = []
        for j in range(count + 1):
            B = V * q - U * p
            E = (q / V - T * p / U) / tau
            H = T * V * V - U * U
            if check:
                assert min(U, V, q, B) > 0 and T * p * p < q * q
                assert abs(V * V - U * U - M) < 1e-7
                assert (
                    abs(q * q / T - p * p - a * a * (V * V / T - U * U) - J) < 1e-6 * J
                )
            if j == count:
                mu = (q / V - p / U) / tau
                Z = V * V / T - U * U
                if Z > 0 and Z * (b * b - a * a) > J:
                    e = sqrt(a * a + J / Z)
                    tail = (atanh(a / e) - atanh(a / b)) / a
                else:
                    tail, e = 0.0, b
                if check:
                    assert mu > 0 and tail >= 0
                length += tail
                history.append((mu, tail))
                break

            mu = 2 * B / H
            p -= mu * U
            q -= T * mu * V
            ell = atanh(2 * a * B / (q * q - p * p + a * a * M)) / a
            if check:
                assert mu > 0 and q < 0 and T * p * p < q * q and ell > 0
                assert M - B * tanh(a * ell / 2) / a >= -1 - 1e-8
            c, s = cosh(a * ell), sinh(a * ell)
            U, p = c * U + s * p / a, c * p + a * s * U
            V, q = -c * V - s * q / a, -c * q - a * s * V
            length += ell
            history.append((mu, ell))
        return (E - e) / (1 + b), length, negative, history, d

    sides = [side(t, k, b) for t, k, b in zip(z[2:], counts, (b0, b1))]
    mid = side(angle, 0, 0.0)
    arcs = list(zip([z[2]] + [angle] * (num - 1), [angle] * (num - 1) + [z[3]]))
    if check:
        assert angle > 0 and all(x + y > 0 for x, y in arcs)
        assert max(z[2:]) <= angle + 1e-8
    weights = [sides[0], sides[1]] + 2 * (num - 1) * [mid]
    A = sum(mu for item in weights for mu, _ in item[3])
    B = sum(item[2] for item in weights)
    length = sum(item[1] for item in weights)
    return np.r_[length - 1, B / A - rho, sides[0][0], sides[1][0]], (
        T,
        M,
        eta,
        A,
        arcs,
        sides,
        mid,
        angle,
    )


def advance(data, rho, state, ceiling=None):
    counts, start = state
    for _ in range(data[-1] + 3):

        def fn(z, counts=counts):
            try:
                return evaluate(data, rho, counts, z, ceiling)[0]
            except (ValueError, ZeroDivisionError, OverflowError):
                return np.full(4, 1e2)

        result = root(fn, start, tol=1e-11)
        z = result.x
        if 1e-12 < max(abs(fn(z))) < 1e-5:
            z = root(fn, z, method="lm", tol=1e-13).x
        assert max(abs(fn(z))) < 2e-10, (rho, counts, start, z, fn(z))
        vals = evaluate(data, rho, counts, z, ceiling)[1]
        angle = vals[-1]
        num = len(vals[-4])
        k = list(counts)
        start = z.copy()
        for i, t in enumerate(z[2:]):
            if k[i] > 0 and t > angle + 1e-9:
                k[i] -= 1
                start[i + 2] = -angle
            elif num > 1 and t <= -angle:
                k[i] += 1
                start[i + 2] = angle
        if counts == tuple(k):
            return (counts, z), evaluate(data, rho, counts, z, ceiling, True)[1]
        counts = tuple(k)
    raise ArithmeticError("Count change failed")


def transfer(data, sol):
    a, b0, b1, n = data
    T, _, eta, A, arcs, sides, mid, _ = sol
    lam = np.array([1.0, T])
    f = np.ones(2)
    g = f * b0
    zero = 0

    # Between positive sites the upper solution has at most one
    # zero. Check alternating signs at the sites as we go.
    def free(d):
        nonlocal f, g
        c, s = cosh(a * d), sinh(a * d)
        f, g = c * f + s * g / a, c * g + a * s * f

    def atom(mu):
        nonlocal g, zero
        assert f[0] > 0 and (-1) ** zero * f[1] > 0
        zero += 1
        g = g - lam * mu * f

    def ode(t, state):
        D = 1 - (T - 1) * sinh(t) ** 2
        speed = a * sqrt(1 + eta / D)
        W = -a * a * eta / D**2
        return np.r_[state[2:], (a * a - lam * W) * state[:2]] / speed

    for mu, d in reversed(sides[0][3]):
        free(d)
        atom(mu)
    for i, (x, y) in enumerate(arcs):
        if i:
            atom(2 * mid[3][0][0])
        free(mid[4] if i else sides[0][4])
        out = solve_ivp(
            ode, (-x, y), np.r_[f, g], method="DOP853", rtol=8e-14, atol=2e-15
        )
        assert out.success
        f, g = np.split(out.y[:, -1], 2)
        free(sides[1][4] if i == len(arcs) - 1 else mid[4])
    for mu, d in sides[1][3]:
        atom(mu)
        free(d)
    assert zero == n and A > 0
    return max(abs(g + b1 * f) / (1 + abs(f)))


def upper_level(data, rho):
    """Find the least ratio among minimizers of the upper level."""
    a, b0, b1, n = data
    ends = np.array([b0, b1])
    distances = np.array([atanh(a / b) / a if b > a else np.inf for b in ends])
    L = brentq(
        lambda x: 2 * (n - 1) * x + sum(np.maximum(0.0, x - distances)) - 1, 0.0, 1.0
    )
    C = a / tanh(a * L)
    D = np.r_[C + min(C, b0), np.full(n - 2, 2 * C), C + min(C, b1)]
    K = sum(D)
    off = 1 / D[1:-1]
    R = np.diag(1 / D[:-1] + 1 / D[1:]) + np.diag(off, 1) + np.diag(off, -1)
    mat = (C * C - a * a) * R / (2 * C)
    top = 1 / (1 - max(np.linalg.eigvalsh(mat)))

    def allocation(t):
        J = 2 * C * (mat * t / (t - 1) - np.eye(n - 1))
        # The contact set is an interval. At each free coordinate
        # the second difference is nonpositive by the equation.
        for span in reversed(range(1, n)):
            for start in range(n - span):
                interior = np.ones(n - 1, dtype=bool)
                interior[start : start + span] = False
                v = np.ones(n - 1)
                if any(interior):
                    minor = J[np.ix_(interior, interior)]
                    rhs = J[np.ix_(interior, ~interior)].sum(axis=1)
                    try:
                        v[interior] = np.linalg.solve(minor, -rhs)
                    except np.linalg.LinAlgError:
                        continue
                if min(v) <= 0 or max(v) > 1 + 1e-10:
                    continue
                m = J @ v
                if min(m) < -1e-9:
                    continue
                assert max(abs(m * interior)) < 1e-8
                return m, J
        raise ArithmeticError("No feasible allocation")

    t = brentq(lambda t: t * sum(allocation(t)[0]) - rho * K, 1.000001, top)
    m, J = allocation(t)
    assert min(np.linalg.eigvalsh(np.diag(m) - J)) > -1e-9
    assert abs(t * sum(m) - rho * K) < 1e-8
    return t, K


def neumann(data, rho, target):
    # In a short Neumann cell the range of ceilings can be tiny.
    # Use the reflection symmetry to bracket the length and mass
    # equations separately so the two parameters stay in range.
    a, _, _, n = data

    def length_solve(m):
        def z(eta):
            x = end(a, 0.0, target, m, eta).theta
            return np.array([0.0, log(eta), x, x])

        def F(eta):
            side = end(a, 0.0, target, m, eta)

            def dx(t):
                D = 1 - (target - 1) * sinh(t) ** 2
                return sqrt(D / (D + eta)) / a

            return 2 * (n - 1) * (side.d + quad(dx, 0, side.theta)[0]) - 1

        lo = (target - 1) * (1 + m)
        hi = lo * 2
        while F(hi) > 0:
            hi *= 2
        eta = brentq(F, lo, hi, xtol=3e-14)
        return z(eta)

    # The mass residual is evaluated directly to include the
    # limiting case M = -rho.
    def residual(s):
        m = s - rho
        z = length_solve(m)
        eta, angle = exp(z[1]), z[2]
        side = end(a, 0.0, target, m, eta)

        def mass(t):
            D = 1 - (target - 1) * sinh(t) ** 2
            return a * eta / (D * sqrt(D * (D + eta)))

        return quad(mass, 0, angle)[0] / side.A - rho

    hi = 0.2
    while residual(hi) < 0:
        hi *= 2
    m = brentq(residual, 0.0, hi, xtol=1e-11)
    z = length_solve(m - rho)
    z[0] = log(m)
    f, v = evaluate(data, rho, (0, 0), z, target, check=True)
    assert max(abs(f)) < 1e-9
    return v


def cap_test(data, rho, state, sol):
    counts, seed = state
    T, _, _, A = sol[:4]
    right, K = upper_level(data, rho)
    assert T < right
    target = T + min(0.01 * (right - T), 1e-4 * (T - 1))
    if data[1] == data[2] == 0:
        v = neumann(data, rho, target)
        assert v[1] > -rho and v[3] < A and K < target * v[3] < T * A
        return transfer(data, v)
    for offset in (0.02, 0.2, 0.5, 0.01, 0.05, 0.1, 0.15, 0.03, 0.025, 0.005):
        start = seed.copy()
        start[0] = log(offset)
        start[1] += log(1 + offset / (1 - rho))
        try:
            _, v = advance(data, rho, (counts, start), target)
        except (AssertionError, ValueError, ArithmeticError):
            continue
        assert v[1] > -rho and v[3] < A and K < target * v[3] < T * A
        return transfer(data, v)
    raise ArithmeticError((data, rho, target))


def coordinates(data, rho, sol):
    a = data[0]
    T, _, eta, _, arcs, sides, mid, _ = sol

    def dx(t):
        D = 1 - (T - 1) * sinh(t) ** 2
        return sqrt(D / (D + eta)) / a

    sites = []
    negative = []
    pos = 0.0
    for _, d in reversed(sides[0][3]):
        pos += d
        sites.append(pos)
    for i, (x, y) in enumerate(arcs):
        if i:
            sites.append(pos)
        pos += mid[4] if i else sides[0][4]
        left = pos
        pos += quad(dx, -x, y)[0]
        negative.append((left, pos))
        pos += sides[1][4] if i == len(arcs) - 1 else mid[4]
    for _, d in sides[1][3]:
        sites.append(pos)
        pos += d
    assert len(sites) == data[3] and abs(pos - 1) < 1e-8
    print(
        f"Figure {rho:.2f} {T:.4f}",
        ",".join(f"{x:.6f}" for x in sites),
        ",".join(f"{x:.6f}/{y:.6f}" for x, y in negative),
        flush=True,
    )


def test(data):
    state = initial(data)
    errors = []
    cap = []
    observed = []
    T0 = 1 + exp(state[1][0])
    for rho in np.arange(0.005, 0.91, 0.005):
        state, sol = advance(data, rho, state)
        T = sol[0]
        assert T < T0
        T0 = T
        if data[3] == 6 and round(rho * 100, 4) in (5, 10, 30, 50, 65, 90):
            coordinates(data, rho, sol)
        if not observed or state[0] != observed[-1]:
            observed.append(state[0])
            errors.append(transfer(data, sol))
        if abs(rho * 10 - round(rho * 10)) < 1e-5:
            errors.append(transfer(data, sol))
        if abs(5 * rho - round(5 * rho)) < 1e-5:
            cap.append(cap_test(data, rho, state, sol))
    print(
        data,
        observed,
        len(errors),
        "ratio checks, largest residual",
        max(errors),
        flush=True,
    )
    print(len(cap), "ceiling checks, largest residual", max(cap))
    return max(errors + cap)


def main():
    errors = []
    for data in (
        (0.5, 0.6, 0.8, 6),
        (0.5, 0.0, 2.0, 5),
        (0.5, 0.8, 0.8, 5),
        (2.0, 3.0, 0.4, 4),
        (0.5, 0.0, 25.0, 4),
        (0.5, 0.0, 0.0, 5),
    ):
        errors.append(test(data))
    assert max(errors) < 1e-8


if __name__ == "__main__":
    main()
