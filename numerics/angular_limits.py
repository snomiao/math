"""Independent quadrature of the transitions and of their two leading laws.

Work in the coordinate p=sqrt(T)*y.  Gauss quadrature and Newton
iterations use extra digits, with no interval claim for these runs.
"""

from itertools import pairwise

from mpmath import mp
from switches import CENTERS


def rule(n):
    x, w = mp.gauss_quadrature(n, "legendre")
    return [((1 + z) / 2, t / 2) for z, t in zip(x, w)]


def problem(phi, rho, quad):
    c = mp.cos(phi) ** 2

    def equations(s, nu, gamma, P, H, detail=False):
        T = 1 + s
        l = angle = B = mass = mp.mpf(0)
        for z, weight in quad:
            t = P * z
            D = 1 - s * t * t
            u2 = 1 + t * t
            arc = P * weight / mp.sqrt(u2 * (1 + gamma / D) + nu**2)
            dv = gamma * arc / D**2
            l += arc
            angle += arc / u2
            B += dv
            mass += dv * (1 + s * t * t / T)
        U = mp.sqrt(1 + P**2)
        speed = mp.sqrt(U**2 * (1 + gamma / (1 - s * P**2)) + nu**2)
        C = mp.cosh(H - l)
        S = mp.sinh(H - l)
        y = P * C + speed * S
        dy = P * S + speed * C
        r = U * C + P * speed * S / U
        dr = U * S + P * speed * C / U
        z = nu * S / U
        dz = nu * C / U
        W = r * r + z * z
        A = (r * dr + z * dz) / W
        phase = nu * angle + mp.atan(z / r)
        mu = 1 / (angle + S / (U * r)) if nu == 0 else nu / mp.tan(phase)
        # Eliminate the mismatch of the two masses and the target
        # equation from the last row.  This avoids a nearly singular
        # Newton iteration at small rho.
        K = mu * mp.sinh(2 * H) / (2 * W * mp.cos(phase) ** 2)
        J1 = (dy / y - A - mu / W) / (s * A)
        if detail:
            assert 0 < l < H and 0 < s * P * P < 1 and gamma > 0
            # At angle zero, S_H/C_H is the integral of 1/u^2.
            assert abs(s * A * (1 + rho) * mp.sinh(2 * H) / (2 * c) - 1) < mp.mpf(
                "1e-20"
            )
            M = y * y - W
            J = 1 + (1 + nu * nu + gamma) / T - nu * nu
            angular = mu / (A * (M + rho)) - 1
            length = mp.coth(2 * H) - J / (2 * A * (M + rho))
            return 2 * H, l, angular, length
        return (
            (B - rho * A) / rho,
            phase - phi,
            (dy / y - T * A) / s,
            A * (W - y * y / T) - mass,
            ((1 + B / A) * K + J1 - 1) / rho**2,
        )

    def solve(start):
        result = mp.matrix(start)
        for _ in range(14):
            residual = mp.matrix(equations(*result))
            if mp.norm(residual, mp.inf) < mp.mpf("1e-28"):
                break
            result -= mp.lu_solve(mp.jacobian(equations, result), residual)
        assert max(map(abs, equations(*result))) < mp.mpf("1e-21")
        return list(result), equations(*result, detail=True)

    return solve


def reference(q, rho):
    z = next(
        point
        for j, k, point in CENTERS
        if q == j and k.numerator == 1 and k.denominator == rho
    )
    s, nu, gamma, X, H = [mp.mpf(v) / 10**24 for v in z]
    return [s, nu, gamma, X / mp.sqrt(s), H]


def angular_tests(quad):
    worst = 0
    for q, den, _ in CENTERS:
        seed = reference(q, den.denominator)
        _, values = problem(mp.pi / (2 * q), 1 / mp.mpf(den.denominator), quad)(seed)
        worst = max(worst, abs(values[0] - 2 * seed[-1]))
    assert worst < mp.mpf("1e-19")
    print(
        "Independent integration at 12 switches, max absolute error", mp.nstr(worst, 4)
    )
    for den in [1, 2, 10]:
        rho = 1 / mp.mpf(den)
        start = [
            (81 * x - 49 * y) / 32 for x, y in zip(reference(9, den), reference(7, den))
        ]
        start[1] = mp.mpf(0)
        base, (limit, _, angle, length) = problem(mp.mpf(0), rho, quad)(start)
        coefficient = -(mp.pi**2) * angle / (4 * length)
        assert coefficient > 0
        errors = []
        for q in [31, 63, 127, 255]:
            phi = mp.pi / (2 * q)
            start = base[:]
            start[1] = mp.tan(phi)
            _, (switch, _, _, _) = problem(phi, rho, quad)(start)
            errors.append(abs((limit - switch) * q**2 / coefficient - 1))
        print(
            "rho",
            mp.nstr(rho, 3),
            "switch",
            mp.nstr(limit, 13),
            "shift coefficient",
            mp.nstr(coefficient, 12),
            "relative errors",
            mp.nstr(errors, 5),
        )
        assert errors[-1] < mp.mpf(".0002")
        assert all(3.9 < x / y < 4.3 for x, y in pairwise(errors))


def floor_tests(quad):
    for q in [3, 5, 9]:
        phi = mp.pi / (2 * q)
        c = mp.cos(phi) ** 2

        def scalar(d, c=c):
            return (
                mp.exp(4 * d) * (1 + 4 * d - 8 * d**2)
                - 1
                - 8 * (1 - c) * d * mp.exp(2 * d)
            )

        d = mp.findroot(scalar, 0.65)
        assert d > 0
        coefficient = 8 * d * mp.exp(2 * d)
        errors = []
        for j in range(4):
            rho = 1 / mp.mpf(1000 * 2**j)
            guess = mp.log(coefficient / rho)
            start = [
                4 * c * mp.exp(-guess),
                mp.tan(phi),
                rho / d,
                mp.sinh(d) / mp.sqrt(c),
                guess / 2,
            ]
            _, (switch, cut, _, _) = problem(phi, rho, quad)(start)
            errors.append((abs(switch - guess), abs(cut - d)))
        print(
            "q",
            q,
            "logarithm constant",
            mp.nstr(coefficient, 13),
            "errors",
            mp.nstr(errors, 4),
        )
        for j in range(2):
            assert all(1.95 < x[j] / y[j] < 2.05 for x, y in pairwise(errors))


if __name__ == "__main__":
    mp.dps = 45
    quadrature = rule(36)
    angular_tests(quadrature)
    floor_tests(quadrature)
