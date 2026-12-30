"""Size of the improvement over midpoint atoms at upper levels.

Fit the positions of equal mass fractions on the half interval.
Recompute the two eigenvalues with extra digits by power series of
the transfer equation. The same leading gain is available from a
uniform trial computed by a piecewise constant transfer. These
comparisons are numerical, including the initial fits to positions.
"""

from mpmath import mp
from upper_entry import Cell


def fit_position(solution):
    # Use an odd polynomial in the mass fraction on the right.
    t = [mp.sin(mp.pi * (j + 1) / 10) for j in range(5)]
    A = mp.matrix([[v ** (2 * k + 1) for k in range(5)] for v in t])
    b = mp.matrix([mp.mpf(float(solution(float(v))[0].real)) for v in t])
    return list(mp.lu_solve(A, b))


def slope(h, rho, lam, coeff, odd):
    """Log derivative at 1. Interior propagation in the mass coordinate."""
    d = sum(coeff)
    if len(coeff) == 1:
        w = mp.sqrt(h * h * d * d + lam * rho * d)
        C = mp.cosh(w)
        S = mp.sinh(w) / w
        u, p = (d * S, C) if odd else (C, (h * h * d + lam * rho) * S)
    else:
        speeds = [(2 * k + 1) * v for k, v in enumerate(coeff)]
        U = [mp.mpf(int(not odd))]
        V = [mp.mpf(int(odd))]
        for j in range(48):
            points = range(min(j // 2 + 1, len(speeds)))
            x = sum(speeds[k] * V[j - 2 * k] for k in points)
            y = sum(speeds[k] * U[j - 2 * k] for k in points)
            U.append(x / (j + 1))
            V.append((h * h * y + lam * rho * U[j]) / (j + 1))
        assert max(map(abs, U[-9:] + V[-9:])) < mp.mpf("1e-32")
        u, p = sum(U), sum(V)
    T = mp.tanh(h * (1 - d)) / h
    return (p + h * h * u * T) / (u + p * T)


def compare(n, ratio, critical, denominator):
    theta = [mp.pi / n if n % 2 == 0 else 0, mp.pi * (n - 1) / n]
    C, D = map(mp.cos, theta)
    q = int(ratio)
    if critical:
        R = ((1 + C) / (1 + D)) ** (mp.one / (2 - q))
        h = mp.acosh((R * C - D) / (R - 1)) / 2
    else:
        h = mp.mpf("1.1") if n % 2 else mp.mpf(".30" if ratio else ".75")
    rho = mp.one / denominator
    t, u = [h * (mp.cosh(2 * h) - c) / mp.sinh(2 * h) for c in (C, D)]
    b, c = [mp.cos(v / 2) ** 2 / mp.cosh(h) ** 2 for v in theta]
    L = 2 * h * (u**2 - (u / t) ** q * t**2) / mp.sinh(2 * h)
    H = u**2 * c - (u / t) ** q * t**2 * b
    K = (5 - q) * u**2 * c * (b - c)
    if critical:
        assert abs(H) < mp.mpf("1e-40")
    else:
        assert H < 0
    z = rho * mp.tanh(h) / h

    def atom(level, b0):
        B = 1 - rho * b0 - z * level
        return 2 * level / (B + mp.sqrt(B**2 + 4 * z * level))

    point = [atom(t, b), atom(u, c)]
    spectral, width, profile = Cell(n, float(2 * n * h), ratio).solve(float(rho))
    coeff = fit_position(profile)
    leading = -rho * H / L if not critical else rho * rho * K / L

    def levels(cc):
        def wave(j):
            f = mp.cos(theta[j] / 2) ** 2

            def equation(v):
                return (
                    f * slope(h, rho, v, cc, False)
                    + (1 - f) * slope(h, rho, v, cc, True)
                    - v
                )

            return mp.findroot(equation, (point[j], point[j] + rho))

        return [wave(j) for j in (0, 1)]

    def objective(x):
        return x[1] / x[0] if ratio else x[1] - x[0]

    interval = levels(coeff)
    trial = levels([leading])
    assert max(abs(float(interval[j]) - spectral[j]) for j in (0, 1)) < 1e-11
    assert abs(width - float(sum(coeff))) < 1e-12
    prediction = rho * leading**2 * L / (3 * t**q)
    gains = [(objective(point) - objective(x)) / prediction for x in (interval, trial)]
    assert 0 < gains[1] <= gains[0] + mp.mpf("1e-15")
    return gains


def main():
    worst = mp.mpf(0)
    for n, ratio in [(3, False), (3, True), (4, False), (4, True)]:
        for critical in (False, True):
            if n == 4 and ratio and critical:
                continue
            large = compare(n, ratio, critical, 2048)
            small = compare(n, ratio, critical, 4096)
            errors = [abs(2 * s - u - 1) for s, u in zip(small, large)]
            print(
                "n",
                n,
                "ratio",
                ratio,
                "order",
                5 if critical else 3,
                "gains / prediction",
                mp.nstr(small, 10),
                "errors",
                mp.nstr(errors, 4),
            )
            worst = max(worst, *errors)
    assert worst < mp.mpf("2e-4")


if __name__ == "__main__":
    with mp.workdps(50):
        main()
