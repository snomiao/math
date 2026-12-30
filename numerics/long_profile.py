"""Critical finite trials. Compute levels on the peak in angle coordinates.

Use the limiting mode only to define a trial weight. The ground
level comes from a fresh solve. For the exponentially small difference
of levels, keep the first exponential term from the two angular boundary
equations and divide by the computed derivative of the upper residual.
This is a floating point diagnostic, independent of the interval proof.
"""

from math import atan, cos, exp, expm1, log, pi, sin, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq

K = sqrt(0.5)
DATA = [
    # ell, R, limiting energy, coefficient, initial c
    (
        0.0,
        2.1450293971110256,
        0.5362573492777564,
        2.275147248812547,
        0.5362573492777564,
    ),
    (
        0.25,
        1.9948528807343267,
        0.712489993852137,
        2.418187011797577,
        0.4752052922425608,
    ),
    (1.0, 1.6843604159637097, 1.040100752783042, 2.661947262910377, 0.362283047029848),
    (4.0, 1.1760068052027946, 0.805943103967937, 1.971338054812949, 0.213314023458289),
]


def profile(data):
    ell, R, lam, _, c = data

    # Integrate from the free zero with the prescribed slope.
    def rhs(x, y):
        f, v = y[:2]
        lf = 2 * log(abs(f)) if f else 0.0
        return v, -f * (lam + ell * lf), v * v, f * f, f * f * lf

    sol = solve_ivp(
        rhs,
        (0.0, R),
        [0.0, K, 0.0, 0.0, 0.0],
        method="DOP853",
        dense_output=True,
        rtol=3e-13,
        atol=5e-15,
    )
    a, v, E, N, S = sol.y[:, -1]
    err = max(
        abs(v),
        abs(E - ell * S - lam),
        abs(2 * E - ell - K * K * R),
        abs(N - 1),
        abs(a - K / sqrt(c)),
    )
    assert sol.success and err < 1e-10 and min(sol.y[0]) >= 0
    print(f"ell={ell}, mode identities error {err:.2g}")
    return lambda t: sol.sol(t)[0]


def trial(data, f, L, tol=2e-11, report=False):
    ell, R, lam, limit, _ = data
    ip = ell / L**2
    pconj = 1 / (1 - ip)
    m = L**3
    H = exp(pconj * log(2 * m))
    d = m / H
    V = exp(-ip * log(L))
    k = sqrt(1 - d / V)
    J = quad(lambda t: f(t) ** (2 * pconj), 0, R, epsabs=1.0e-12, epsrel=1.0e-12)[0]
    c = log(1 - 0.75 ** (1 / ip)) if ip else 0.0

    def logshape(t):
        if not ip or t == 0.0:
            return 0.0
        return ip * (c + 2 * pconj * log(f(t)) - log(J))

    P = (
        L
        * V
        * quad(lambda t: exp(logshape(t)), 0, R, epsabs=1.0e-11, epsrel=1.0e-11)[0]
    )
    B = H - L * R
    b = (m - P) / B
    assert B > 1.0e3 and 0 < b and b * exp(ip * log(H)) < 0.75

    def eq(x, final=False):
        A = (1 + x / L**2) / V
        chi = sqrt(1 - b * A)

        def rhs(z, y):
            theta, slope = y
            ls = logshape(R * (1 - z) ** 2)
            h = exp(ls)
            pot = L * L * expm1(ls) + x * h
            cs, sn = cos(theta), sin(theta)
            a = 2 * R * (1 - z)
            return a * (sn * sn + pot * cs * cs), a * (
                2 * (1 - pot) * cs * sn * slope + h * cs * cs
            )

        sol = solve_ivp(
            rhs, (0.0, 1.0), [0.0, 0.0], rtol=tol, atol=0.03 * tol, method="DOP853"
        )
        assert sol.success
        theta, sl = sol.y[:, -1]
        residual = theta - atan(L * chi)
        if not final:
            return residual
        assert abs(residual) < 1.0e-9 and max(sol.y[0]) < pi / 2 and sl > 0
        assert chi * B > 1000.0
        deriv = sl + b / (2 * L * chi * V * (1 + (L * chi) ** 2))
        delta = 4 * L * chi / ((1 + (L * chi) ** 2) * deriv * V * L**2)
        # H*(A*b-d/V) using the peak mass and a scaled spectral shift.
        shift = L * x / V + A * (d * L * R - P) / (1 - L * R / H)
        value = (log(delta) + 2 * (chi * L * R + shift / (k + chi))) / L
        return value, A, k, deriv, delta

    z = brentq(eq, lam - 0.4, lam + 0.4, xtol=3e-13)
    val, _, _, deriv, delta = eq(z, True)
    if report:
        print(
            f"L={L}, level shift {z:.8f}, scaled log gap {val:.9f}, limit {limit:.9f}, difference {val - limit:.4g}"
        )
    return np.array([z, val, deriv, delta])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    for data in DATA:
        f = profile(data)
        prev = np.inf
        for L in (64, 256, 1024, 4096, 16384):
            v = trial(data, f, L, report=True)
            u = trial(data, f, L, 7e-13)
            assert max(abs(v - u)) < 1.0e-8
            err = max(abs(v[:2] - data[2:4]))
            assert err < 0.37 * prev
            prev = err
            rem = L * (v[1] - data[3]) + 3 * log(L)
            slope = L * (v[0] - data[2])
            print(f"log prefactor {rem:.8f}, corrected level {slope:.8f}")
        assert prev < 0.0018
        assert abs(rem - (log(4 * K) - 1)) < 0.002 and abs(slope + K) < 0.0002
