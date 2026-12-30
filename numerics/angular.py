"""Antiperiodic reflection with a prescribed ground angle.

Solve a stationary system at two exponents. Check the angular inequality
on each profile and the first and target levels on the full domain.
These numerical tests do not certify minimization over the first level.
"""

from math import pi

import numpy as np
from scipy.integrate import solve_bvp
from scipy.linalg import eigvalsh

from half import solve_profile


def shoot(a, q, mu, ratio, exponent=1):
    # Use a rescaled interval of length 1/2 and increase the ground angle.
    def ode(x, z, c):
        alpha, beta, gamma, eta = c
        u, du, y, dy = z[:4]
        t = beta / alpha
        w0 = t * y**2 - u**2 - gamma
        w = w0 * np.abs(w0) ** (power - 1)
        return np.vstack(
            (
                du,
                (d * d - alpha * w) * u + eta**2 / u**3,
                dy,
                (d * d - beta * w) * y,
                w,
                w * w0,
                w * (u * u - (t if ratio else 1.0) * y * y),
                eta / u**2,
            )
        )

    def bc(l, r, c):
        return np.r_[
            l[1], l[2], l[4:], r[1], r[3], r[4] - 0.5 * mean, r[5] - 0.5, r[6], r[7] - phi
        ]

    d = a / q
    mean = max(mu, 0.3)
    sol = solve_profile(max(0.45, d), mean, ratio, 1e-6)
    x = np.linspace(0, 0.5, 181)
    z = np.vstack((sol.sol(x), np.zeros_like(x)))
    par = np.r_[sol.p, 0.0]
    # Rotate from the Neumann half-cell, then change exponent and mean.
    steps = [(1.0, f, mean) for f in (0.05, 0.15, 0.25, 0.5, 0.75, 1.0)]
    steps.extend((p, 1.0, mean) for p in np.arange(1.5, exponent + 0.01, 0.5))
    if ratio and mu < mean:
        steps.extend((exponent, 1.0, v) for v in np.geomspace(mean, mu, 12)[1:])
    elif mu < mean:
        steps.extend((exponent, 1.0, v) for v in np.linspace(mean, mu, 5)[1:])
    for power, f, mean in steps:
        phi = f * pi / (2 * q)
        final = f == 1 and power == exponent and mean == mu
        # At large background the residual is ill-conditioned near
        # the peak. Check the levels, integral and moments independently.
        sol = solve_bvp(
            ode,
            bc,
            x,
            z,
            p=par,
            tol=(5e-7 if d >= 5 else 1e-8) if final else 2e-6,
            max_nodes=25000,
        )
        if not sol.success:
            raise ValueError(
                (a, q, mean, ratio, power, f, sol.message, sol.rms_residuals.max())
            )
        if mean < 0.3 and len(sol.x) < 1500:
            x = sol.x
        z, par = sol.sol(x), sol.p
    return sol


def spectrum(a, q, density, degree):
    x = (np.arange(4096) + 0.5) / 4096
    frequency = pi * (2 * np.arange(q * degree) + 1)[:, None]
    basis = np.sqrt(2.0 / (frequency**2 + a * a))
    basis = np.vstack((basis * np.cos(frequency * x), basis * np.sin(frequency * x)))
    w = density(abs((q * x) % 1 - 0.5))
    values = eigvalsh((basis * w) @ basis.T / len(x))[::-1]
    return 1 / values[0 : q + 1]


def check(a, q, mean, ratio, power):
    sol = shoot(a, q, mean, ratio, power)
    x = (np.arange(5000) + 0.5) / 10000
    alpha, beta, gamma, eta = sol.p
    T = beta / alpha

    def density(x):
        u, _, y = sol.sol(x)[:3]
        return (T * y * y - u * u - gamma) ** power

    u, du, y, dy = sol.sol(x)[:4]
    w = density(x)
    k = eta / u**2
    lam = eta / sol.sol(0.5)[0] ** 2
    assert np.all((du >= 0) & (dy > 0) & (u > 0) & (y > 0))
    maximum = np.max(np.sqrt(du**2 + (k - lam) ** 2 * u**2) / dy)
    assert maximum < 1
    J = (
        dy**2
        - du**2
        - (a / q) ** 2 * (y**2 - u**2)
        - eta**2 / u**2
        + alpha * abs(w) ** (1 + 1 / power) / (power + 1)
    )
    mass_err = max(abs(w.mean() - mean), abs(np.mean(abs(w) ** (1 + 1 / power)) - 1))
    phase_err = abs(k.mean() - pi / q)
    pair_err = abs((w * (u**2 - (T if ratio else 1) * y**2)).mean())
    eigen = spectrum(a, q, density, 60 if a >= 15 else 36)
    ground, target = alpha * q * q, beta * q * q
    spec_err = np.max(abs(eigen[[0, 1, q - 1]] / [ground, ground, target] - 1))
    assert eigen[q - 2] < eigen[q - 1] < eigen[q]
    return [maximum, np.ptp(J), mass_err, phase_err, pair_err, spec_err]


def main():
    count = 0
    errors = np.zeros(6)
    for a, q in [(0.5, 3), (1.0, 5), (5.0, 3), (15.0, 3)]:
        for mean, ratio in [(0.0, False), (0.1, False), (0.1, True), (0.3, True), (0.9, True)]:
            for power in (1, 3):
                x = check(a, q, mean, ratio, power)
                count += 1
                print(a, q, mean, ratio, power, *[f"{v:.4g}" for v in x])
                errors = np.maximum(errors, x)
    print(
        count,
        "cells, worst angular slope, first integral, mass, phase, pairing and spectral errors",
        errors,
    )

    assert np.all(errors < [1, 2e-5, 5e-8, 5e-8, 5e-8, 5e-8])


if __name__ == "__main__":
    main()
