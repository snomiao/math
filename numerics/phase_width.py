"""Measure the symmetry-breaking interval from Fourier solutions.

Fix the cosine w of the relative phase. Both parity classes of a real
Fourier basis are used and the two higher levels are kept equal by a
full symmetric matrix multiplier. Differentiating the optimized value
in w allows a test of the narrow interval without subtracting two
eigenvalues at eighth order.
"""

import numpy as np
from scipy.optimize import brentq, root

pstar = (58 + 5 * np.sqrt(105.0)) / 86
z0 = 4 * np.sqrt(105) / (35 - np.sqrt(105))
D0 = (z0 + 4) ** 2 * 16 / 105
tau0 = 2.3102602713021234
A = 6.02374011860956
B = 1.69789275476014
K = A + B


def solve(rho, tau, w, nu, modes=16, points=144, coef=14):
    p = pstar + nu * rho * rho

    def Ddiff(z):
        return z**2 * 8 / 9 - (z + 4) ** 2 * 8 / 105

    z = brentq(lambda z: Ddiff(z) - tau * D0 * rho**2, 0.9 * z0, 1.3 * z0, xtol=2e-15)
    L = z + 4
    c = w
    s = np.sqrt(1 - c * c)
    trig = 2 * np.pi * (np.arange(points) + 0.5)[:, None] / points * np.arange(1, modes + 1)
    fourier = np.sqrt(2) * np.stack((np.cos(trig), np.sin(trig)), axis=2).reshape(points, -1)
    phi = np.c_[np.ones(points), fourier] / np.sqrt(
        z + np.r_[0, np.repeat(np.arange(1, modes + 1) ** 2, 2)]
    )
    # Remove two angular directions and constrain harmonic 3 to the specified line.
    deriv = -s * fourier[:, 4] - c * fourier[:, 5]
    U = fourier[:, [0, 2, 3, 4] + list(range(6, 2 * coef))].copy()
    U[:, 3] = c * fourier[:, 4] - s * fourier[:, 5]

    def calc(v, detail=False):
        x = v[:-3]
        lam, t, u = v[-3:]
        V = 1 + rho * (U @ x)
        mu, basis = np.linalg.eigh((phi.T * V) @ phi / points)
        ground = 1 / mu[-1]
        lower = phi @ basis[:, -1]
        H = basis[:, [-4, -5]]
        ev = 1 / mu[[-4, -5]]
        # Align an orthonormal basis of the moving plane to the old
        # real frame by the polar factor. At a double level the terms
        # arising from differentiation of the rotation cancel.
        P, _, Q = np.linalg.svd(H[[3, 4], :])
        rot = (P @ Q).T
        level = (rot.T * ev) @ rot
        high = phi @ ((H * ev) @ rot)
        mixing = np.eye(2) / 2 + rho * np.array([[t, u], [u, -t]])
        gradient = (ground * lower) ** 2 - np.sum(high * (high @ mixing), axis=1)
        cost = 2 * np.mean(np.expm1(p * np.log(V)) - p * (V - 1)) / (p * (p - 1))
        normgrad = 2 * np.expm1((p - 1) * np.log(V)) / (p - 1)
        g = gradient / D0 - lam * normgrad
        response = U.T @ g / (2 * rho * points)
        diff = np.array([level[0, 0] - level[1, 1], 2 * level[1, 0]]) / (rho * L)
        if detail:
            y = x[0] ** 2 / (x[0] ** 2 + x[3] ** 2)
            dw = -x[3] * (deriv @ g) / points / (s * rho**3)
            return y, dw, lam, np.linalg.det(mixing), V.min()
        return np.r_[response, cost / rho**2 - 1, diff]

    seed = np.zeros(U.shape[1] + 3)
    t = (tau + B) / K
    seed[0] = np.sqrt(t)
    seed[3] = np.sqrt(1 - t)
    seed[-3] = 1

    def jac(x):
        step = 0.00002
        return np.column_stack(
            [(calc(x + i) - calc(x - i)) / (2 * step) for i in step * np.eye(len(x))]
        )

    res = root(calc, seed, jac=jac, options={"xtol": 1e-10, "factor": 0.02, "maxfev": 200})
    err = max(abs(calc(res.x)))
    detail = calc(res.x, True)
    assert res.x[0] > 0 and res.x[3] > 0
    assert detail[2] > 0 and detail[3] > 0 and detail[4] > 0
    return err, detail[0], detail[1]


def check(rho, background):
    """Solve for the stationary phase at three cosines."""
    errors = []

    def gradient(t, w, refined=False):
        if background:
            tau = tau0 + t * rho * rho
            nu = 0.0
        else:
            tau = 0.0
            nu = -2.76206339032561 + t * rho * rho
        grid = (21, 192, 18) if refined else (16, 144, 14)
        e, share, derivative = solve(rho, tau, w, nu, *grid)
        errors.append(e)
        assert abs(share - (tau + B) / K) < 0.01
        return derivative / rho**4

    def stationary(w):
        def f(t):
            return gradient(t, w)

        return brentq(f, 4, 20, xtol=0.0005)

    a, center, b = [stationary(w) for w in [0.75, 0.0, -0.75]]
    assert a < center < b if background else b < center < a
    width = abs(a - b) / 0.75
    target = 3.14739210488469 if background else 1.32134158226031
    assert abs(width - target) < 75 * rho**2
    for w in [-0.75, 0.75]:
        lo = gradient(center, w)
        hi = gradient(center, w, True)
        assert lo * w < 0 and hi * w < 0 and abs(lo - hi) < 0.005
    assert max(errors) < 1e-8
    print(
        "background" if background else "exponent",
        rho,
        f"center correction {center:.5f}, normalized width {width:.5f}, residual {max(errors):.3g}",
    )


if __name__ == "__main__":
    for varying in [True, False]:
        for step in [0.045, 0.03, 0.0225]:
            check(step, varying)
