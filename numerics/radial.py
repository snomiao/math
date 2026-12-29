"""Check the L² quadratures with an independent nonlinear initial-value solve."""

from math import pi, sqrt

import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq


def candidate(a, q, n, lower):
    """Return A, B, Wronskian, mean and norm for fixed squared minimum l.

    For p=2, z F(z) = (z-l)(1-z)(omega^2/l+B z/2). We solve for
    h=B l/(2 omega^2) from the angle, then obtain the scale from time.
    """
    def integral(h, f):
        def integrand(x):
            z = lower+(1-lower)*np.sin(x)**2
            return f(z)/np.sqrt(1+h*z)
        return quad(integrand, 0., pi/2, epsabs=2e-12, epsrel=2e-12)[0]

    def remaining(h):
        return 2*sqrt(lower)*integral(h, lambda z: 1/z) - q*pi/n

    left, right = (-1+1e-4, 0.) if n < q else (0., 1e4)
    h = brentq(remaining, left, right, xtol=5e-15)
    total = integral(h, lambda z: 1.)
    omega = 2*n*sqrt(lower)*total
    b = 2*h*omega**2/lower
    a0 = a*a+omega**2/lower-b*(1+lower)/2
    mean = integral(h, lambda z: a0+b*z)/total
    norm = sqrt(integral(h, lambda z: (a0+b*z)**2)/total)
    assert b*(a*a+(q*pi)**2-mean) > 0
    assert norm > abs(mean)
    return a0, b, omega, mean, norm


def evolve(a, q, n, lower):
    a0, b, omega, mean, norm = candidate(a, q, n, lower)

    def rhs(_, y):
        u, v, du, dv = y[:4]
        z = u*u+v*v
        w = a0+b*z
        return du, dv, (a*a-w)*u, (a*a-w)*v, (u*dv-v*du)/z, w, w*w

    start = np.array([sqrt(lower), 0., 0., omega/sqrt(lower)])
    sol = solve_ivp(rhs, (0., 1.), np.r_[start, 0., 0., 0.], method="DOP853",
                    rtol=1e-12, atol=1e-13, max_step=1/(60*q))
    assert sol.success
    end = sol.y[:, -1]
    residuals = np.r_[(end[:4]-(-1)**q*start)/(1+abs(start)), end[4]-q*pi,
                      (end[5]-mean)/(1+abs(mean)), np.sqrt(end[6])/norm-1]
    # Check the two independent columns throughout the entire integration.
    u, v, du, dv = sol.y[:4]
    defect = np.max(np.abs((u*dv-v*du)/omega-1))
    return max(defect, np.max(abs(residuals)))


if __name__ == "__main__":
    tests = [evolve(.5, q, n, l) for q in range(1, 7)
             for n in (q-1, q+1) if n > 0 for l in (.4, .75, .93)]
    print(f"L2 radial candidates   {len(tests)} tests, max residual {max(tests):.3g}")
    assert max(tests) < 1e-7
