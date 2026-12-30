"""Numerical half-line solutions for finite norm exponents.

The independent variable is x=log(X) with t=X^3. Write the profile
as X^m psi and its t derivative as X^(-2/e) P. A bounded amplitude and
a rescaled flux are the two dependent variables. The two sides of the
unknown peak are solved together on a common computational interval.
"""
from math import exp, log

import numpy as np
from scipy.integrate import solve_bvp
from scipy.special import roots_legendre


def solve(e, L, T, tol):
    m = 3-2/e
    gamma = 1/m
    base = ((3/m)*(e-1)**(-1/e))**(m/3)
    c = base**(-gamma)
    last = log(T)/3

    def scale(x):
        a = np.exp(4*x)
        return c+a, a/(c+a)

    def slope(z):
        return np.sign(z)*(np.abs(z)/e)**(1/(e-1))

    def system(x, state):
        # Y = f^m psi, Z = e f^(m(e-1)) |P|^(e-2) P.
        y, z = state
        y = np.maximum(y, .1)  # protect Newton trials, checked inactive below
        f, h = scale(x)
        return np.array([3*slope(z)+m*(4*h-1)*y,
                         (2-2/e+4*m*(e-1)*h)*z
                         -6*gamma*f**(3*e)*y**(-2*gamma-1)*(1-h*y**gamma)])

    # Truncate using the two asymptotic powers.
    start_y = (scale(-L)[0]/c)**m
    end_y = scale(last)[1]**(-m)

    def halves(r, peak):
        return peak+(-L-peak)*r**4, peak+(last-peak)*r**4

    def collocation(r, state, params):
        h = params[0]
        left, right = halves(r, h)
        return np.vstack((system(left, state[:2])*(-L-h),
                          system(right, state[2:])*(last-h)))*(4*r**3)

    def conditions(a, b, params):
        return np.array([a[0]-a[2], a[1], a[3], b[0]-start_y, b[2]-end_y])

    def initial(t):
        f, _ = scale(t)
        y = (f/(c**3+np.exp(12*t))**(1/3))**m
        p = m*(1-4*np.exp(12*t)/(c**3+np.exp(12*t)))*y/3
        return np.array([y, e*np.sign(p)*np.abs(p)**(e-1)])

    h = log(c/3**(1/3))/4
    grid = np.linspace(0, 1, 201)
    y = np.vstack([initial(x) for x in halves(grid, h)])
    sol = solve_bvp(collocation, conditions, grid, y, p=np.array([h]),
                    tol=tol, max_nodes=10000)
    if not sol.success:
        raise ArithmeticError((e, sol.message))
    h = sol.p[0]
    assert -L < h < last and max(sol.rms_residuals) <= tol
    assert np.min(sol.y[[0, 2]]) > .2
    assert min(sol.y[1]) > -1e-8 and max(sol.y[3]) < 1e-8
    # Independent panel integration. Include the analytic completion
    # by the two powers at the left and right truncation points.
    a, b = roots_legendre(10)
    mesh = sol.x
    step = np.diff(mesh)[:, None]
    r = (mesh[:-1, None]+((a+1)/2)*step).ravel()
    x = np.hstack(halves(r, h))
    w = (step*(b/2)).ravel()*4*r**3
    w = np.r_[w*(L+h), w*(last-h)]*np.exp(x)
    f, _ = scale(x)
    y, z = np.hstack(np.split(sol.sol(r), 2))
    assert min(y) > .2
    psi, p = y*f**-m, slope(z)*f**-m
    D = (3*w@(np.abs(p)**e)+3*exp(-L)*(m*base/3)**e
         +m**e/(4*e-3)*T**(3-4*e))
    S = 3*w@((psi**-gamma-np.exp(4*x))**2)
    S += 3*(c*c*exp(-L)-2*c*exp(-5*L)/5+exp(-9*L)/9)
    xi = 4/3-1/e
    return D**(1/e)*S**xi/m, S/(e*xi*D)-1, exp(3*h)


def verify():
    for e in [1.2, 4/3, 1.5, 2., 3., 4., 5., 6., 8.]:
        end = 3.6 if e <= 2 else 4. if e <= 4 else 5. if e <= 6 else 6.
        values = [solve(e, 10+2*k, exp((end-.32*(1-k))/e), 4e-6/(k+1))
                  for k in [0, 1]]
        (v0, err0, t0), (v, err, t) = values
        print(f"p={e:.6g} constant {v:.10f} peak {t:.8f} "
              f"change {abs(v-v0):.2g} balance {abs(err):.2g}")
        assert abs(v/v0-1) < 2e-7 and abs(t/t0-1) < 5e-6
        assert abs(err0) < 1e-6 and abs(err) < 1e-7


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    verify()
