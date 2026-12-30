"""Two-mass lower envelopes for Neumann and periodic principal gaps.

Solve the free matching equation in the half cell, and independently
propagate the state using the computed signed density. Positive masses
are imposed as boundary jumps. The outer gap search is numerical.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import atanh, cosh, exp, log, sinh, sqrt, tanh

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, minimize_scalar
from scipy.special import roots_legendre


@lru_cache(maxsize=4)
def quadrature(order):
    x, w = roots_legendre(order)
    return (x+1)/2, w/2


@dataclass
class Cell:
    a: float
    q: int
    T: float
    cut: float
    eta: float
    length: float
    A: float
    B: float
    M: float
    ground: float
    upper: float


def atomic(a, q, rho):
    C = 1/tanh(a/(2*q))
    b = (1-rho)*C*C
    T = (b+np.hypot(b, 2*sqrt(rho)*C))/2
    return T, a*C/T


def cell(a, q, T, cut, order=112):
    assert 1 < T < 1/tanh(a/(2*q))**2 and 0 < cut < 1
    x, weights = quadrature(order)
    # v = tanh(t) resolves the thin end layer when the cut tends to one.
    r = atanh(cut)
    v = np.tanh(r*x)
    h = (1-v*v/T)/(1-v*v)
    dz = weights*r*(1-v*v)
    p = dz/(a*sqrt(T)*(1-v*v/T))
    end = (1-cut*cut/T)/(1-cut*cut)
    left = sqrt(T)*(1-cut**2)
    square = T**1.5-cut**2/sqrt(T)
    length = 1/(2*q)

    def data(s):
        eta = exp(s)
        k = sqrt(1+eta*end)
        linear = (T-1)*cut*(k+1/k)
        b = 2*left/(linear+np.hypot(linear, 2*sqrt(square*left)))
        dt = p/np.sqrt(1+eta*h)
        return dt, k, b

    def excess(s):
        dt, _, b = data(s)
        return dt.sum()+atanh(b)/a-length

    s = brentq(excess, -55., 85., xtol=5e-14)
    eta = exp(s)
    dt, k, b = data(s)
    slope = k*cut/sqrt(T)
    A = a*(slope+b)/(1+slope*b)
    B = a*a*eta*(dt@(h*h))
    u = 1/sqrt(1-cut*cut/T)
    c = 1/sqrt(1-b*b)
    U = u*c*(1+slope*b)
    Y = u*c*(cut/T+k*b/sqrt(T))
    M = T*Y*Y-U*U
    return Cell(a, q, T, cut, eta, dt.sum(), A, B, M, U, Y)


def at_slope(a, q, T, slope, order=112):
    """Find B'(A) by solving M=-slope."""
    def solve(v):
        return cell(a, q, T, v, order)
    v = brentq(lambda v: solve(v).M+slope, 1e-6, 1-2e-9, xtol=5e-14)
    return solve(v)


def tangent(a, q, rho, order=112):
    assert 0 < rho < 1
    T0, _ = atomic(a, q, rho)

    def fun(T):
        c = at_slope(a, q, T, rho, order)
        return c.B/c.A-rho

    T = brentq(fun, 1+(T0-1)*.2, T0, xtol=2e-12)
    return at_slope(a, q, T, rho, order)


def first_root(a, q, T, rho, order=112):
    def solve(v):
        return cell(a, q, T, v, order)
    right = at_slope(a, q, T, rho, order).cut if rho < 1 else 1-2e-9
    def excess(v):
        c = solve(v)
        return c.B-rho*c.A
    v = brentq(excess, 1e-6, right, xtol=5e-14)
    return solve(v)


def gap_search(a, q, mean, order=112):
    """Search the first-root branch. The theorem does not assume unimodality."""
    rho = (1-mean)/(1+mean)
    T1, A1 = atomic(a, q, rho)
    if mean > 0:
        T0 = tangent(a, q, rho, order).T
    else:
        from angles import Ends, threshold
        T0 = threshold(Ends(a, 0., 0., q+1), order=196)[0]

    def value(t):
        c = first_root(a, q, t, rho, order)
        return 4*q*(c.T-1)*c.A/(1+mean)

    nodes = T0+(T1-T0)*np.linspace(.001, .999, 21)
    scores = np.array([value(t) for t in nodes])
    locations = [i for i, g in enumerate(scores)
                 if (not i or g <= scores[i-1]) and
                 (i == len(nodes)-1 or g <= scores[i+1])]
    hits = []
    for i in locations:
        lo, hi = (nodes[i-1] if i else T0), (nodes[i+1] if i+1 < len(nodes) else T1)
        hit = minimize_scalar(value, method="bounded", bounds=(lo, hi),
                              options={"xatol": 2e-12})
        assert hit.success
        hits.append(hit)
    best = min(hits, key=lambda m: m.fun)
    assert best.fun < 4*q*(T1-1)*A1/(1+mean)
    return T0, first_root(a, q, best.x, rho, order), best.fun


def shooting(c):
    """No use of the cell's explicit solutions in propagating the two modes."""
    a, q, T, eta = c.a, c.q, c.T, c.eta
    L = 1/(2*q)
    def ode(_, values):
        v, u, p, y, r, mass, i, j = values
        R = (1-v*v/T)/(1-v*v)
        speed = a*sqrt(T)*sqrt(1+eta*R)*(1-v*v/T)
        w = -a*a*eta*R*R
        return [speed, p, (a*a-w)*u, r, (a*a-T*w)*y, -w, w*u*u, w*y*y]

    initial = (0., 1., 0., 0., a*sqrt((1+eta)/T), 0., 0., 0.)
    sol = solve_ivp(ode, (0., c.length), initial, method="DOP853", rtol=2e-13,
                    atol=2e-14, max_step=c.length/60)
    assert sol.success
    v, u, p, y, r, mass, i, j = sol.y[:, -1]
    d = L-c.length
    U = cosh(a*d)*u+sinh(a*d)*p/a
    Ux = a*sinh(a*d)*u+cosh(a*d)*p
    Y = cosh(a*d)*y+sinh(a*d)*r/a
    Yx = a*sinh(a*d)*y+cosh(a*d)*r
    residual = max(abs(v-c.cut), abs(mass-c.B), abs(Ux/U-c.A),
                   abs(Yx/Y-T*c.A), abs(U/c.ground-1), abs(Y/c.upper-1))
    assert residual < 1e-8
    assert np.max(abs(T*sol.y[3]**2-sol.y[1]**2+1)) < 2e-10
    assert np.min(sol.y[1]) > 0 and (sol.y[3, 1:] > 0).all()
    assert max(abs(sol.y[2]/sol.y[4])) < 1 and abs(Ux/Yx) < 1
    return residual, i+c.A*U**2, j+c.A*Y**2


def tangent_tests(a, q, rho):
    c = tangent(a, q, rho)
    _, u, v = shooting(c)
    assert abs(c.M+rho) < 1e-9
    assert abs(u/(c.T*v)-1) < 1e-9
    assert abs(c.B/c.A-rho) < 1e-10
    refined = tangent(a, q, rho, 164)
    assert abs(c.T-refined.T) < 1e-9
    positive = 1/(1+rho)
    for n in [3, 7, 15]:
        # Compare every computed point against every affine lower bound.
        samples = np.linspace(.03, .97, n)
        points = np.sort(np.r_[samples, c.cut])
        cells = [cell(a, q, c.T, z) for z in points]
        A = np.array([w.A for w in cells])
        B = np.array([w.B for w in cells])
        M = np.array([w.M for w in cells])
        assert (np.diff(A) > 0).all() and (np.diff(M) < 0).all()
        residual = B[:, None]-B+M*(A[:, None]-A)
        assert np.min(residual) > -2e-11
        assert np.min(B-rho*A) > -1e-10
    return c.T, c.cut, 2*q*c.A/positive


def displaced_ratio(c, eps):
    """Perturb the interior of the central density with fixed total mass."""
    a, q, T, eta = c.a, c.q, c.T, c.eta

    def system(x, s):
        # Each perturbed trial level solves its own linearized equation
        # in the independent spectral variable.
        v, u, p, y, r, du, dp, dy, dr = s
        f = (1-v*v/T)/(1-v*v)
        w = -a*a*eta*f*f+eps*a*a*eta*(2*x/c.length-1)
        speed = a*sqrt(T)*sqrt(1+eta*f)*(1-v*v/T)
        return [speed, p, (a*a-lam*w)*u, r, (a*a-mu*w)*y,
                dp, (a*a-lam*w)*du-w*u, dr, (a*a-mu*w)*dy-w*y]

    d = 1/(2*q)-c.length
    h, k = cosh(a*d), sinh(a*d)

    def mismatch(x, p, dx, dp, level):
        y, r = h*x+k*p/a, a*k*x+h*p
        dy, dr = h*dx+k*dp/a, a*k*dx+h*dp
        return r-level*c.A*y, dr-c.A*(level*dy+y)

    lam, mu = 1., T
    for _ in range(7):
        init = (0., 1., 0., 0., 1., 0., 0., 0., 0.)
        sol = solve_ivp(system, (0., c.length), init, method="DOP853", rtol=3e-13,
                        atol=3e-14, max_step=c.length/24)
        assert sol.success
        _, u, p, y, r, du, dp, dy, dr = sol.y[:, -1]
        f, df = mismatch(u, p, du, dp, lam)
        g, dg = mismatch(y, r, dy, dr, mu)
        if max(abs(f), abs(g)) < 8e-14:
            assert min(sol.y[1]) > 0 and min(sol.y[3][1:]) > 0
            assert min(u, y, h*u+k*p/a, h*y+k*r/a) > 0
            return mu/lam
        lam -= f/df
        mu -= g/dg
    raise AssertionError("two-level perturbation did not converge")


def stability_tests():
    c = tangent(.5, 1, 9/11)
    excess = np.array([displaced_ratio(c, 2.**(-j))-c.T for j in range(4, 9)])
    assert np.min(excess) > 0
    orders = np.log2(excess[:-1]/excess[1:])
    assert np.max(abs(orders-2)) < .003
    print("Ratio excess orders under fixed masses", np.round(orders, 6))

def full_tests():
    cases = [(.5, 1, 0.), (.5, 1, .1), (.5, 1, .5),
             (.5, 2, 0.), (.5, 2, .1), (1., 1, .1), (2., 1, .5)]
    print("   a  q   mean      ratio inf       gap trial   ratio at gap   shooting")
    for a, q, mean in cases:
        rho = (1-mean)/(1+mean)
        threshold, c, g = gap_search(a, q, mean)
        fine, d, refined = gap_search(a, q, mean, 164)
        assert abs(threshold-fine) < 1e-9 and abs(refined-g) < 1e-8
        assert abs(d.T-c.T) < 2e-6
        assert abs(c.B/c.A-rho) < 1e-10
        assert c.M > -rho and threshold < c.T < atomic(a, q, rho)[0]
        e, u, v = shooting(c)
        assert abs(u/v-1) < .0005
        # Derivative of the least gap along the first-root branch.
        assert abs((c.M+rho)*c.A/((c.T-1)*v)-1) < .0005
        if mean:
            ratio, _, alpha = tangent_tests(a, q, rho)
            assert abs(threshold-ratio) < 1e-9 and alpha*(ratio-1) > g
        print(f"{a:4.1f} {q:2} {mean:6.2f} {threshold:14.8f} "
              f"{g:15.8f} {c.T:14.8f} {e:10.2g}")


if __name__ == "__main__":
    stability_tests()
    full_tests()
