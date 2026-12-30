"""Two-mass lower envelopes for Neumann and periodic principal gaps.

Solve the free matching equation in the half cell, and independently
propagate the state using the computed signed density. Positive masses
are imposed as boundary jumps. Bracket the unique zero of the gap
derivative by comparing the two weighted squares.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import atanh, cosh, exp, log, sinh, sqrt, tanh

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root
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


def mode_integrals(c, order=112):
    """Compute the weighted squares directly in the central coordinate."""
    x, weights = quadrature(order)
    r = atanh(c.cut)
    v = np.tanh(x*r)
    u2 = 1/(1-v*v/c.T)
    h = 1/(u2*(1-v*v))
    dm = (c.a*c.eta*r*weights*h/np.sqrt(c.T*(1+c.eta*h)))
    return (c.A*c.ground**2-dm@u2,
            c.A*c.upper**2-dm@(u2*v**2/c.T**2))


def polish(a, q, rho, T, cut, eta, order=112):
    """Resolve both masses and the two terminal conditions simultaneously.

    Work at background one. The terminal equation uses the Wronskian
    K/sqrt(T) on the free part, avoiding the subtraction of two slopes
    close to one. The third equation uses the difference of the weighted
    squares in its contact form.
    """
    x, weights = quadrature(order)
    H = a/(2*q)

    def residual(params, output=False):
        ls, le, lX = params
        s, eta = exp(ls), exp(le)
        X = 1/(1+exp(-lX))
        T = 1+s
        angle = np.arcsinh(X/sqrt(s))
        theta = x*angle
        R = 1-s*np.sinh(theta)**2
        K = sqrt(1+eta/(1-X*X))
        dt = angle*weights/np.sqrt(1+eta/R)
        ell = dt.sum()
        v = eta*dt/(R*R)
        B, I = v.sum(), v@(np.sinh(theta)**2/T)
        h, k = sinh(H-ell), cosh(H-ell)
        p, r = sinh(angle), cosh(angle)
        U = r*k+K*p*h
        P = r*h+K*p*k
        Y = (p*k+K*r*h)/sqrt(T)
        A = P/U
        M = eta*h*h/(1-X*X)-1
        if output:
            cut = sqrt(T)*tanh(angle)
            return Cell(a, q, T, cut, eta, ell/a, a*A, a*B, M, U, Y)
        return [s*P*Y*sqrt(T)/K-1, B/(rho*A)-1,
                (M+rho-s*(Y*Y-I/A))/(1+abs(M))]

    X = cut*sqrt((T-1)/(T-cut**2))
    guess = [log(T-1), log(eta), log(X/(1-X))]
    sol = root(residual, guess, tol=2e-13)
    assert np.max(np.abs(sol.fun)) < 1e-10
    refined = residual(sol.x, True)
    assert 0 < refined.length < H/a and refined.M+rho > 0
    return refined


def gap_search(a, q, mean, order=112):
    """The first-root gap derivative has exactly one zero."""
    assert 0 <= mean < 1
    rho = (1-mean)/(1+mean)
    T1, A1 = atomic(a, q, rho)
    if mean > 0:
        T0 = tangent(a, q, rho, order).T
    else:
        from angles import Ends, threshold
        T0 = threshold(Ends(a, 0., 0., q+1), order=196)[0]

    def residual(t):
        u, y = mode_integrals(first_root(a, q, t, rho, order), order)
        return y-u

    for j in range(1, 36):
        lo = T0+(T1-T0)*2.**(-j)
        if residual(lo) < 0:
            break
    else:
        raise ArithmeticError("left bracket unresolved in double precision")
    for j in range(1, 36):
        hi = T1-(T1-T0)*2.**(-j)
        if residual(hi) > 0:
            break
    else:
        raise ArithmeticError("right bracket unresolved in double precision")
    T = brentq(residual, lo, hi, xtol=2e-15)
    c = first_root(a, q, T, rho, order)
    u, y = mode_integrals(c, order)
    if abs(u/y-1) > 1e-10:
        c = polish(a, q, rho, c.T, c.cut, c.eta, order)
        assert T0 < c.T < T1
    g = 4*q*(c.T-1)*c.A/(1+mean)
    assert g < 4*q*(T1-1)*A1/(1+mean)
    return T0, c, g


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


def displaced_levels(c, eps):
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
            return lam, mu
        lam -= f/df
        mu -= g/dg
    raise AssertionError("two-level perturbation did not converge")


def stability_tests():
    c = tangent(.5, 1, 9/11)
    pairs = np.array([displaced_levels(c, 2.**(-j)) for j in range(4, 9)])
    excess = pairs[:, 1]/pairs[:, 0]-c.T
    assert np.min(excess) > 0
    orders = np.log2(excess[:-1]/excess[1:])
    assert np.max(abs(orders-2)) < .003
    print("Ratio excess orders under fixed masses", np.round(orders, 6))
    _, c, _ = gap_search(.5, 1, 0.)
    pairs = np.array([displaced_levels(c, 2.**(-j)) for j in range(4, 9)])
    excess = pairs[:, 1]-pairs[:, 0]-(c.T-1)
    assert np.min(excess) > 0
    orders = np.log2(excess[:-1]/excess[1:])
    assert np.max(abs(orders-2)) < .01
    print("Gap excess orders under fixed masses", np.round(orders, 6))


def phase_tests():
    """Compare the length derivative with finite differences of the optimum."""
    worst = 0.
    for rho in [1., .5]:
        mean = (1-rho)/(1+rho)

        def evaluate(a):
            _, c, g = gap_search(a, 1, mean, 96)
            return c, log(g*sinh(a)/(4*a))

        prev = log(1+rho)
        for a in [.5, 2., 4., 6.]:
            c, score = evaluate(a)
            assert log(1+rho)-rho < score < prev
            prev = score
            step = 1e-4*a
            fd = (evaluate(a+step)[1]-evaluate(a-step)[1])/(2*step)
            J = 1+(1+c.eta)/c.T
            predicted = 1/tanh(a)-J*a/(2*c.A*(c.M+rho))
            assert fd < 0 and predicted < 0
            worst = max(worst, abs(fd-predicted))
    print(f"Eight length derivatives, largest absolute error {worst:.3g}")
    assert worst < 1e-7

    # Close to the atomic endpoint the cut needs separate refinement.
    c = gap_search(.1, 1, .7)[1]
    _, u, y = shooting(c)
    assert c.length < 1e-6 and abs(y/u-1) < 1e-10


def small_balance_tests():
    """Continue the transition towards an almost positive measure."""
    d0 = brentq(lambda d: exp(4*d)*(1+4*d-8*d*d)-1, .5, 1.)
    coefficient = 8*d0*exp(2*d0)
    errors = []
    for rho in [.01, .005, .0025, .00125]:
        def trial(a):
            return polish(a, 1, rho, 1+4*exp(-a), tanh(d0), rho/d0)

        def residual(a):
            c = trial(a)
            z2 = c.cut*c.cut
            k = sqrt(1+c.eta*(1-z2/c.T)/(1-z2))
            return (1+rho)*sinh(a)*k/(2*sqrt(c.T)*c.ground*c.upper)-1

        guess = log(coefficient/rho)
        a = brentq(residual, guess-.05, guess+.05, xtol=1e-12)
        c = trial(a)
        _, u, v = shooting(c)
        assert abs(u/v-1) < 1e-9
        _, b, g = gap_search(a, 1, (1-rho)/(1+rho), 96)
        assert abs(g*sinh(a)/(4*a)-1) < 1e-9
        assert abs(c.cut-b.cut) < 1e-7
        errors.append([abs(a-guess), abs(a*c.length-d0)])
    rates = np.log2(np.array(errors[:-1])/np.array(errors[1:]))
    assert np.max(abs(rates-1)) < .02
    print("Small-balance remainder orders", np.round(rates, 5))


def full_tests():
    cases = [(.5, 1, 0.), (.5, 1, .1), (.5, 1, .5),
             (.5, 2, 0.), (.5, 2, .1), (1., 1, .1), (2., 1, .5)]
    print("   a  q   mean      ratio inf         gap inf   ratio at gap   shooting")
    for a, q, mean in cases:
        rho = (1-mean)/(1+mean)
        threshold, c, g = gap_search(a, q, mean)
        fine, d, refined = gap_search(a, q, mean, 164)
        assert abs(threshold-fine) < 1e-9 and abs(refined-g) < 1e-8
        assert abs(d.T-c.T) < 1e-10
        assert abs(c.B/c.A-rho) < 1e-10
        assert c.M > -rho and threshold < c.T < atomic(a, q, rho)[0]
        e, u, v = shooting(c)
        assert abs(u/v-1) < 1e-10
        # Derivative of the least gap along the first-root branch.
        assert abs((c.M+rho)*c.A/((c.T-1)*v)-1) < 1e-10
        if mean:
            ratio, _, alpha = tangent_tests(a, q, rho)
            assert abs(threshold-ratio) < 1e-9 and alpha*(ratio-1) > g
        print(f"{a:4.1f} {q:2} {mean:6.2f} {threshold:14.8f} "
              f"{g:15.8f} {c.T:14.8f} {e:10.2g}")


if __name__ == "__main__":
    stability_tests()
    full_tests()
    phase_tests()
    small_balance_tests()
