"""Sup norm near the maximal mean.

The fraction of the mass deficit in the contact indexes the analytic
family. Solve the terminal and normalization equations first and then
impose the switch or the vanishing contact density. All comparisons
are floating point.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import pi, sqrt

import numpy as np
from mpmath import mp
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root

from cells import quadrature


K = pi*pi/4


def base(nu, z):
    return 2*K*(z+K)**(nu-1)/z**nu


def derivative(nu, z):
    return -base(nu, z)*(z+nu*K)/(z*(z+K))


def critical(nu):
    return (K, 2*K) if nu == 1 else ((1+sqrt(5))*K/2, (1+sqrt(3))*K)


@dataclass
class Profile:
    nu: int
    z: float
    deficit: float
    fraction: float
    A: float
    B: float
    d: float
    cut: float
    length: float
    switch: float
    density: float
    error: np.ndarray

    @property
    def value(self):
        return self.B/self.A if self.nu == 1 else self.B-self.A


def trial(nu, z, delta, fraction, params, order=48):
    A, B, d, m = params
    t, w = quadrature(order)
    lam, eta = A/B, z/A
    length = (1-fraction)*delta/2
    Mc = fraction*delta*m

    def contact(M):
        D = 1-(1-lam)*M**2
        u = np.sqrt(1+lam*M**2)
        dm = u*np.sqrt(B*(d-eta*(1-lam)*M**2)/D)
        return (u, lam*M*dm/u, M, dm), (eta-d)/D**2

    def arc(state, s, neg):
        u, du, M, dm = state
        C, S = (np.cosh, np.sinh) if neg else (np.cos, np.sin)
        sign = 1 if neg else -1
        p, q = np.sqrt(abs(A+sign*z)), np.sqrt(abs(B+sign*z))
        cp, sp = C(p*s), S(p*s)/p
        cq, sq = C(q*s), S(q*s)/q
        return (u*cp+du*sp, du*cp+sign*u*p*p*sp,
                M*cq+dm*sq, dm*cq+sign*M*q*q*sq)

    (u, _, M, dm), weight = contact(Mc*t)
    cut = Mc*(w@(1/dm))
    balance = m*(w@((1-weight)/dm))-1
    moment = Mc*(w@(weight*(u*u-lam**nu*M*M)/dm))
    state, end_density = contact(Mc)
    u, du, M, dm = arc(state, t*length, True)
    # Integrating F'' avoids division by zero at the direct join.
    second = dm**2/B-du**2/A-eta*(u**2-lam*M**2)-(u**2-M**2)
    switch = 2*(w@((1-t)*second))
    moment -= length*(w@(u**2-lam**nu*M**2))
    state = arc(state, length, True)
    last = 1-cut-length
    u, _, M, _ = arc(state, t*last, False)
    moment += last*(w@(u**2-lam**nu*M**2))
    _, du, _, dm = arc(state, last, False)
    return Profile(nu, z, delta, fraction, A, B, d, cut, length, switch,
                   end_density, np.array([du, dm, moment, balance]))


def solve(nu, z, delta, fraction):
    d = base(nu, z)
    start = [z*(1+delta), z+K, d*(1+delta*(2*z/3-nu-1)), sqrt((z+K)/d)]
    fit = root(lambda y: trial(nu, z, delta, fraction, y).error, start,
               options={"xtol": 2e-13})
    v = trial(nu, z, delta, fraction, fit.x)
    assert np.max(abs(v.error)) < 8e-12 and z < v.A < v.B
    return v


def transitions(nu, delta):
    a, b = critical(nu)
    step = brentq(lambda z: solve(nu, z, delta, 0.).switch, .94*a, 1.12*a, xtol=1e-14)
    cut = brentq(lambda z: solve(nu, z, delta, 1.).switch, .94*a, 1.12*a, xtol=1e-14)
    sign = brentq(lambda z: solve(nu, z, delta, 1.).density, .95*b, 1.25*b, xtol=1e-14)
    return np.array([step, cut, sign])


def optimum(nu, z, delta):
    step = solve(nu, z, delta, 0.)
    if step.switch >= 0:
        return step
    direct = solve(nu, z, delta, 1.)
    if direct.switch <= 0:
        return direct
    t = brentq(lambda x: solve(nu, z, delta, x).switch, 0., 1., xtol=3e-13)
    return solve(nu, z, delta, t)


def coeff(nu, z):
    d = base(nu, z)
    h = min(d, 2)
    third = (d/h**2-2/h)/3
    if nu == 1:
        return (1+K/z)*np.array([1., -1., z/3, z/3-4*z*z/45+z*third])
    return np.array([K, -z, z*z/3-z, -z+z*z-4*z**3/45+z*z*third])



@lru_cache(maxsize=4)
def nodes(precision, order):
    """Gauss nodes in arbitrary precision. Precision is part of the cache key."""
    x, w = mp.gauss_quadrature(order, "legendre")
    return [(+((a+1)/2), +(b/2)) for a, b in zip(x, w)]


def advance(f, df, energy, z, length, sign):
    # sign is the weight. The integral follows from the constant
    # df^2 - (z-sign*energy)*f^2 and the derivative of f*df.
    h = z-sign*energy
    k = mp.sqrt(abs(h))
    a = k*length
    C, S = (mp.cosh(a), mp.sinh(a)/k) if h > 0 else (mp.cos(a), mp.sin(a)/k)
    val = f*C+df*S
    slope = df*C+f*h*S
    norm = (val*slope-f*df-(df**2-h*f**2)*length)/(2*h)
    return val, slope, norm


def equations(nu, delta, fraction, params, order=20, info=False):
    A, B, d, m, z = params
    lam, eta = A/B, z/A
    length = (1-fraction)*delta/2
    M = fraction*delta*m
    cut = moment = mp.mpf(0)
    balance = mp.mpf(-1)
    for t, w in nodes(mp.dps, order):
        v = (t*M)**2
        D = 1-(1-lam)*v
        u2 = 1+lam*v
        dm = mp.sqrt(B*u2*(d-eta*(1-lam)*v)/D)
        weight = (eta-d)/D**2
        cut += w*M/dm
        balance += w*m*(1-weight)/dm
        moment += w*M*weight*(u2-lam**nu*v)/dm
    D = 1-(1-lam)*M**2
    u = mp.sqrt(1+lam*M*M)
    dm = mp.sqrt(B*u*u*(d-eta*(1-lam)*M*M)/D)
    du = lam*M*dm/u
    density = (eta-d)/D**2
    if length:
        u, du, U = advance(u, du, A, z, length, -1)
        M, dm, Y = advance(M, dm, B, z, length, -1)
        moment -= U-lam**nu*Y
        switch = (M**2-(u*u-1)/lam)/(B*length**2)
    else:
        switch = -D*(1+density)
    u, du, U = advance(u, du, A, z, 1-cut-length, 1)
    M, dm, Y = advance(M, dm, B, z, 1-cut-length, 1)
    moment += U-lam**nu*Y
    if info:
        return cut, density
    return du, dm, moment, balance, switch


def transition_point(nu, delta, fraction):
    s, c, _ = transitions(nu, float(delta))
    z = s+(c-s)*float(fraction)
    v = solve(nu, z, float(delta), float(fraction))
    M = sqrt(v.B*v.d)/base(nu, z)
    guess = (v.A, v.B, v.d, M, z)
    solution = list(mp.findroot(lambda *p: equations(nu, delta, fraction, p),
                                guess, tol=mp.mpf("1e-72")))
    errors = equations(nu, delta, fraction, solution, order=28)
    assert max(map(abs, errors)) < mp.mpf("1e-64")
    cut, density = equations(nu, delta, fraction, solution, info=True)
    return solution[4], solution[0], solution[1], cut, density


def step_at(delta, z, A, B):
    b = delta/2

    def residual(e, upper):
        f, df, _ = advance(0 if upper else 1, 1 if upper else 0, e, z, b, -1)
        return advance(f, df, e, z, 1-b, 1)[1]

    return (mp.findroot(lambda e: residual(e, False), A, solver="newton"),
            mp.findroot(lambda e: residual(e, True), B, solver="newton"))


def seventh(nu, delta, fraction, first, last):
    z, A, B, cut, density = transition_point(nu, delta, fraction)
    a, b = step_at(delta, z, A, B)
    gain = b/a-B/A if nu == 1 else b-a-(B-A)
    theta = (z-first)/(last-first)
    p = (mp.sqrt(1+15*theta)-1)/3
    c = (1+5*theta)/6
    k = mp.pi**2/4
    factor = z+k if nu == 1 else z*z
    integral = c*c*p**3/3-2*c*p**5/15+p**7/63+(1-p)*(c*p-p**3/3)**2
    predicted = factor*k**2*delta**7*integral/8
    return theta, 2*cut/delta-p, (1+density)/(k*delta**2)-c+p*p, gain, gain/predicted-1



def transfer_levels(q, circle, a, delta, shares, heights, shifts):
    """Propagate across shifted rectangular deficits in the original domain."""
    arcs = []
    end = mp.mpf(0)
    for j, (p, h, t) in enumerate(zip(shares, heights, shifts)):
        left = (j+mp.mpf("0.5"))/q+delta*(t-p/(2*h))
        width = delta*p/h
        assert left > end and 0 < h <= 2 and p > 0
        arcs.extend([(left-end, 1), (width, 1-h)])
        end = left+width
    assert end < 1 and abs(sum(shares)-1) < mp.mpf("1e-48")
    arcs.append((1-end, 1))

    def residual(energy):
        u, v, b, c = 1, 0, 0, 1
        for length, sign in arcs:
            h = a*a-sign*energy
            k = mp.sqrt(abs(h))
            x = k*length
            C = mp.cosh(x) if h > 0 else mp.cos(x)
            S = (mp.sinh(x) if h > 0 else mp.sin(x))/k if k else length
            u, v, b, c = C*u+S*v, h*S*u+C*v, C*b+S*c, h*S*b+C*c
        return (u-1)*(c-1)-b*v if circle else v

    first = a*a
    upper = first+(mp.pi*q)**2
    A = mp.findroot(residual, first*(1+delta), solver="newton")
    B = mp.findroot(residual, upper, solver="newton")
    assert first < A < first*(1+2*delta)
    assert upper < B < upper*(1+delta)
    assert abs(residual(A))+abs(residual(B)) < mp.mpf("1e-44")
    if circle:
        # A second root in the split cluster is strictly higher.
        assert residual(upper*(1+delta))*residual(upper*(1+3*delta)) < 0
    return A, B


def redistribution(q, circle, delta, cubic, scale):
    a = mp.mpf(2*q*scale)
    z = mp.mpf(scale)**2
    m = mp.mpf(1)/q
    ones = [m]*q
    A0, B0 = transfer_levels(q, circle, a, delta, ones, [2]*q, [0]*q)
    e = [(2*j+1-q)*m/5 for j in range(q)]
    p = [m+x*(mp.sqrt(delta) if cubic else 1) for x in e]
    offsets = [m*(j%3-1)+m/3 for j in range(q)]
    heights = [(7+j%4)*mp.mpf("0.2") for j in range(q)]
    A, B = transfer_levels(q, circle, a, delta, p, heights, offsets)
    P = [sum(e[:j]) for j in range(q)]
    mean = sum(P)*m if circle else 0
    penalty = m*sum((v-mean)**2 for v in P)
    shift = sum(offsets)*m if circle else 0
    errors = []
    for nu in [1, 2]:
        d = 2*(mp.pi**2/4)*(z+mp.pi**2/4)**(nu-1)/z**nu
        predicted = penalty
        # Subtract the energy of the balanced step, even when it is
        # suboptimal. Only the difference of the two costs enters.
        if cubic:
            for h, offset in zip(heights, offsets):
                slope = 1/h-mp.mpf("0.5")
                predicted += (d*m*(offset-shift)**2+
                              (d*slope**2+(d-2)*slope)*m**3/12)
        gain = B/A-B0/A0 if nu == 1 else B-A-(B0-A0)
        factor = a*a+(mp.pi*q)**2 if nu == 1 else a**4
        errors.append(gain/(factor*delta**(3 if cubic else 2)*predicted)-1)
    return errors


def direct_at(nu, delta, z):
    v = solve(nu, float(z), float(delta), 1.)
    guess = (v.A, v.B, v.d, sqrt(v.B*v.d)/base(nu, float(z)))

    def residual(*p):
        return equations(nu, delta, 1, (*p, z))[:4]

    sol = list(mp.findroot(residual, guess, tol=mp.mpf("1e-72")))
    check = equations(nu, delta, 1, (*sol, z), order=28)
    assert max(map(abs, check[:4])) < mp.mpf("1e-64")
    assert check[4] > 0  # the direct continuation violates the lower cap
    return sol[0], sol[1]


def junction(nu, delta, fraction, first, last):
    z, A, B, _, _ = transition_point(nu, delta, fraction)
    a, b = direct_at(nu, delta, z)
    excess = B/A-b/a if nu == 1 else B-A-(b-a)
    theta = (z-first)/(last-first)
    p = (mp.sqrt(1+15*theta)-1)/3
    k = mp.pi**2/4
    factor = z+k if nu == 1 else z*z
    predicted = factor*k**2*delta**7*(1-p)**5*(18*p*p+27*p+11)/(8*3780)
    return 1-theta, excess, excess/predicted-1


def propagate(v):
    """Recheck all three differential arcs in ordinary space coordinates."""
    lam, eta = v.A/v.B, v.z/v.A
    state = np.array([1., 0., 0., sqrt(v.B*v.d), 0., 0.])
    for mode, length in [(0, v.cut), (-1, v.length), (1, 1-v.cut-v.length)]:
        if length == 0:
            continue

        def rhs(_, y):
            u, du, M, dm = y[:4]
            weight = mode or (eta-v.d)/(1-(1-lam)*M**2)**2
            return [du, (v.z-v.A*weight)*u, dm, (v.z-v.B*weight)*M,
                    weight*(u*u-lam**v.nu*M*M), 1-weight]

        sol = solve_ivp(rhs, (0., length), state, method="DOP853",
                        rtol=1e-12, atol=2e-14)
        assert sol.success
        state = sol.y[:, -1]
        if mode == 0:
            u, _, M, _ = state[:4]
            assert abs(u*u-1-lam*M*M) < 2e-11
            assert abs(v.density) <= 1+1e-11
        if mode == -1 and v.cut > 0:
            u, _, M, _ = state[:4]
            assert abs(u*u-1-lam*M*M) < 2e-11
    return max(abs(state[1]), abs(state[3]), abs(state[4]), abs(state[5]-v.deficit))


def check_transitions(nu):
    a, b = critical(nu)
    limits = np.array([(4*a/3-2*nu-1)/-derivative(nu, a),
                       5*K/(-6*derivative(nu, a)), (2*b/3-nu)/-derivative(nu, b)])
    rows, residuals, errors = [], [], []
    for delta in [.01, .001, .0005]:
        step, cut, sign = transitions(nu, delta)
        assert a < step < cut < b < sign
        rows.append(np.array([(step-a)/delta, (cut-step)/delta**2, (sign-b)/delta]))
        middle = optimum(nu, (step+cut)/2, delta)
        assert 0 < middle.fraction < 1 and -1 < middle.density < 0
        residuals.append(propagate(middle))
        for z in [.8*a, 1.15*a, b, 1.04*b]:
            v = optimum(nu, z, delta)
            if z < step:
                assert v.cut == 0 and v.length == delta/2
            else:
                assert v.cut > 0 and v.length == 0 and v.density*(z-sign) > 0
            residuals.append(propagate(v))
            err = abs(v.value-np.polynomial.polynomial.polyval(delta, coeff(nu, z)))
            errors.append(err/delta**4)
    assert max(errors) < 11 and max(residuals) < 2e-10
    extrapolated = 2*rows[-1]-rows[-2]
    assert np.max(abs(extrapolated-limits)) < 1e-4
    print(f"nu={nu} transition constants {limits}, extrapolation {extrapolated}, "
          f"max ODE residual {max(residuals):.2g}, cubic error/delta^4 {max(errors):.4g}")


def check_seventh(nu):
    for deficit in ["0.01", "0.002", "0.0004"]:
        delta = mp.mpf(deficit)
        first = transition_point(nu, delta, 0)[0]
        last = transition_point(nu, delta, 1)[0]
        gains, errors = [], []
        for value in ["0.001", "0.25", "0.50", "0.80"]:
            theta, gap, sign, gain, error = seventh(nu, delta, mp.mpf(value), first, last)
            assert 0 < theta < 1 and abs(gap) < delta**2 and abs(sign) < delta/2
            assert gain > 0 and abs(error) < 4*delta
            gains.append(gain)
            errors.append(abs(error))
        excesses = []
        for value in ["0.50", "0.90", "0.98", "0.999", "0.99999"]:
            distance, excess, err = junction(nu, delta, mp.mpf(value), first, last)
            assert 0 < distance < 1 and excess > 0 and abs(err) < 4*delta
            excesses.append(excess)
            errors.append(abs(err))
        print(f"nu={nu} delta={delta} min gain {mp.nstr(min(gains), 10)}, "
              f"min direct excess {mp.nstr(min(excesses), 10)}, "
              f"max relative error {mp.nstr(max(errors), 6)}")


def check_redistribution():
    for scale in [1, 3]:
        for cubic in [False, True]:
            for digits in [4, 6, 8, 10]:
                delta = mp.mpf(10)**-digits
                errors = [abs(x) for q, circle in [(3, False), (4, True)]
                          for x in redistribution(q, circle, delta, cubic, scale)]
                assert max(errors) < (mp.sqrt(delta) if cubic else 170*delta)
                if digits == 10:
                    print(f"z={scale**2} order={3 if cubic else 2} delta={delta} "
                          f"max relative error {mp.nstr(max(errors), 6)}")


if __name__ == "__main__":
    for exponent in [1, 2]:
        check_transitions(exponent)
    with mp.workdps(110):
        for exponent in [1, 2]:
            check_seventh(exponent)
    with mp.workdps(56):
        check_redistribution()
