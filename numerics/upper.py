"""Neumann upper extrema at fixed positive mean under a sup norm cap.

Solve the phase equations in the contact coordinate. Test the result
independently with spatial ODEs and perturbations of the density.
All checks here use floating point arithmetic.
"""
from functools import lru_cache

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
from scipy.special import roots_legendre


@lru_cache(None)
def quadrature(n):
    x, w = roots_legendre(n)
    return (1+x)/2, w/2


def problem(a, q, s, ratio, par, order=128, data=False):
    z = a*a
    k, gap, odds, eta = np.exp(par)
    J = np.sqrt(k*k+gap*gap)
    A, B, g = z+k*k, z+J*J, odds/(1+odds)
    kap = 1 if ratio else A/B

    def state(x):
        S, U = np.sinh(x), np.cosh(x)
        M = np.sqrt(1+g*S*S)
        D = B*(1-g)+g*gap**2*U**2
        dx = np.sqrt(D)/(a*gap*M)
        V = z*(1-g)*(B-g*A)/D**2
        return U, M, dx, V

    x, weight = quadrature(order)
    U, M, dx, V = state(eta*x)
    w = weight*eta*dx
    b = w.sum()
    mass = w@V
    u, y, dx1, vb = state(eta)
    p = np.tanh(eta)/dx1
    rho = g*(u/y)**2*p
    l1 = np.arctan(p/k)/k
    l2 = (q*np.pi+np.arctan(rho/J))/J
    d1 = (l1+p*(1+l1*p)/k**2)/2
    d2 = (l2+rho*(1+l2*rho)/J**2)/2
    mu = w@(V*U**2)+d1*u*u
    my = w@(V*M**2)+d2*y*y
    if data:
        return A, B, g, eta, b, mu, my, state(0)[3], vb, p, rho
    # Use the smaller of the mass and its deficit in the residual.
    if s > 0.5:
        mass_eq = np.log((w@(1-V))/(l2+b)/(1-s))
    else:
        mass_eq = np.log((l2+mass)/(l2+b)/s)
    return np.array([np.log(l1/l2), (b+l2-1), mass_eq,
                     np.log(g*mu/(kap*my))])


def jacobian(f, x):
    return np.stack([f(x+1j*d*1e-25).imag/1e-25 for d in np.eye(len(x))], axis=1)


def initial(a, q, s, ratio):
    z, T = a*a, q*np.pi
    B = z+T**2
    g = (1 if ratio else z/B)/2
    h = T**2/(B-g*z)
    return np.log([a*np.sqrt(1-s), T, g/(1-g), (1-s)*a/np.sqrt(h)])


def solve(a, q, s, ratio, start):
    def residual(t):
        return problem(a, q, s, ratio, t)

    result = root(residual, start, jac=lambda t: jacobian(residual, t),
                  options=dict(xtol=1e-12))
    par = result.x
    err = max(abs(problem(a, q, s, ratio, par, order=196)))
    assert err < 5e-10, (a, q, s, ratio, err, result.message)
    singular = np.linalg.svd(jacobian(residual, par), compute_uv=False)
    A, B, g, eta, b, mu, my, v0, vb, p, rho = problem(
        a, q, s, ratio, par, data=True)
    assert a*a < A < B and 0 < g < 1 and 0 < eta < a
    assert 0 < vb < v0 <= a*a/B*(1+1e-14) and 1-s < b < 1
    assert 0 < rho < p, (rho,p)
    assert singular[-1] > 1e-9, singular
    return par, err, singular[-1]


def path(a, q, ratio):
    previous = None
    samples = [0.999, 0.995, 0.99, 0.98, 0.95, 0.9, 0.8, 0.7, 0.6,
               0.5, 0.4, 0.3, 0.2, 0.1, 0.05, 0.02, 0.01, 0.005, 0.002, 0.001]

    def logit(s):
        return np.log(s/(1-s))

    top = 1-min(0.001, 0.08/(1+(a/(q*np.pi))**2))
    mesh = [top]+samples if top > samples[0] else samples
    grid = [mesh[0]]
    for s1, s2 in zip(mesh, mesh[1:]):
        steps = int(np.ceil(abs(logit(s2)-logit(s1))*max(8, a/3)))
        grid.extend([1/(1+np.exp(-x)) for x in
                     np.linspace(logit(s1), logit(s2), steps+1)[1:-1]])
        grid.append(s2)
    for s in grid:
        if previous is None:
            start = initial(a, q, s, ratio)
        else:
            start = par.copy()
            start[0] += np.log((1-s)/(1-previous)*previous/s)/2
            start[1] += np.log(previous/s)
            if s > 0.5:
                start[3] += np.log((1-s)/(1-previous))
            if s < 0.2 and not ratio:
                start[2] += np.log(s/previous)
        par, err, sig = solve(a, q, s, ratio, start)
        if s in samples:
            yield s, par, err, sig
        previous = s


def shift_test(a, q, s, ratio, par, periodic):
    """Differentiate the transfer in the measure direction on two contacts.

    A pair of reflected cells has two endpoint contacts under Neumann
    conditions. Repeating this pair gives two distinct periodic contacts.
    Only the first pair is shifted. Both atoms at the cuts are included.
    """
    A, B, g, eta, b, mu, _, v0, vb, _, _ = problem(
        a, q, s, ratio, par, data=True)
    m = 4 if periodic else 2
    z = (m*a)**2

    def contact(x):
        U, S = np.cosh(x), np.sinh(x)
        D = B*(1-g)+g*(B-A)*U**2
        V = a*a*(1-g)*(B-g*A)/D**2
        dx = np.sqrt(D/(z*(B-A)*(1+g*S**2)))
        return V, dx, -4*g*(B-A)*U*S*V/D

    def derivatives(E):
        # Rows in the first dimension are the base matrix, relative
        # energy derivative, and coefficients of epsilon and epsilon^2.
        C = np.zeros((4, 2, 2))
        C[0] = np.eye(2)

        def jump(mass):
            C[2:, 1] -= E*mass*C[[0, 2], 0]

        def arc(length, sign, active):
            def field(t, matrices):
                if sign:
                    V, dx, dV = contact(t if sign > 0 else eta-t)
                    dV *= sign
                else:
                    V, dx, dV = 1., 1., 0.
                Y = matrices.reshape(4, 2, 2)
                R = np.empty_like(Y)
                R[:, 0] = Y[:, 1]*dx
                R[:, 1] = ((z-E*V)*dx)*Y[:, 0]
                R[1, 1] -= E*V*dx*Y[0, 0]
                if active:
                    R[2:, 1] -= E*dV*Y[[0, 2], 0]
                return R.ravel()

            out = solve_ivp(field, (0., length), C.ravel(), method="DOP853",
                            rtol=3e-13, atol=2e-15)
            assert out.success
            C[:] = out.y[:, -1].reshape(4, 2, 2)

        def pair(active):
            if active:
                jump(v0-a*a/B)
            arc(eta, 1, active)
            if active:
                jump(1-vb)
            arc(2*(1-b)/m, 0, False)
            if active:
                jump(vb-1)
            arc(eta, -1, active)
            if active:
                jump(a*a/B-v0)

        pair(True)
        if periodic:
            pair(False)
            characteristic = np.trace(C, axis1=1, axis2=2)
            characteristic[0] -= 2
        else:
            characteristic = C[:, 1, 0]
        val, energy, first, second = characteristic
        assert abs(energy) > 1e-7
        return abs(val/energy), -E*first/energy, -2*E*second/energy

    v1, d1, a2 = derivatives(A*m*m)
    v2, d2, b2 = derivatives(B*m*m)
    c = B/A if ratio else 1.
    actual = b2-c*a2
    t, w = quadrature(160)
    U = np.cosh(t*eta)
    base = eta*(w@(contact(t*eta)[1]/U**2))*m
    k = np.sqrt(A-a*a)
    free = np.sin(2*k*(1-b))/(2*k*np.cosh(eta)**2)
    resistance = mu*(base+free)/(4 if periodic else 1)
    expected = 2*c*z*z*(1-A/B)**2*resistance/mu**2
    assert actual > 0
    return max(v1, v2, abs(d1), abs(d2)), abs(actual/expected-1)


def curvature(a, q, s, ratio, par):
    """Use an independent spatial equation and linearized Neumann data.

    The measure direction is a unit atom at zero, a linear density
    of total mass one on the contact and an atom of mass -2 at its end.
    """
    A, B, g, _, b, mu, my, v0, vb, p, rho = problem(
        a, q, s, ratio, par, data=True)
    E = np.array([A, B])
    kap = 1 if ratio else A/B
    start = 1/np.sqrt([mu, my])
    z = a*a

    def integrate(fun, x, y, u):
        r = solve_ivp(fun, (x, y), u, method="DOP853",
                      dense_output=True, rtol=2e-13, atol=5e-15)
        assert r.success
        return r

    def weight(state):
        u, y, du, dy = state[:4]
        return (dy*dy-kap*du*du+z*(y*y-kap*u*u))/(B*y*y-kap*A*u*u)

    def h(x):
        return 2*x/b**2

    def spatial(x, state):
        V = weight(state)
        f = state[:2]
        return np.r_[state[2:4], (z-E*V)*f, V*f*f, h(x)*f*f, V]

    S = integrate(spatial, 0., b, np.r_[start, np.zeros(4), start**2, 0.])
    last = S.y[:, -1]
    slopes = np.array([p, rho])
    ell = 1-b
    d = (ell+slopes*(1+ell*slopes)/(E-z))/2
    dd = (ell+(2*ell*slopes-1)*d)/(2*(E-z))
    m = last[6:8]-2*last[:2]**2
    x, w = quadrature(112)
    sol = S.sol(b*x)
    primitive = sol[6:8]-m[:, None]*sol[4:6]
    inner = b*((primitive/sol[:2])**2@w)
    predicted = 2*E*m*m-2*E**2*(inner+dd*last[:2]**2*m*m/2)

    def variation(x, vals, contact):
        V, H = (weight(S.sol(x)), h(x)) if contact else (1., 0.)
        C = vals.reshape(2, 4, 2)
        F, D = C
        R = np.empty_like(C)
        R[0] = D
        R[1] = (z-E*V)*F
        R[1, 1:3] -= E*(H-m*V)*F[:2]
        R[1, 2] += E*m*H*F[0]
        R[1, 3] -= E*V*F[0]
        return R.ravel()

    C = np.zeros((2, 4, 2))
    C[0, 0] = start
    C[1, 1] = -E*start
    C[1, 2] = E*m*start
    C = integrate(lambda x, y: variation(x, y, True), 0., b, C.ravel()
                  ).y[:, -1].reshape(2, 4, 2)
    C[1, 1] += 2*E*C[0, 0]
    C[1, 2] += 2*E*(C[0, 1]-m*C[0, 0])
    C = integrate(lambda x, y: variation(x, y, False), b, 1., C.ravel()
                  ).y[:, -1].reshape(2, 4, 2)
    actual = -2*E*C[1, 2]/C[1, 3]
    c = B/A if ratio else 1.
    assert actual[1]-c*actual[0] < 0
    assert abs(g-kap*my/mu) < 1e-11
    residual = np.r_[C[1, :2].ravel()/np.tile(C[1, 3], 2),
                     m[1]-kap*m[0], last[2:4]/last[:2]-slopes,
                     last[4:6]+d*last[:2]**2-1, last[-1]+ell-s,
                     weight(last)-vb, weight(S.sol(0.))-v0,
                     (actual-predicted)/(1+abs(predicted))]
    return max(abs(residual))


def small_mean(a, q, ratio, s, data):
    """Normalized discrepancies in the first correction as s decreases."""
    z = a*a
    T = q*np.pi
    P = a*np.tanh(a)
    C = np.cosh(a)
    v = np.sinh(a)/np.hypot(1., C)
    A, B, coeff, eta, b, _, _, v0, vb, _, _ = data
    if ratio:
        ref = 1+np.arcsinh(np.sinh(a)/np.sqrt(2))/v-2*T*T/3
        correction = B/A-T**2/(s*P)
        g = 1/(1+C*C)
    else:
        ref = 2*z-P
        correction = s*(B-A)-T**2/s
        g = 0.
    leading = z*(1-g)/T**2
    end = leading/(1+g*np.sinh(a*b)**2)**2
    x, w = quadrature(120)
    I = w@(leading/(1+g*np.sinh(a*x)**2)**2)
    # The contact mass is s+b-1. Use its integral to avoid subtracting
    # nearly equal numbers when the interval with V=1 has length near s.
    S2 = np.sinh(eta*x)**2
    D = B-coeff*A+coeff*(B-A)*S2
    V = z*(1-coeff)*(B-coeff*A)/D**2
    dx = np.sqrt(D/(z*(B-A)*(1+coeff*S2)))
    mass = eta*(w@(V*dx))
    assert abs(mass-(s+b-1)) < 1e-12
    return max(abs((correction-ref)/(1+abs(ref))), abs(v0/(s*s*leading)-1),
               abs(vb/(s*s*end)-1), abs(mass/(s*s*I)-1))


def slope_test(a, q, s, ratio, par):
    A, B, _, _, _, mu, my, *_ = problem(a, q, s, ratio, par, data=True)
    kap = 1 if ratio else A/B
    d = 1/my-kap/mu
    slope = (B/A if ratio else B)*d

    def V(t):
        p, _, _ = solve(a, q, t, ratio, par)
        x, y, *_ = problem(a, q, t, ratio, p, data=True)
        return y/x if ratio else y-x

    step = 0.0002*min(s, 1-s)
    diff = (V(s+2*step)-8*V(s+step)+8*V(s-step)-V(s-2*step))/(12*step)
    assert slope > 0
    if not ratio:
        assert s*slope > B-A
    return abs(diff/slope-1)


def main():
    samples = [(.1, 1), (.5, 1), (1., 2), (1.5, 1), (2., 1), (3., 3), (4., 3),
               (10., 1), (16., 1), (30., 10), (50., 5), (100., 10), (100., 1)]
    two = {(.5, 1): .5, (1., 2): .3, (1.5, 1): .7, (2., 1): .4}
    phases, sigma, shift, second, slopes, small = [], [], [], [], [], []
    for a, q in samples:
        for ratio in [True, False]:
            for s, par, err, singular in path(a, q, ratio):
                phases.append(err)
                sigma.append(singular)
                if s == two.get((a, q)):
                    for circle in [False, True]:
                        shift.append(shift_test(a, q, s, ratio, par, circle))
                if ((a, q) in two or (a, q) == (3., 3)) and s in [.1, .3, .5, .7, .9]:
                    second.append(curvature(a, q, s, ratio, par))
                    slopes.append(slope_test(a, q, s, ratio, par))
                if a <= 4 and s == 0.001:
                    values = problem(a, q, s, ratio, par, data=True)
                    small.append(small_mean(a, q, ratio, s, values))
                    t = s/10
                    start = par+np.log([np.sqrt(10), 10, 1 if ratio else .1, 1])
                    p, _, _ = solve(a, q, t, ratio, start)
                    error = small_mean(a, q, ratio, t,
                                       problem(a, q, t, ratio, p, data=True))
                    assert error < .15*small[-1]
                if a == .5 and s in [.1, .5, .9]:
                    A, B, _, _, b, *_ = problem(a, q, s, ratio, par, data=True)
                    print("R" if ratio else "G", f"s={s}, length={b:.10f}, "
                          f"sharp value={B/A if ratio else B-A:.10f}")
    first, gain = np.max(shift, axis=0)
    print(f"{len(phases)} phase systems, max residual {max(phases):.3g}, "
          f"smallest sampled singular value {min(sigma):.3g}")
    print(f"{len(shift)} two-contact tests, first residual {first:.3g}, "
          f"relative curvature discrepancy {gain:.3g}")
    print(f"{len(second)} one-contact tests, max residual {max(second):.3g}, "
          f"relative slope discrepancy {max(slopes):.3g}")
    print(f"{len(small)} small-mean tests, max normalized error at .001 {max(small):.3g}")
    assert first < 5e-9 and gain < 2e-7
    assert max(second) < 5e-8 and max(slopes) < 1e-7
    assert max(small) < .05


if __name__ == "__main__":
    main()
