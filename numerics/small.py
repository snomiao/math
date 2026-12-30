"""Small positive backgrounds for the reflected principal bounds.

The free-mean calculation uses two coordinate charts meeting at a
moving zero. The fixed-mean calculation uses a ground normalization
that stays regular at zero mean. All checks are in floating point.
"""
from math import pi, sqrt

import numpy as np
from scipy.integrate import cumulative_simpson, simpson, solve_bvp
from scipy.optimize import brentq
from scipy.special import beta as beta_fn, betainc, betaincinv, roots_legendre


def limit_free(nu):
    power = 2*nu+2
    t = 1/power
    K = t*beta_fn(t, .5)
    C = (nu+2)**(nu/(nu+1))
    s = C*t*beta_fn((2*nu+1)*t, .5)/K
    M = C/(nu+2)
    B = (nu+1)*K**2/C
    P = t*beta_fn(3*t, .5)/(K*M)
    omega = M/(s*s*B)
    zero = sqrt(omega)/K
    negative = C*omega**(nu+.5)*beta_fn(.5, 1+nu)/(2*K)
    return K, C, s, M, B, P, omega, zero, negative


def free(nu, z):
    K, C, s, M, B, P, omega, zero, negative = limit_free(nu)
    power = 2*nu+2
    p = 1+1/nu
    t = 1/power
    root = sqrt(z)
    chart = 4

    def limiting(x):
        value = betaincinv(t, .5, x)
        y = value**t
        dy = K*np.sqrt(1-value)
        m = s*betainc((2*nu+1)*t, .5, value)
        n = betainc(1+t, .5, value)
        return np.vstack((np.ones_like(y), x-m/s, y, dy, n, m, M*n))

    def density(V, Y, c, omega):
        h = Y*Y-z*omega*V*V
        return c*np.sign(h)*np.abs(h)**nu

    def ode(x, state, pars):
        a, b, c, om, d = pars
        h = root*d
        flow = []
        for q, length in zip(np.split(state, 2), (-h, 1-h)):
            V, R, Y, D = q[:4]
            w = density(V, Y, c, om)
            g = np.vstack((z*R, (1-a*w)*V, D, (z-b*w)*Y,
                           abs(w)**p, w*V*V, w*Y*Y))
            flow.append(g*(length*chart*x**(chart-1)))
        return np.vstack(flow)

    def boundary(join, ends, pars):
        a, b, c, om, d = pars
        left, right = np.split(ends, 2)
        return np.r_[join[:7]-join[7:], join[2]/root-sqrt(om)*join[0],
                     left[0]-1, left[1:3], left[4:],
                     right[1], right[2]-1, right[3], right[4]-1,
                     om*b*right[5]-a*right[6]]

    q = np.linspace(0., 1., 151)
    h = root*zero
    initial = np.vstack((limiting(h*(1-q**chart)), limiting(h+(1-h)*q**chart)))
    sol = solve_bvp(ode, boundary, q, initial, p=np.array([1/s, B, C, omega, zero]),
                    tol=4e-9, max_nodes=9000)
    assert sol.success, sol.message
    a, b, c, om, d = sol.p
    # Separate quadrature on the two sides of the moving zero.
    nodes, weights = roots_legendre(160)
    nodes = (nodes+1)/2
    weights = weights*chart*nodes**(chart-1)/2
    left, right = np.split(sol.sol(nodes), 2)
    low = density(left[0], left[2], c, om)
    high = density(right[0], right[2], c, om)
    h = root*d
    # At the closest quadrature points the fourth power of the
    # coordinate is smaller than machine epsilon. Test the smooth
    # switching variable there and the actual sign away from the join.
    assert max(left[2]**2/z-om*left[0]**2) < 1e-10
    assert min(right[2]**2/z-om*right[0]**2) > -1e-10
    away = nodes**chart > 1e-8
    assert max(low[away]) < 0 < min(high[away])
    assert weights @ np.maximum(low, 0.) < np.finfo(float).eps
    assert weights @ np.maximum(-high, 0.) < np.finfo(float).eps
    assert abs(h*(weights @ abs(low)**p)+(1-h)*(weights @ abs(high)**p)-1) < 1e-7
    mass = -h*(weights @ low)
    assert a > 0 and b > z*a and d > 0
    return np.array([d/zero, mass/(negative*z**(nu+.5)), ((b-z*a)-B)/(z*(P-1/s))])


def check_free():
    print("free mean: p, z, switch / limit, negative mass / limit, gap change / limit")
    for nu in (1., 3., .5, 1/3):
        for z in [1e-2, 1e-3, 1e-4]:
            ratios = free(nu, z)
            if z == 1e-4:
                assert np.max(abs(ratios-1)) < .0012
            print(f"{1+1/nu:6.3f} {z:9.1e}", *(f"{x:11.7f}" for x in ratios))


def limit_fixed(s):
    """Zero-background quadrature at p=2 in the variable Y=sin(theta)."""
    theta = np.linspace(0., pi/2, 2049)
    y = np.sin(theta)

    def params(eta):
        r = 1/np.sqrt(1+y*y-2*eta)
        K = simpson(r, x=theta)
        w = y*y-eta
        C = sqrt(K/simpson(w*w*r, x=theta))
        return K, C, r/K, C*w

    def test(eta):
        _, _, density, w = params(eta)
        return simpson(density*w, x=theta)-s

    eta = brentq(test, -10., .49999, xtol=1e-14)
    K, C, density, w = params(eta)
    B = 2*K*K/C

    def primitive(f):
        return cumulative_simpson(density*f, x=theta, initial=0.)

    x = primitive(1.)
    I, N, M = primitive(w), primitive(w*w), primitive(w*y*y)
    R = I-s*x
    D = primitive(R*R)
    P = primitive(y*y)[-1]/M[-1]
    a = 1/s if s > 0 else 1/sqrt(D[-1])
    V = -a*primitive(R)
    m = I if s > 0 else 2*primitive(w*V)
    dy = np.cos(theta)/density
    state = np.vstack((V, -a*R, y, dy, I, N, M, m, a*a*D))
    return x, state, np.array([a, B, C, eta, M[-1]/m[-1]]), D[-1], P


def fixed(s, z, ratio, data):
    """Scaled A=t*a, V=1+t*V0. For zero mean use m/t as a variable."""
    t = z if s > 0 else sqrt(z)
    x, state, pars, D, P = data
    a0, B, _, _, delta0 = pars
    pars = pars.copy()
    pars[4] = delta0 if ratio else delta0*(t if s else 1.)*a0/B

    def ode(x, state, pars):
        a, b, c, eta, delta = pars
        u, v, y, dy = state[:4]
        V = 1+t*u
        w = c*(y*y-eta-delta*t*u*(2+t*u))
        dm = w*V*V if s > 0 else w*u*(2+t*u)
        return np.vstack((v, (z/t-a*w)*V, dy, (z-b*w)*y,
                          w, w*w, w*y*y, dm, (v/V)**2))

    def boundary(left, right, pars):
        a, b, c, eta, delta = pars
        I, N, M, m, D1 = right[4:]
        mass = delta*m-M if ratio else delta*b*m-a*(t if s else 1)*M
        ground = (z*D1+a*s-1) if s > 0 else D1-1
        return np.r_[left[:3], left[4:], right[2]-1, right[3],
                     I-s, N-1, ground, mass]

    sol = solve_bvp(ode, boundary, x[::16], state[:, ::16],
                    p=pars, tol=2e-10, max_nodes=10000)
    assert sol.success, sol.message
    a, b = sol.p[:2]
    assert abs(sol.y[1, -1]) < 1e-8
    assert b > z and a > 0
    if ratio:
        return (b/(t*a)-s*B/z)/(s*P+B*D/s)
    return (b-t*a-B)/(z*(P-1/s) if s > 0 else -sqrt(z/D))


def check_fixed():
    print("fixed mean: s, z, observed / predicted gap and ratio corrections")
    for s in (0., .1, .9, limit_free(1.)[2]):
        data = limit_fixed(s)
        for z in (1e-3, 1e-4, 1e-5):
            modes = [fixed(s, z, r, data) for r in ([False, True] if s else [False])]
            if z == 1e-5:
                assert max(abs(v-1) for v in modes) < (.0013 if not s else .00013)
            print(f"{s:8.5f} {z:9.1e}", *(f"{x:12.8f}" for x in modes))


def threshold_data(nu, ratio):
    """First variation in the height variable at the limiting profile."""
    K, C, s, M, B, _, _, _, _ = limit_free(nu)
    h = 2*nu
    t = 1/(h+2)
    x = np.linspace(0., 1., 8193)
    value = betaincinv(t, .5, x)
    y = value**t
    dy = K*np.sqrt(1-value)
    Wp = x-betainc((h+1)*t, .5, value)
    W = cumulative_simpson(Wp, x=x, initial=0.)
    delta = M/s if ratio else 0.
    D = np.empty_like(x)
    D[0] = delta/K**2
    D[1:] = 2*delta*W[1:]/y[1:]**2
    weighted = D*y**(h+1)*dy
    tail = cumulative_simpson(weighted[::-1], x=x, initial=0.)[::-1]
    J = np.empty_like(x)
    J[-1] = nu*D[-1]+1/(B*C)
    J[:-1] = (nu*tail[:-1]+(1-y[:-1]**2)/(2*B*C))/(t*(1-value[:-1]))

    def avg(f, k):
        return simpson(f*y**k, x=x)/simpson(y**k, x=x)

    inv = nu/(nu+1)
    slope = s*(nu*(avg(D, h)-avg(D, h+2))
               -(avg(J, h)-inv*avg(J, h+2)-(1-inv)*avg(J, 0))/2)
    assert slope > 0
    n = betainc(1+t, .5, value)
    m = s*betainc((h+1)*t, .5, value)
    state = np.vstack((W, Wp, y, dy, n, m, M*n, m))
    return x, state, np.array([1/s, B, C, delta]), s, slope


def critical_mean(nu, ratio, z, data):
    """Solve the zero-at-the-node transition with the mean left free."""
    x, profiles, params, s, slope = data
    p = 1+1/nu

    def ode(q, state, pars):
        a, b, c, delta = pars
        W, R, Y, D = state[:4]
        v = 1+z*W
        w = c*np.abs(Y**2-z*delta*W*(2+z*W))**nu
        return np.vstack((R, (1-a*w)*v, D, (z-b*w)*Y, w**p,
                          w*v*v, w*Y*Y, w))*(3*q*q)

    def bc(left, right, pars):
        a, b, c, delta = pars
        norm, m, M = right[4:7]
        mass = delta*m-M if ratio else delta*b*m-z*a*M
        return np.r_[left[:3], left[4:], right[1], right[2]-1,
                     right[3], norm-1, mass]

    q = np.linspace(0., 1., 193)
    guess = np.array([np.interp(q**3, x, v) for v in profiles])
    sol = solve_bvp(ode, bc, q, guess, p=params, tol=3e-10, max_nodes=12000)
    assert sol.success, sol.message
    W, _, Y = sol.sol(q)[:3]
    assert np.all((Y**2-z*sol.p[3]*W*(2+z*W))[1:] > 0)
    return sol.y[-1, -1]


def check_thresholds():
    print("p, predicted slopes G/R, measured slopes G/R")
    for nu in (1., 3., .5, 1/3):
        data = [threshold_data(nu, ratio) for ratio in (False, True)]
        slopes = np.array([item[-1] for item in data])
        s = data[0][-2]
        assert slopes[1] > slopes[0] > 0
        for z in (1e-3, 1e-4):
            gap, ratio = [critical_mean(nu, i, z, d) for i, d in enumerate(data)]
            observed = (s-np.array([gap, ratio]))/z
            print(f"{1+1/nu:6.3f} {z:.0e}", *(f"{v:11.8f}" for v in [*slopes, *observed]))
            assert 0 < ratio < gap < s
            if z == 1e-4:
                assert np.max(abs(observed/slopes-1)) < .00012


if __name__ == "__main__":
    check_free()
    check_fixed()
    check_thresholds()
