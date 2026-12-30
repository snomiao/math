"""Signed Robin ratio near maximal mean.

Solve the continuous contact equations with displaced positive sites.
Compare against independent point-mass transfers on each sign, and
the leading error for k negative sites. All masses here are physical.
"""

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import root
from mpmath import mp
from robin_sites import solve


A, B0, B1 = .5, .6, .8


def initial(n):
    T, x, p = solve(A, B0, B1, n)
    lengths = np.diff(x)
    j = np.argmax(lengths)
    L = lengths[j]
    C = A/np.tanh(A*lengths)
    D = np.r_[B0, C]+np.r_[C, B1]
    degree = np.r_[1, np.full(n-2, 2), 1]
    delta = (T-1)/(T+1)
    alpha = sum(D)*(1-delta)
    b = T*delta/((n-1)*(1-delta))
    u = np.sqrt(b*degree/(2*delta*D))
    m = -b*np.tanh(A*L/2)/A
    R = 2*A*b/np.sinh(A*L)
    H = (T*(u[j]-u[j+1])**2-(u[j]+u[j+1])**2)/(4*np.cosh(A*L/2)**2)
    assert H < 0 < R
    assert (abs(lengths-L) < 1e-8).sum() == 1
    f = u[0]/np.sqrt(-m)
    seed = np.r_[alpha, T, f, f, x[j]+L/2, x[1:-1], p[:-1]]
    return j, seed, alpha*m, -alpha*H/R, alpha**3*H**2/(12*R)


def free(f, g, d):
    c, s = np.cosh(A*d), np.sinh(A*d)
    return c*f+(s/A)*g, A*s*f+c*g


def run(n, j, rho, z, full=False):
    alpha, T, u, v, y = z[:5]
    x = np.r_[0., z[5:n+3], 1.]
    p = np.r_[z[n+3:], 1.-sum(z[n+3:])]
    lam = alpha*np.array([1., T])
    f = np.array([u, v])
    g = B0*f
    res = []

    def contact(t, state):
        loc, u, v, r, s = state
        H = T*v**2-u**2
        R = s**2-r**2+A*A*(v*v-u*u)
        dx = -alpha*rho*H/R
        return dx, r*dx, s*dx, (A*A*dx+alpha*rho)*u, (A*A*dx+alpha*T*rho)*v

    for i in range(n):
        res.append(f[1]**2-f[0]**2+rho)
        avg = g-lam*p[i]*f/2
        if 0 < i < n-1:
            res.append(avg[1]*f[1]-avg[0]*f[0])
        g = g-lam*p[i]*f
        if i == n-1:
            break
        if i == j:
            f, g = free(f, g, y-x[i])
            res.extend([f[1]**2-f[0]**2+1., f[1]*g[1]-f[0]*g[0]])
            ode = solve_ivp(contact, (0., 1.), np.r_[y, f, g], method='DOP853',
                            rtol=1e-13, atol=5e-15, dense_output=full)
            assert ode.success
            y1 = ode.y[0, -1]
            f, g = free(ode.y[1:3, -1], ode.y[3:5, -1], x[i+1]-y1)
        else:
            f, g = free(f, g, x[i+1]-x[i])
    res.extend(g+B1*f)
    if full:
        assert min(p) > 0 and min(np.diff(x)) > 0
        assert max(abs(np.array(res))) < 3e-10
        assert x[j] < y < y1 < x[j+1]
        return x, p, ode.sol
    return np.array(res)


def levels(x, p, nodes, rho, z):
    # Stiffness matrices lose accuracy when the negative sites nearly
    # coincide. Use a separate high-precision shooting computation.
    with mp.workdps(45):
        a = mp.mpf('.5')
        m = -mp.mpf(rho)/len(nodes)
        data = sorted([(mp.mpf(i), mp.mpf(v)) for i,v in zip(x, p)]
                      + [(mp.mpf(i), m) for i in nodes])
        tr = []
        prev = 0
        for i, w in data:
            tr.append((mp.cosh(a*(i-prev)), mp.sinh(a*(i-prev)), w))
            prev = i

        def shoot(t, count=False):
            f, g = mp.mpf(1), mp.mpf('.6')
            zeros = 0
            for c, s, w in tr:
                old = f
                f, g = c*f+s*g/a, a*s*f+c*g
                if count:
                    assert f != 0
                    zeros += int(f*old < 0)
                g -= t*w*f
            if count:
                return zeros
            return g+mp.mpf('.8')*f

        alpha = mp.findroot(shoot, z[0])
        beta = mp.findroot(shoot, z[0]*z[1])
        assert 0 < alpha < beta
        assert shoot(alpha, True) == 0 and shoot(beta, True) == len(x)-1
        return beta/alpha


def main():
    for n in (2, 3, 6):
        j, seed, slope, d, coeff = initial(n)
        print(f"n={n} gap={j+1} width/rho -> {d:.10g}, loss coefficient -> {coeff:.10g}")
        for rho in (.005, .0025, .00125):
            z = root(lambda y: run(n, j, rho, y), seed, tol=1e-12).x
            x, p, Q = run(n, j, rho, z, True)
            assert abs((z[1]-seed[1])/(rho*slope)-1) < 6*rho
            assert abs((Q(1)[0]-Q(0)[0])/(d*rho)-1) < 6*rho
            # Ordered mid-quantiles. For these trials the continuum
            # theorem predicts the same leading error as for the
            # optimum over all locations and weights on k sites.
            factors = []
            for k in (1, 2, 4, 8):
                nodes = Q((np.arange(k)+.5)/k)[0]
                t = levels(x, p, nodes, rho, z)
                factors.append(float((t-z[1])*k**2/(rho**3*coeff)))
            print(f"rho={rho:g} loss/(coefficient*rho^3/k^2)", *[round(t, 5) for t in factors])
            assert max(abs(np.array(factors)-1)) < .02


if __name__ == "__main__":
    main()
