"""Maximal gap and ratio at high mean under a sup norm cap.

Use a hyperbolic coordinate on the active interval to integrate the
matching equations. Compare with direct spatial propagation and with
a separately optimized constant interval. Tests use floating point.
"""
from dataclasses import dataclass

import numpy as np
from mpmath import mp
from scipy.integrate import solve_ivp

from full_mean import advance, nodes


@dataclass
class Problem:
    a: mp.mpf
    q: int
    ratio: bool

    @property
    def z(self):
        return self.a**2

    @property
    def t(self):
        return (mp.pi*self.q)**2

    @property
    def B0(self):
        return self.z+self.t

    def kappa(self, A, B):
        return mp.mpf(1) if self.ratio else A/B

    def value(self, A, B):
        return B/A if self.ratio else B-A

    def constants(self):
        z, t, B = self.z, self.t, self.B0
        k = self.kappa(z, B)
        h = 2*t/(2*B-k*z)
        C = (2*B-k*z)*(B/z if self.ratio else B)
        H = 2*(1-h)*k*t*z*h/(2*B-k*z)
        return h, C, H


def system(prob, delta, params, order=20, data=False):
    A, B, g, scale = params
    z = prob.z
    slope = mp.sqrt(z*(B-A))
    upper = delta*scale
    coefficient = z*(1-g)*(B-g*A)

    def state(x):
        S, U = mp.sinh(x), mp.cosh(x)
        M = mp.sqrt(1+g*S**2)
        D = B*(1-g)+g*(B-A)*U**2
        dt = mp.sqrt(D)/(slope*M)
        return U, M, S/dt, g*S*U/(M*dt), dt, coefficient/D**2

    length = mu = my = deficit = mp.mpf(0)
    for x, w in nodes(mp.dps, order):
        U, M, _, _, dt, V = state(upper*x)
        dx = dt*w*upper
        length += dx
        deficit += (1-V)*dx
        mu += V*U**2*dx
        my += V*M**2*dx

    u, y, du, dy, _, last = state(upper)
    _, du, I = advance(u, du, A, z, 1-length, 1)
    _, dy, J = advance(y, dy, B, z, 1-length, 1)
    mu += I
    my += J
    if data:
        return length, mu, my, state(0)[5], last
    return du, dy, g*mu-prob.kappa(A, B)*my, deficit/delta-1


def optimal(prob, delta):
    B = prob.B0
    z = prob.z
    h, _, _ = prob.constants()
    g = prob.kappa(z, B)/2
    scale = mp.sqrt(z*prob.t/(B-g*z))/h
    first = (z*(1+delta), B*(1+2*delta), g, scale)
    par = mp.findroot(lambda *p: system(prob, delta, p), first, tol=mp.mpf("1e-74"))
    check = system(prob, delta, par, order=30)
    length, mu, my, v0, v1 = system(prob, delta, par, data=True)
    assert max(map(abs, check)) < mp.mpf("1e-65")
    assert 0 < v1 < v0 < 1 and 0 < length < 1
    return par[0], par[1], length, mu, my, v0, v1


def blocks(prob, delta, params):
    A, B, j = params
    l = delta/j

    def mode(E):
        u, du, n = advance(mp.mpf(1), mp.mpf(0), E, prob.z, l, 1-j)
        _, slope, last = advance(u, du, E, prob.z, 1-l, 1)
        return slope, (n-l*u**2)/((1-j)*n+last)

    da, U = mode(A)
    db, Y = mode(B)
    return da, db, (Y-prob.kappa(A, B)*U)/l**3


def constant(prob, delta, A, B, height=None):
    h, _, _ = prob.constants()
    if height is None:
        x, y, j = mp.findroot(lambda *p: blocks(prob, delta, p),
                              (A, B, h), tol=mp.mpf("1e-74"))
        assert max(map(abs, blocks(prob, delta, (x, y, j)))) < mp.mpf("1e-64")
    else:
        j = height
        x, y = mp.findroot(lambda x, y: blocks(prob, delta, (x, y, j))[:2],
                           (A, B), tol=mp.mpf("1e-74"))
    assert delta < j <= 2
    return x, y, delta/j


def expansion(prob, delta, j):
    z, t, B = prob.z, prob.t, prob.B0
    U = 4*B-B**2/t
    A3 = z-z*z+4*z**3/45+2*z*z/(3*j)
    B3 = (2-B/t)*U+B**3/t**2-2*B*(j*B-t)**2/(3*t*j*j)
    return (z+z*delta+(z-z*z/3)*delta**2+A3*delta**3,
            B+2*B*delta+U*delta**2+B3*delta**3)


def corrections(prob, delta, solution):
    h, C, H = prob.constants()
    A, B, b, *_ = solution
    a, c, l = constant(prob, delta, A, B)
    x, y, _ = constant(prob, delta, A, B, mp.mpf(2))
    A3, B3 = expansion(prob, delta, h)
    value = prob.value(A, B)
    gain = value-prob.value(a, c)
    width = (l-b)/(b**3*2*H/(15*h))
    seventh = gain/(4*C*H**2*b**7/1575)
    cubic = (value-prob.value(x, y))/(C*h/3*(mp.mpf("0.5")-1/h)**2*delta**3)
    assert gain > 0 and b < l
    return (b*h/delta-1, width-1, seventh-1, cubic-1,
            (A-A3)/(prob.z*delta**3), (B-B3)/(prob.B0*delta**3), gain)


def spatial(prob, delta, solution):
    """Rebuild the contact in x from the differentiated switching test."""
    A, B, b, mu, my, v0, v1 = map(float, solution)
    z = float(prob.z)
    k = float(prob.kappa(A, B))

    def weight(y):
        u, du, v, dv = y[:4]
        return (dv**2-k*du**2+z*(v*v-k*u*u))/(B*v*v-k*A*u*u)

    def rhs(_, y, active):
        u, du, v, dv = y[:4]
        V = weight(y) if active else 1.
        return [du, (z-A*V)*u, dv, (z-B*V)*v, V*u*u, V*v*v, 1-V]

    def integrate(f, left, right, initial):
        sol = solve_ivp(f, (left, right), initial, method="DOP853",
                        dense_output=True, rtol=2e-13, atol=3e-15)
        assert sol.success
        return sol

    start = [1/np.sqrt(mu), 0., 1/np.sqrt(my), 0., 0., 0., 0.]
    first = integrate(lambda x, y: rhs(x, y, True), 0., b, start)
    last = integrate(lambda x, y: rhs(x, y, False), b, 1., first.y[:, -1])
    uu, du, vv, dv, nu, ny, mass = last.y[:, -1]
    errors = [du, dv, nu-1, ny-1, mass-float(delta), weight(start)-v0,
              weight(first.y[:, -1])-v1]
    grid = first.sol(np.linspace(0., b, 101))
    errors.extend(grid[2]**2-k*grid[0]**2-(start[2]**2-k*start[0]**2))
    assert np.all(weight(grid) > 0) and np.all(weight(grid) < 1)
    # The reflected two halves, each compressed to length 1/2, give a
    # periodic weight at 2a. Propagate the even solutions around the circle.
    def field(x, y, mode):
        V = weight(first.sol(2*x if mode == 1 else 2-2*x)) if mode else 1.
        u, p, v, r = y
        return [p, 4*(z-A*V)*u, r, 4*(z-B*V)*v]

    state = np.array(start[:4])
    for left, right, mode in [(0., b/2, 1), (b/2, 1-b/2, 0), (1-b/2, 1., -1)]:
        trial = integrate(lambda x, y: field(x, y, mode), left, right, state)
        state = trial.y[:, -1]
    errors.extend(state-np.array(start[:4]))
    # On the folded interval the odd mode of the same cluster is
    # Dirichlet at the two ends. Check a sign change below the even one.
    def odd(E):
        def active(x, s):
            return [s[1], (z-E*weight(first.sol(x)))*s[0]]
        w, dw = integrate(active, 0., b, [0., 1.]).y[:, -1]
        omega = np.sqrt(E-z)
        return w*np.cos(omega*(1-b))+dw*np.sin(omega*(1-b))/omega

    F = float(prob.B0)
    eps = float(delta)
    assert F*(1+eps) < B and odd(F*(1-eps))*odd(F*(1+eps)) < 0
    return max(abs(x) for x in errors)


def at_sites(a, q, circle, delta, shares):
    """Transfer for a union of saturated intervals at the antinodes."""
    z = a*a
    b = z+(q*mp.pi)**2
    step = mp.mpf(1)/q
    assert len(shares) == q+1 and sum(shares) > 0
    fractions = [mp.mpf(p)/sum(shares) for p in shares]
    if circle:
        assert fractions[-1] == 0
    arcs = []
    end = mp.mpf(0)
    for j, mass in enumerate(fractions):
        if not mass:
            continue
        width = delta*mass/2
        left = j*step-width/2
        if j == 0:
            left = 0
        if j == q:
            left = 1-width
        if circle:
            left = (j+mp.mpf("0.5"))*step-width/2
        assert left >= end
        arcs.extend([(left-end, 1), (width, -1)])
        end = left+width
    arcs.append((1-end, 1))

    def residual(E):
        u, v, p, s = 1, 0, 0, 1
        for l, sign in arcs:
            if l:
                u, v, _ = advance(u, v, E, z, l, sign)
                if circle:
                    p, s, _ = advance(p, s, E, z, l, sign)
        return (u-1)*(s-1)-p*v if circle else v

    A = mp.findroot(residual, z*(1+delta), solver="newton")
    B = mp.findroot(residual, b*(1+2*delta), solver="newton")
    assert z < A < z*(1+2*delta)
    assert b*(1+delta) < B < b*(1+3*delta)
    assert abs(residual(A))+abs(residual(B)) < mp.mpf("1e-44")
    loss = mp.mpf(0)
    if not circle:
        loss += sum(m*j*step*(1-j*step) for j, m in enumerate(fractions))
    for j in range(q+1):
        for i in range(j):
            d = (j-i)*step
            loss += fractions[i]*fractions[j]*d*(1-d if circle else 1)
    D2 = mp.mpf(1)/(12 if circle else 3)-loss
    eA = ((A-z*(1+delta))/delta**2-(z-z*z*D2))/z
    eB = ((B-b*(1+2*delta))/delta**2-(4*b-b*b/(b-z)))/b
    return max(abs(eA), abs(eB))


def selection():
    with mp.workdps(56):
        for d in ["0.0001", "0.000001", "0.00000001"]:
            errs = []
            delta = mp.mpf(d)
            for q, circle in [(3, False), (4, True)]:
                for shares in [[1]+[0]*q, [0, 1]+[0]*(q-1), list(range(1, q+1))+[0],
                               [1]+[0]*(q-2)+([2, 0] if circle else [0, 2])]:
                    errs.append(at_sites(mp.mpf(3), q, circle, delta, shares))
            assert max(errs) < 19*delta
            print("second-order selection", d, mp.nstr(max(errs), 6))


def main():
    selection()
    with mp.workdps(99):
        for d in ["0.002", "0.00008", "0.0000001"]:
            delta = mp.mpf(d)
            rows, residuals = [], []
            for a, q in [("0.5", 1), ("2", 1), ("4", 2), ("3", 3), ("10", 1)]:
                for ratio in [True, False]:
                    prob = Problem(mp.mpf(a), q, ratio)
                    solution = optimal(prob, delta)
                    rows.append(corrections(prob, delta, solution))
                    residuals.append(spatial(prob, delta, solution))
            errors = [max(map(abs, col)) for col in zip(*rows)]
            bounds = [35, 100, 220, 90, 32000, 23000]
            assert all(err < limit*delta for err, limit in zip(errors, bounds))
            assert max(residuals) < 1e-9
            print(f"delta={d} max normalized errors in length, length correction, "
                  "gain, step cost, cubic A, cubic B",
                  *[mp.nstr(err, 7) for err in errors[:-1]])
            print(f"min gain {mp.nstr(min(row[-1] for row in rows), 7)}, "
                  f"max ODE residual {max(residuals):.3g}")


if __name__ == "__main__":
    main()
