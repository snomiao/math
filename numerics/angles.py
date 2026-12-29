"""Ground-state ratio threshold with a nonnegative mean.

Quadrature in the projective angle gives an optimal L2 control. Step
approximations of that control are checked by independent exact segment
transfers. Positive levels start at one in this file.
"""
from dataclasses import dataclass
from math import atan, atan2, cos, exp, pi, sin, sqrt

import numpy as np
from scipy.optimize import brentq, least_squares
from scipy.special import expit, roots_legendre


@dataclass(frozen=True)
class Ends:
    a: float
    left: float
    right: float
    n: int

    @property
    def budget(self):
        return self.a**2 + self.left + self.right

    def angles(self, T):
        return (pi/2 + atan((T-1)*self.left),
                pi/2 - atan((T-1)*self.right) + (self.n-1)*pi)


def panels(bounds, order, midpoint=False):
    lo, hi = bounds
    inner = np.arange(1, int(2*hi/pi)+1)*(pi/2)
    cuts = np.r_[lo, inner[(inner > lo+1e-14) & (inner < hi-1e-14)], hi]
    if midpoint:
        x = (np.arange(order)+.5)/order
        w = np.full(order, 1/order)
    else:
        t, weights = roots_legendre(order)
        x, w = (1+t)/2, weights/2
    d = np.diff(cuts)
    return (cuts[:-1, None]+d[:, None]*x).ravel(), (d[:, None]*w).ravel()


def coordinates(case, T, angles, weights, d):
    """dx, p^2 dx and p dx in the maximizing direction."""
    S, C = np.sin(angles), np.cos(angles)
    x = C*C+(T-1)*case.a**2*S*S
    y = T*(T-1)*S*S/d
    b = T*S*C/sqrt(d)
    gap = np.hypot(x-y, 2*b)
    H = .5*(x+y+gap)
    # The rank-one projector (I + traceless_part / radius)/2.
    small = 2*b*b/(gap*(gap+abs(x-y)))
    first = np.where(x >= y, 1-small, small)
    second = np.where(x >= y, small, 1-small)
    w = weights/H
    return w*first, w*second/d, w*b/gap/sqrt(d)


def envelope(case, T, order):
    angles, weights = panels(case.angles(T), order)

    def integral(log_d):
        dx, energy, _ = coordinates(case, T, angles, weights, exp(log_d))
        return dx.sum(), energy.sum()

    def stationary(log_d):
        length, energy = integral(log_d)
        return energy-case.budget*length

    d = brentq(stationary, -28., 28., xtol=1e-13)
    length, energy = integral(d)
    assert abs(energy/length-case.budget) < 1e-10*case.budget
    return length, exp(d)


def threshold(case, order=128):
    T = brentq(lambda t: envelope(case, t, order)[0]-1,
               1.0005, 1e4, xtol=2e-12)
    return T, envelope(case, T, order)[1]


def midpoint_control(case, T, d, order):
    th, weights = panels(case.angles(T), order, midpoint=True)
    dx, energy, p_dx = coordinates(case, T, th, weights, d)
    control = p_dx/dx
    assert np.max(abs(energy-control**2*dx)) < 1e-11
    dx /= dx.sum()
    control *= sqrt(case.budget/(control**2 @ dx))
    return dx, control


def transfer(case, T, steps, control):
    """Propagate (u,v) by exp(dx*matrix), keeping positive angle lifts."""
    lo, hi = case.angles(T)
    u, v = sin(lo), cos(lo)
    angle = lo
    A, B = (T-1)*case.a**2, T*(T-1)
    for h, p in zip(steps, control):
        k = sqrt(abs(T*p*p-A))
        z = k*h
        if T*p*p > A:
            C, S = np.cosh(z), np.sinh(z)/k
        elif k > 0:
            C, S = cos(z), sin(z)/k
        else:
            C, S = 1., h
        U = C*u+S*(v+T*p*u)
        V = C*v-S*((A+B*p*p)*u+T*p*v)
        theta = atan2(U*v-u*V, U*u+V*v)
        assert abs(theta) < .6
        angle += theta
        u, v = U, V
    return angle-hi


def upper_candidate(a, q, order=128, initial=None):
    """Solve the three equations for a double periodic level."""
    t, w = roots_legendre(order)
    s = np.sin((t+1)*pi/4)**2
    w = w*pi/4

    def residual(x):
        low, high, tau = expit(x[0]), 1+exp(x[1]), exp(x[2])
        z = low+(1-low)*s
        d = w*2*np.sqrt(tau/(tau+z))/np.sqrt(high-z)
        I = d @ (1-z)
        J = d @ ((1-z)/z)
        K = d @ ((z-low)*(high-z)/(tau+z))
        return [I*(q+1)/(a*sqrt(tau))-1, sqrt(low*high)*J*(q+1)/(q*pi)-1, K/I-1]

    if initial is None:
        initial = [-2., np.log(1+q/a), np.log((q+1)*pi/a)]
    res = least_squares(residual, initial, xtol=1e-13, ftol=1e-13, gtol=1e-13,
                        max_nfev=1000, bounds=(-28, 30))
    assert res.success and np.max(np.abs(res.fun)) < 1e-10
    return expit(res.x[0]), 1+exp(res.x[1]), 1+exp(res.x[2])


def triangle_solver(a, q, order=160):
    """Solve the decoupled monotone equations in x, y, L."""
    t, w = roots_legendre(order)
    s = np.sin((t+1)*pi/4)**2
    w = w*pi/2
    target = a/(q+1)

    def length(x, y):
        return w @ ((1-s)/np.sqrt((x+s)*(1+y-s)))

    def energy(x, y):
        return w @ (s*np.sqrt(1+y-s)/(x+s)**1.5)

    def balance(log_x, ret_y=False):
        x = exp(log_x)
        y = brentq(lambda j: energy(x, j)-length(x, j), 0., (100+x)**2)
        if ret_y:
            return y
        return length(x, y)-target

    lx = brentq(balance, -12., 12., xtol=1e-13)
    x = exp(lx)
    y = balance(lx, True)
    # Substitute tan(phi) = sqrt(L/(1+L))*tan(t), removing the Cauchy factor.
    def angle(L):
        z = L*s/(L+1-s)
        f = (1-z)/np.sqrt((x+z)*(1+y-z))
        return sqrt((1+L+y)*(x-L))/(1+L)*(w @ f)

    L = brentq(lambda t: angle(t)-q*pi/(q+1), 0., x, xtol=1e-14)
    return L/(1+L), 1+y/(1+L), 1+(x-L)/(1+L)


def upper_transfer(a, q, solution, order):
    """Recover the entire cell matrix from step controls of the exact budget."""
    low, high, T = solution
    tau = T-1
    A, B = a*a*tau, T*tau
    z = low + (1-low)*np.sin((np.arange(order)+.5)*pi/(2*order))**2
    w = (1-z)*np.sqrt(tau/(tau+z))/np.sqrt(high-z)
    steps = w/(2*(q+1)*w.sum())
    p = a*np.sqrt((z-low)*(high-z)/((tau+z)*(1-z)))
    p *= a/sqrt(2*(q+1)*(p*p @ steps))
    steps = np.r_[steps, steps[::-1]]
    p = np.r_[p, -p[::-1]]
    assert abs((p*p @ steps)*(q+1)-a*a) < 1e-11
    k = np.sqrt((T*p*p-A).astype(complex))
    c = np.cosh(steps*k).real
    s = (np.sinh(steps*k)/k).real
    mats = np.stack((c+T*s*p, s, -s*(A+B*p*p), c-T*s*p), axis=1).reshape(-1, 2, 2)
    # Columns are the two independent null solutions in (u,v) coordinates.
    d = np.diag([sqrt(low), sqrt(A*high)])
    matrix = d
    for m in mats:
        matrix = m @ matrix
    phi = q*pi/(q+1)
    rotation = np.array([[cos(phi), sin(phi)], [-sin(phi), cos(phi)]])
    return np.max(abs(np.linalg.solve(d, matrix)-rotation))


def periodic_checks():
    print("a, q          lower          upper        min R^2   transfer residuals")
    for a in (.5, 2., 5.):
        for q in (2, 4, 6):
            lower = threshold(Ends(a, 0, 0, q+1))[0]
            candidate = upper_candidate(a, q)
            refined = upper_candidate(a, q, 220)
            assert np.max(np.abs(np.subtract(candidate, refined))) < 1e-8
            nested = triangle_solver(a, q)
            assert np.max(np.abs(np.subtract(candidate, nested))) < 1e-8
            low, high, T = candidate
            assert 0 < low < 1 < high and lower < T < sqrt(1+(q*pi/a)**2)
            errors = [upper_transfer(a, q, candidate, n) for n in (2048, 8192)]
            print(f"{a:4.1f} {q}   {lower:13.9f}  {T:13.9f}  {low:11.8f}   "
                  f"{errors[0]:.2e} {errors[1]:.2e}")
            assert errors[1] < 5e-6 and errors[1] < max(1e-10, .2*errors[0])


def main():
    print("a, endpoints, n               ratio      d       transfer residuals")
    for case in [Ends(.5, 0, 0, n) for n in (2, 3, 6)]+[
            Ends(.5, .4, .7, 2), Ends(.5, 0, .7, 4), Ends(2., 1., 2., 3)]:
        T, d = threshold(case)
        Tf, df = threshold(case, 224)
        assert abs(T-Tf) < 1e-8 and abs(d-df) < 1e-8
        errors = []
        for order in (2048, 8192):
            steps, control = midpoint_control(case, T, d, order)
            errors.append(abs(transfer(case, T, steps, control)))
        print(f"{case.a:4.1f}  ({case.left:.1f},{case.right:.1f})  {case.n}   "
              f"{T:15.10f} {d:9.5f}   {errors[0]:.2e} {errors[1]:.2e}")
        assert errors[1] < 5e-5
        assert errors[1] < max(1e-10, .2*errors[0])


if __name__ == "__main__":
    main()
    periodic_checks()
