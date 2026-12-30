"""Test the short-interval construction at the open ratio threshold.

Use the extremal direction only to build the log derivative. Shoot
the ordinary equation with the resulting density, without using the
projective ODE to locate the perturbed eigenvalues.
"""
from dataclasses import dataclass
from functools import lru_cache
from math import pi, sqrt

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import roots_legendre

from angles import Ends, coordinates, threshold
from forward import controls


@lru_cache(maxsize=4)
def nodes(order):
    t, w = roots_legendre(order)
    return (t+1)/2, w/2


@dataclass
class Ramp:
    length: float
    left: float
    right: float

    def profile(self, t):
        return (self.length+0*t, self.left+(self.right-self.left)*t,
                self.right-self.left+0*t, 0*t, 0*t)


@dataclass
class Arc:
    ends: Ends
    ratio: float
    d: float
    start: float
    stop: float

    def profile(self, t):
        width = self.stop-self.start
        theta = self.start+width*t
        p, speed, w = controls(self.ends, self.ratio, self.d, theta)
        dx = width/speed
        dp = dx*(self.ends.a**2-w-p*p)
        # One continuous correction vanishing at the joins.
        cut = np.sin(pi*t)**2
        c = np.sin(2*theta)*cut
        dc = 2*width*np.cos(2*theta)*cut+pi*np.sin(2*theta)*np.sin(2*pi*t)
        return dx, p, dp, c, dc


def repair(case, T, d, a, b, start, end, pole):
    t, w = nodes(88)
    dx, dp, _ = coordinates(case, T, a+(b-a)*t, w*(b-a), d)
    length = dx.sum()
    if not pole:
        return [Ramp(length, start, end)]
    # Match the integral of p^2 on this half of a pole interval.
    assert start == 0 or end == 0
    z = start+end
    disc = 48*dp.sum()/length-7*z*z
    assert disc > 0
    mid = (-z+np.sign(z)*sqrt(disc))/4
    return [Ramp(length/2, start, mid), Ramp(length/2, mid, end)]


def construct(case, T, d, delta):
    lo, hi = case.angles(T)
    poles = pi/2+np.arange(case.n)*pi
    cuts = np.r_[lo, poles[1:-1], hi]
    pieces = []
    for j, (a, b) in enumerate(zip(cuts[:-1], cuts[1:])):
        left_pole = j > 0 or case.left == 0
        right_pole = j+2 < case.n or case.right == 0
        x = a+(delta**(1/3) if left_pole else delta)
        y = b-(delta**(1/3) if right_pole else delta)
        assert x < y
        arc = Arc(case, T, d, x, y)
        p, q = arc.profile(0.)[1], arc.profile(1.)[1]
        pieces += repair(case, T, d, a, x, 0. if left_pole else case.left, p, left_pole)
        pieces.append(arc)
        pieces += repair(case, T, d, y, b, q, 0. if right_pole else -case.right, right_pole)
    t, w = nodes(188)
    total = A = B = C = 0.
    for part in pieces:
        dx, p, _, f, _ = part.profile(t)
        total += w@dx
        A += w@(dx*f*f)
        B += w@(dx*f*p)
        C += w@(dx*p*p)
    assert abs(total-1) < 3.e-10
    diff = case.budget-delta-C
    assert B > 0
    offset = diff/(B+sqrt(B*B+A*diff))
    return pieces, offset


def density(part, t, a, offset):
    dx, p, dp, f, df = part.profile(t)
    return dx, a*a-(dp+offset*df)/dx-(p+offset*f)**2


def test_spectrum(case, pieces, offset, T, delta):
    t, w = nodes(218)
    mass, sup = 0., 0.
    norms = np.zeros(3)
    powers = np.array([1., 2., 4.])
    for part in pieces:
        dx, W = density(part, t, case.a, offset)
        mass += w@(dx*W)
        norms += (w*dx)@(np.abs(W[:, None])**powers)
        endpoints = density(part, np.array([0., 1.]), case.a, offset)[1]
        sup = max(sup, np.max(abs(W)), np.max(abs(endpoints)))
    assert abs(mass-delta) < 2.e-9
    values = np.r_[norms**(1/powers), sup]/delta

    def shoot(lam, count=False):
        state = np.array([1., case.left])
        zeros = 0
        for part in pieces:
            def ode(x, s):
                dx, W = density(part, x, case.a, offset)
                return dx*np.array([s[1], (case.a**2-lam*W)*s[0]])
            sol = solve_ivp(ode, (0., 1.), state, method="DOP853",
                            rtol=3.e-12, atol=1.e-13, max_step=.12,
                            events=(lambda x, s: s[0]) if count else None)
            assert sol.success
            if count:
                zeros += len(sol.t_events[0])
            state = sol.y[:, -1]
        val = state[1]+case.right*state[0]
        return (val, zeros) if count else val

    g, z = shoot(1., True)
    assert abs(g) < 3.e-8 and z == 0
    upper = T+delta
    low_value = shoot(T)
    while low_value*shoot(upper) > 0:
        upper = T+2*(upper-T)
        assert upper < T*1.14
    target = brentq(shoot, T, upper, xtol=1e-12)
    residual, z = shoot(target, True)
    assert abs(residual) < 1.e-7 and z == case.n-1
    return target-T, values

def tests(case):
    T, d = threshold(case, order=160)
    shifts, norms = [], []
    for j in [3, 4, 5, 6]:
        delta = 10.**(-j)
        pieces, offset = construct(case, T, d, delta)
        shift, costs = test_spectrum(case, pieces, offset, T, delta)
        assert shift > 0
        shifts.append(shift)
        norms.append(costs)
    special = case.n == 2 and min(case.left, case.right) > 0
    expected = (2 if special else 7/3)-np.array([1., .5, .25, 0.])
    rates = np.log(norms[-1]/norms[-2])/np.log(shifts[-2]/shifts[-1])
    assert np.max(abs(rates-expected)) < .02
    assert abs(shifts[-1]/shifts[-2]*10-1) < .002
    print(f"n={case.n} Robin=({case.left:g},{case.right:g}) "
          f"exponents at 1,2,4,inf {np.round(rates, 5)}")


if __name__ == "__main__":
    for ends in [Ends(.5, 0., 0., 2), Ends(.5, .4, .7, 2), Ends(.5, .4, .7, 3),
                 Ends(.5, 0., .7, 2)]:
        tests(ends)
