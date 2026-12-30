"""Pairs of opposite-sign first levels, with the negative level set to -1.

Gaussian quadratures in the amplitude variable evaluate the two
boundaries. Discretize the singular profile in physical space and
recover finite signed measures from the negative eigenvector. Their
positive edge and mean should converge to the predicted pair.
"""

from dataclasses import dataclass
from math import pi

import numpy as np
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.special import roots_legendre


def solve(f, a, b):
    return brentq(f, a, b, xtol=3e-14, rtol=1e-14)


@dataclass
class Arc:
    r: float
    b: float
    d: float
    phase: float = 0.0


class Problem:
    def __init__(self, ends, T, a=0.5, n=96):
        self.ends = ends
        self.T = T
        self.a = a
        self.c = T / (1 + T)
        self.theta, self.w = roots_legendre(n)
        self.theta = (self.theta + 1) * pi / 4
        self.w *= pi / 4
        if ends == "antiperiodic":
            arc = self.twist()
            self.arcs = [arc, arc]
        elif ends == "periodic":
            arc = self.natural(0.5)
            self.arcs = [arc, arc]
        elif ends == "neumann":
            self.arcs = [self.natural(1)]
        else:
            left, right = ends
            assert min(left, right) >= a

            def build(d):
                return [self.robin(d, b) for b in (left, right)]

            d = solve(
                lambda d: sum(self.length(arc) for arc in build(d)) - 1,
                1.0e-8,
                5.0e3 * T,
            )
            self.arcs = build(d)
        assert abs(sum(self.length(arc) for arc in self.arcs) - 1) < 1.0e-9

    def fields(self, arc, theta):
        """u^2=r^2+(1-r^2)sin^2 theta, and d is the first integral."""
        r, b, d, omega = arc.r, arc.b, arc.d, arc.phase
        c, T, a = self.c, self.T, self.a
        cs = (1 - r * r) * np.cos(theta) ** 2
        sn = (1 - r * r) * np.sin(theta) ** 2
        u2 = r * r + sn
        h = (1 + T) / (1 + T * cs)
        G = T * T * cs / (1 + T * cs)
        if self.ends == "antiperiodic":
            speed2 = a * a * T * u2 + omega**2 * (c * u2 * h) + d
            dx = np.cos(theta) * np.sqrt(G / speed2)
        elif b == 0:
            speed2 = a * a * T * sn
            dx = np.sqrt(cs * G / (T * u2)) / a
        else:
            speed2 = a * a * T * u2 + d
            dx = np.sqrt(sn * cs * G / (u2 * speed2))
        return u2, h, G, speed2, dx

    def length(self, arc):
        return self.w @ self.fields(arc, self.theta)[-1]

    def natural(self, length):
        r = solve(lambda u: self.length(Arc(u, 0, 0)) - length, 1.0e-7, 1 - 1.0e-9)
        return Arc(r, 0, -(self.a**2) * self.T * r * r)

    def robin(self, d, b):
        T = self.T

        def df(r):
            return (b * b - self.a**2) * T * r * r + b * b * r * r / (1 - r * r) - d

        return Arc(solve(df, 0, 1 - 1.0e-10), b, d)

    def twist(self):
        def profile(omega):
            def width(e):
                return self.length(Arc(0, 0, e, omega)) - 0.5

            return Arc(0, 0, solve(width, 1.0e-12, 20 * (1 + self.T)), omega)

        def phase(omega):
            arc = profile(omega)
            _, h, _, _, dx = self.fields(arc, self.theta)
            return omega * (self.w @ (h * dx)) - pi / 2

        return profile(solve(phase, 0, pi))

    def values(self):
        # The two expressions evaluate the variational minimum
        # and the mean of the functional made from the other modulus.
        action = mean = 0
        T, c = self.T, self.c
        for arc in self.arcs:
            u2, h, G, Q, dx = self.fields(arc, self.theta)
            action += arc.b * (T * arc.r**2 - 1) + self.w @ (
                dx * (Q + self.a**2 * (T * u2 - 1) - arc.phase**2 * h)
            )
            mean += -arc.b + self.w @ (
                dx * (c * c * u2 * h * h * Q / G - self.a**2 - arc.phase**2 * h * h)
            )
        return action, mean

    def profile(self, arc, N):
        t = np.linspace(0, pi / 2, N + 1)
        _, h, *_ = self.fields(arc, t)
        grid = t[:-1, None] + self.theta[None, :] / N
        dx = self.fields(arc, grid)[-1] @ self.w / N
        return dx, 1 / np.sqrt(h)

    def discrete(self, N):
        """Exact piecewise free interpolation at the chosen sites.
        For the twisted sign use a conserved discrete phase current."""
        dx, v = self.profile(self.arcs[0], N)
        bnd = self.ends in ("periodic", "antiperiodic")
        twist = self.ends == "antiperiodic"
        if len(self.arcs) > 1:
            dr, vr = self.profile(self.arcs[1], N)
            dx = np.r_[dx, dr[::-1]]
            v = np.r_[v, vr[-2::-1]]
        a = self.a
        C = a / np.tanh(a * dx)
        D = a / np.sinh(a * dx)
        K = np.diag(np.r_[C, 0] + np.r_[0, C]) - np.diag(D, 1) - np.diag(D, -1)
        if bnd:
            K[0, 0] += K[-1, -1]
            K[0, -2] = K[-2, 0] = D[-1] * (1 if twist else -1)
            K = K[:-1, :-1]
            phase = np.zeros(len(v))
            if twist:
                capacities = 1 / (D * v[1:] * v[:-1])
                current = solve(
                    lambda p: np.sum(np.arcsin(p * capacities)) - pi,
                    0,
                    0.999 / max(capacities),
                )
                phase[1:] = np.cumsum(np.arcsin(current * capacities))
            f = (v * np.exp(1j * phase))[:-1]
        else:
            K[0, 0] += self.arcs[0].b
            K[-1, -1] += self.arcs[-1].b
            f = v
        mass = -(K @ f) / f
        assert np.max(abs(mass.imag)) < 1.0e-7
        mass = mass.real
        spec = eigh(np.diag(mass), K, eigvals_only=True)
        assert abs(spec[0] + 1) < 2.0e-7
        return sum(mass), spec[-1], np.sum(abs(mass))


def main():
    for ends in ["neumann", "periodic", "antiperiodic", (0.6, 0.8)]:
        T = solve(lambda u, ends=ends: Problem(ends, u).values()[0], 1.0, 8.0)
        print("threshold", ends, f"{T:.12f}")
        for t in (1.0, T, 1.25 * T):
            P = Problem(ends, t)
            L, S = P.values()
            LL = Problem(ends, t, n=144).values()[0]
            print(
                "pair",
                round(t, 7),
                "boundary",
                round(L, 8),
                "residual",
                abs(S - L),
                abs(LL - L),
            )
            assert max(abs(S - L), abs(LL - L)) < 2.0e-12
            previous = None
            for N in (24, 48, 96, 192):
                s, x, cost = P.discrete(N)
                if previous:
                    ds, dt, r = previous
                    assert 0 < abs(s - L) < 0.6 * ds and 0 < abs(x - t) < 0.6 * dt
                    assert 1.8 * r < cost < 2.2 * r
                previous = abs(s - L), abs(x - t), cost
                print(N, round(s - L, 9), round(x - t, 8), round(cost, 4))
        print()


if __name__ == "__main__":
    main()
