"""Check sharp forward asymptotics at almost full positive mean.

Densities are normalized to norm one. The Galerkin branch solves
the first-order optimality system, while the sup-norm tests use
explicit step trials and an independent transfer calculation.
"""
from math import cos, pi, sqrt

import numpy as np
from scipy.optimize import brentq


A = .5
FIRST = A**2
SECOND = A**2 + pi**2
BASE = np.array([SECOND/FIRST, SECOND-FIRST])
AMPLITUDE = np.array([BASE[0], SECOND])


def observables(values):
    x, y = values
    return np.array([y/x, y-x])


def finite_branch(p, deficit, direction, observable, modes, points=256):
    """Iterate the normalized sensitivity with a scalar mean solve."""
    t = (np.arange(points)+.5)/points
    k = np.arange(modes)
    basis = np.cos(pi*t[:, None]*k)*np.sqrt(2/(A**2+(pi*k)**2))
    basis[:, 0] /= sqrt(2)
    weight = np.ones(points)
    nu = 1/(p-1)
    for _ in range(60):
        reciprocal, vec = np.linalg.eigh((basis.T*weight)@basis/points)
        lo, hi = 1/reciprocal[-1], 1/reciprocal[-2]
        u, v = (basis@vec[:, -1])**2, (basis@vec[:, -2])**2
        f = hi**2*v-lo**2*u if observable else hi**2/lo*v-hi*u
        g = -direction*(f-f.mean())/np.max(abs(f-f.mean()))

        def update(s):
            trial = (1+s*g)**nu
            return trial/np.mean(trial**p)**(1/p)

        step = brentq(lambda s: update(s).mean()-1+deficit, 0., .8, xtol=2e-14)
        new = update(step)
        if np.max(abs(new-weight)) < 2e-12:
            break
        weight = new
    else:
        raise AssertionError("feedback did not converge")
    assert np.min(weight) > 0
    assert abs(weight.mean()-1+deficit) < 5e-14
    assert abs(np.mean(weight**p)-1) < 5e-14
    model = 1-direction*2*sqrt(deficit/(p-1))*np.cos(2*pi*t)
    value = observables([lo, hi])[observable]
    return value, np.max(abs(weight-model))


def transfer(z, segments):
    mat = np.eye(2)
    for length, value in segments:
        k = np.sqrt(complex(A**2-z*value))
        c = np.cosh(k*length).real
        s = (np.sinh(k*length)/k).real if k != 0 else length
        mat = np.array([[c, s], [(A**2-z*value)*s, c]])@mat
    return mat


def neumann_steps(deficit, direction):
    length = deficit/2
    side = (1-length)/2
    trial = ([(side, 1), (length, -1), (side, 1)] if direction < 0
             else [(length, -1), (1-length, 1)])
    assert abs(sum(l*w for l, w in trial)-1+deficit) < 1e-14
    levels = [brentq(lambda z: transfer(z, trial)[1, 0], .8*b, 1.2*b,
                     xtol=5e-15) for b in (FIRST, SECOND)]
    return observables(levels)


def fourier_steps(deficit, arcs, modes):
    """Periodic energy compression with exact integration of each arc."""
    k = np.arange(-modes, modes+1)
    diff = k[:, None]-k
    h = np.zeros(diff.shape, dtype=complex)
    assert abs(sum(m for _, m in arcs)-1) < 1e-14
    for center, mass in arcs:
        length = deficit*mass/2
        h -= (2*length*np.sinc(length*diff)
              * np.exp(-2j*pi*center*diff))
    assert abs(h[0, 0]+deficit) < 1e-15
    b = 1/np.sqrt(A**2+(2*pi*k)**2)
    matrix = b[:, None]*(np.eye(len(k))+h)*b
    levels = 1/np.linalg.eigvalsh(matrix)[::-1][:5]
    return observables(levels[[1, 3]])


def check_divisibility():
    """The two relevant moduli of the deficit probability are 1/sqrt(2),0."""
    rng = np.random.default_rng(481)
    for q, k in [(2, 4), (2, 6), (3, 9), (3, 5)]:
        centers = (np.array([1, -1])/(4*k) if k % q == 0
                   else np.arange(q)/q)
        z = np.exp(2j*pi*np.outer([q, k], centers)).mean(axis=1)
        optimum = cos(pi*q/(2*k)) if k % q == 0 else 1.
        assert abs(abs(z[0])-optimum) < 1e-14 and abs(z[1]) < 1e-14
        for _ in range(250):
            weights = rng.dirichlet(np.full(7, .3))
            coeff = np.exp(2j*pi*np.outer([q, k], rng.random(7)))@weights
            assert abs(coeff[0])-abs(coeff[1]) <= optimum+1e-13

    lo, hi = A**2+(2*pi)**2, A**2+(4*pi)**2
    base = observables([lo, hi])
    slopes = np.array([base[0]/sqrt(2), base[1]+lo/sqrt(2)])
    arcs = [(1/16, .5), (-1/16, .5)]
    # A common rotation has no effect on either modulus or the spectrum.
    error = []
    for deficit in [.002, .0005, .000125]:
        fine = fourier_steps(deficit, arcs, 48)
        coarse = fourier_steps(deficit, arcs, 24)
        assert np.max(abs(fine-coarse)/base) < 4*deficit**2
        error.append(np.max(abs((fine-base)/deficit/slopes-1)))
    assert error[2] < error[1] < error[0] and error[-1] < .003
    print("periodic mixed moments, relative slope errors", np.array(error))


def separated():
    deficits = np.array([1e-3, 2.5e-4, 6.25e-5, 1.5625e-5])
    for p in [1.5, 2., 4.]:
        worst = np.zeros((len(deficits), 2))
        for i, deficit in enumerate(deficits):
            for direction in [-1, 1]:
                for j in range(2):
                    args = (p, deficit, direction, j)
                    val, err = finite_branch(*args, 24)
                    other, _ = finite_branch(*args, 14)
                    assert abs(val-other) < 1e-9
                    shift = direction*AMPLITUDE[j]*sqrt(deficit/(p-1))
                    worst[i] = np.maximum(worst[i], [abs((val-BASE[j])/shift-1), err])
        assert (np.diff(worst, axis=0) < 0).all()
        assert worst[-1, 0] < .025 and worst[-1, 1] < .0005
        print(f"p={p:g}, relative slope and sup profile errors", worst[-1])
    for direction in [-1, 1]:
        slopes = direction*AMPLITUDE+np.array([0., BASE[1]])
        err = [np.max(abs((neumann_steps(d, direction)-BASE)/d/slopes-1))
               for d in deficits]
        assert err[0] > err[1] > err[2] > err[3] and err[-1] < .0004
        print(f"sup norm, side {direction}, relative slope error {err[-1]:.3g}")


if __name__ == "__main__":
    separated()
    check_divisibility()
