"""Principal half-interval profiles for p = 2 and p = 4/3.

Find stationary candidates on the first-level boundary, then compare
with full Neumann and periodic spectra. The outer one-dimensional
optimization is not certified by these floating-point tests.
"""
from math import pi, sqrt

import numpy as np
from scipy.integrate import cumulative_trapezoid, solve_bvp
from scipy.linalg import eigh, eigvalsh


def initial(a, mean, ratio):
    x = np.linspace(0., .5, 161)
    weights = np.full(len(x), 1/(len(x)-1))
    weights[[0, -1]] *= .5
    w = mean-sqrt(2*(1-mean**2))*np.cos(2*pi*x)

    def solve(dn):
        f = pi*(2*np.arange(22)+int(dn))[:, None]
        basis = np.sqrt(2/(a*a+f*f))
        if not dn:
            basis[0] /= sqrt(2)
        b = basis*(np.sin(f*x) if dn else np.cos(f*x))
        db = f*basis*(np.cos(f*x) if dn else -np.sin(f*x))
        values, coeff = eigh((b*(weights*w)) @ b.T)
        t = 1/values[-1]
        vec = sqrt(t)*coeff[:, -1]
        vec *= np.sign((vec @ b)[-1])
        return t, vec @ b, vec @ db

    alpha, u, du = solve(False)
    beta, y, dy = solve(True)
    T = beta/alpha
    c = T if ratio else 1.
    y, dy = y/sqrt(c), dy/sqrt(c)
    F = T*y*y-u*u
    scale = sqrt((1-mean**2)/((F-weights @ F)**2 @ weights))
    gamma = scale*(weights @ F)-mean
    u, du, y, dy = np.array([u, du, y, dy])*sqrt(scale)
    z = np.vstack((w, w*w, w*(u*u-c*y*y)))
    integrals = cumulative_trapezoid(z, x, initial=0.)
    return x, np.vstack((u, du, y, dy, integrals)), np.array([alpha, beta, gamma])


def solve_profile(a, mean, ratio, tol=1e-9, nu=1):
    def ode(x, state, parameters):
        alpha, beta, gamma = parameters
        T = beta/alpha
        u, du, y, dy = state[:4]
        z = T*y*y-u*u-gamma
        w = z*np.abs(z)**(power-1)
        c = T if ratio else 1.
        return np.vstack((du, (a*a-alpha*w)*u, dy, (a*a-beta*w)*y,
                          w, w*z, w*(u*u-c*y*y)))

    def boundary(left, right, parameters):
        return np.r_[left[1:3], left[4:], right[1], right[3],
                     right[4]-.5*mean, right[5]-.5, right[6]]

    x, state, parameters = initial(a, mean, ratio)
    for power in np.arange(1, nu+.1, .5):
        solution = solve_bvp(ode, boundary, x, state, p=parameters,
                             tol=tol if power == nu else 1e-6, max_nodes=12000)
        assert solution.success, solution.message
        state, parameters = solution.sol(x), solution.p
    return solution


def spectrum(a, density, periodic, order):
    """Energy-normalized cosine or Fourier basis on the full domain."""
    x = (np.arange(len(density))+.5)/len(density)
    freq = (2*pi if periodic else pi)*np.arange(1, order+1)[:, None]
    basis = np.cos(freq*x)*np.sqrt(2/(a*a+freq*freq))
    if periodic:
        basis = np.vstack((basis, np.sin(freq*x)*np.sqrt(2/(a*a+freq*freq))))
    basis = np.vstack((np.ones_like(x)/a, basis))
    matrix = (basis*density) @ basis.T/len(x)
    return 1/eigvalsh(matrix)[::-1]


def check_case(a, mean, ratio, nu):
    profile = solve_profile(a, mean, ratio, 1e-8, nu)
    alpha, beta, gamma = profile.p
    T = beta/alpha

    def density(x):
        u, _, y = profile.sol(x)[:3]
        return (T*y*y-u*u-gamma)**nu

    x = (np.arange(4096)+.5)/8192
    u, du, y, dy = profile.sol(x)[:4]
    w = density(x)
    assert (u > 0).all() and (y > 0).all()
    assert (du > 0).all() and (du < dy).all()
    assert abs(w.mean()-mean) < 1e-8
    assert abs((abs(w)**(1+1/nu)).mean()-1) < 1e-8
    c = T if ratio else 1.
    assert abs(np.mean(w*(u*u-c*y*y))) < 1e-8
    J = dy**2-du**2-a*a*(y**2-u**2)+alpha*abs(w)**(1+1/nu)/(1+nu)
    first_integral = np.ptp(J)
    assert first_integral < 5e-7

    worst = 0.
    x = (np.arange(4096)+.5)/4096
    for q, periodic in [(1, False), (3, False), (2, True), (4, True)]:
        # Peaks lie at i/q. The midpoint of each passage is the
        # left end of the profile in the shooting calculation.
        v = density(abs((q*x) % 1-.5))
        n = q if periodic else q+1
        levels = spectrum(q*a, v, periodic, q*(40 if periodic else 80))
        err = np.max(abs(levels[[0, n-1]]/(q*q*np.array([alpha, beta]))-1))
        worst = max(worst, err)
        assert levels[n] > levels[n-1] and levels[n-1] > levels[n-2]
    assert worst < 1e-8
    return alpha, beta, w.min(), first_integral, worst


def main():
    largest = np.zeros(2)
    count = 0
    print("a    mean  target    p          alpha        beta        min w")
    for a in [.5, 2.]:
        for mean, ratio in [(0., False), (.1, False), (.1, True), (.9, True)]:
            for nu in [1, 3]:
                alpha, beta, low, jacobi, err = check_case(a, mean, ratio, nu)
                count += 1
                largest = np.maximum(largest, [jacobi, err])
                print(f"{a:3.1f} {mean:5.2f}  {'ratio' if ratio else 'gap  '} "
                      f"{1+1/nu:7.4f}  {alpha:11.7f} {beta:11.7f} {low:11.7f}")
    print(f"{count} half cells, Hamiltonian oscillation <= {largest[0]:.3g}, "
          f"relative spectral error <= {largest[1]:.3g}")


if __name__ == "__main__":
    main()
