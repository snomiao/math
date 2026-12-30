"""Independent forward checks for signed periodic and Robin weights."""
from math import pi, sinh, tanh

import numpy as np
from scipy.integrate import solve_ivp
from scipy.linalg import eigvalsh_tridiagonal

from angles import Ends, threshold


def across_zero():
    """Test the simultaneous sharp edges with two discrete Jordan parts."""
    rng = np.random.default_rng(462)
    worst = 0.
    for a in [.5, 1., 3.]:
        g = 1/(2*a*tanh(a/2))
        for P, N in [(1., .2), (.2, 1.), (.4, .4)]:
            r = P+N
            eta = N/r
            b, d = g*(P-N), P*N/(4*a*a)
            J = np.hypot(b, 2*np.sqrt(d))
            exact = np.array([2/(J+b), 2/(J-b)])
            assert abs(exact.sum()-J/d) < 1e-10
            assert abs(J/r-np.hypot(g*(1-2*eta), np.sqrt(eta*(1-eta))/a)) < 1e-13
            assert J/d >= 8*a/r - 1e-11

            def edges(u, v):
                loc = np.r_[u, v]
                mass = np.r_[np.full(len(u), P/len(u)), np.full(len(v), -N/len(v))]
                dist = abs(loc[:, None]-loc)
                gram = np.cosh(a*(.5-dist))/(2*a*sinh(a/2))
                L = np.linalg.cholesky(gram)
                spectrum = np.linalg.eigvalsh((L.T*mass) @ L)
                return np.array([1/spectrum[-1], -1/spectrum[0]])

            poles = edges([.25], [.75])
            worst = max(worst, np.max(abs(poles/exact-1)))
            for _ in range(12):
                vals = edges(rng.random(7), rng.random(8))
                assert np.all(vals > exact)
            errors = []
            for eps in [.1, .01, .001]:
                offsets = eps*np.linspace(-1, 1, 9)
                vals = edges(.25+offsets, .75+offsets)
                assert np.all(vals > exact)
                errors.append(vals-exact)
            assert np.all(np.diff(errors, axis=0) < 0)
            assert np.all(np.diff([edges([.25], [.25+e]).sum()
                                   for e in [.1, .01, .001]]) > 0)
    assert worst < 1e-11
    print(f"two edges, nine mass/length cases, worst relative error {worst:.3g}")


def controls(case, T, d, theta):
    """Differentiate the maximizing direction implicitly away from the poles."""
    s, c = np.sin(theta), np.cos(theta)
    A, B = (T-1)*case.a**2, T*(T-1)
    diag = c*c+A*s*s
    shift = d*diag-B*s*s
    off = T*s*c
    delta = np.hypot(shift, 2*np.sqrt(d)*off)
    # Two equivalent roots, selected to avoid subtracting near-equals.
    with np.errstate(divide="ignore", invalid="ignore"):
        p = np.where(shift >= 0, 2*off/(shift+delta), (delta-shift)/(2*d*off))
    dp = (T*(c*c-s*s)*(1-d*p*p)+2*s*c*(B-d*(A-1))*p)/delta
    speed = diag+B*s*s*p*p+2*p*off
    return p, speed, case.a**2-p*p-dp*speed


def step_levels(case, T, density):
    """Count levels after exact elimination of the cell interiors."""
    n = len(density)

    def inertia(t):
        k = np.sqrt((case.a**2-t*density).astype(complex))
        assert np.max(abs(k.imag))/n < pi
        u = k/n
        diag = (k/np.tanh(u)).real
        off = -(k/np.sinh(u)).real
        entries = np.r_[diag, 0]+np.r_[0, diag]
        entries[0] += case.left
        entries[-1] += case.right
        # Use the Sturm count instead of computing the full spectrum.
        assert len(entries) == n+1
        return len(eigvalsh_tridiagonal(entries, off, select="v",
                                        select_range=(-np.inf, 0.)))

    high = 2*T
    assert inertia(0.) == 0 and inertia(high) == 2
    vals = []
    for j in [1, 2]:
        low, top = 0., high
        for _ in range(44):
            mid = (low+top)/2
            if inertia(mid) < j:
                low = mid
            else:
                top = mid
        vals.append((low+top)/2)
    return np.array(vals)


def robin(case):
    """Use the ordinary differential equation with endpoint atoms explicitly."""
    T, d = threshold(case, order=196)
    lo, hi = case.angles(T)
    p0 = controls(case, T, d, lo)[0]
    p1 = controls(case, T, d, hi)[0]
    atoms = [case.left-p0, case.right+p1]
    assert min(atoms) > 0

    def system(_, data):
        theta, _, u, du, v, dv = data
        _, speed, w = controls(case, T, d, theta)
        return [speed, w, du, (case.a**2-w)*u, dv, (case.a**2-T*w)*v]

    sol = solve_ivp(system, [0., 1.], [lo, 0., 1., case.left-atoms[0],
                                      1., case.left-T*atoms[0]],
                    method="DOP853", dense_output=True, rtol=8e-13,
                    atol=1e-14, max_step=.005)
    assert sol.success
    angle, mean, u, du, v, dv = sol.y[:, -1]
    residual = max(abs(angle-hi), abs(mean+sum(atoms)),
                   abs(du+(case.right-atoms[1])*u),
                   abs(dv+(case.right-T*atoms[1])*v))
    assert residual < 1e-8
    assert np.min(sol.y[2]) > 0
    assert np.count_nonzero(np.diff(np.sign(sol.y[4]))) == 1
    excess = []
    for n in [128, 512, 2048]:
        grid = np.arange(n+1)/n
        # Integrals computed from the independently evolved mass coordinate.
        mass = np.diff(sol.sol(grid)[1])
        assert np.max(mass) < 0
        mass[[0, -1]] += atoms
        mass -= mass.mean()
        assert abs(mass.sum()) < 1e-12
        levels = step_levels(case, T, mass*n)
        excess.append(levels[1]/levels[0]-T)
    assert excess[0] > excess[1] > excess[2] > 0
    assert excess[-1] < .006*T
    print(f"a={case.a:.2f} Robin=({case.left:g},{case.right:g}) T={T:.8f} "
          f"atoms=({atoms[0]:.6f},{atoms[1]:.6f}) error={residual:.2g} "
          f"step excesses {np.array(excess)}")


if __name__ == "__main__":
    across_zero()
    for data in [(.5, .4, .7), (.5, 1., 1.), (1.4, 1.5, .8)]:
        robin(Ends(*data, 2))
