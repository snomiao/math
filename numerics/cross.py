"""Periodic gaps across zero. Check transfer, inverse costs and the
two contributions of concentrated signed measures to the deficit."""
from math import cosh, hypot, sinh, sqrt, tanh

import numpy as np
from scipy.optimize import brentq


def green(a, dx):
    d = np.abs(dx)
    return np.cosh(a*(.5-d))/(2*a*sinh(a/2))


def edges(a, x, m):
    """Solve both edges with a single real symmetric eigenproblem."""
    loc = np.asarray(x)
    gram = green(a, loc[:, None]-loc)
    factor = np.linalg.cholesky(gram)
    spectrum = np.linalg.eigvalsh((factor.T*m) @ factor)
    return np.array([spectrum[-1], -spectrum[0]])


def free(a, P, N):
    b = (P-N)/(2*a*tanh(a/2))
    J = hypot(b, sqrt(P*N)/a)
    return np.array([(J+b)/2, (J-b)/2])


def transfer(a, r):
    """Solve for periodicity in the original two-component state."""
    h = np.array([[cosh(a/2), sinh(a/2)], [sinh(a/2), cosh(a/2)]])

    def residual(t):
        b = t*r/(2*a)
        plus = np.array([[1., 0.], [-b, 1.]])
        minus = np.array([[1., 0.], [b, 1.]])
        product = minus @ h @ plus @ h
        assert abs(np.linalg.det(product)-1) < 1e-9
        assert abs(product.trace()-2-sinh(a/2)**2*(4-b*b)) < 2e-12
        return product.trace()-2

    roots = np.array([brentq(residual, -7*a/r, 0.), brentq(residual, 0., 7*a/r)])
    assert np.allclose(roots, np.array([-4., 4.])*a/r, atol=0., rtol=1e-11)
    assert abs((roots[1]-roots[0])*r/(8*a)-1) < 1e-11


def inverse(a, s, z):
    """At the exact inverse threshold the equality trial has two sites."""
    g = 1/(2*a*tanh(a/2))
    r = hypot(s, 4*a/z*sqrt(2+hypot(2, z*g*s)))
    assert r > abs(s)
    poles = [.25, .75]

    def gap(R):
        return (1/edges(a, poles, np.array([(R+s)/2, -(R-s)/2]))).sum()

    assert abs(gap(r)/z-1) < 5e-12
    assert gap((r+abs(s))/2) > z > gap(r*1.5)

    # A transfer between disjoint negative sites verifies the open ray.
    P, N = (1.5*r+abs(s))/2, (1.5*r-abs(s))/2

    def width(t):
        weights = np.array([P, -N*(1-t), -N*t])
        assert abs(np.sum(abs(weights))/(1.5*r)-1) < 5e-15
        assert abs(weights.sum()-abs(s)) < 1e-12
        return (1/edges(a, [.25, .75, .25001], weights)).sum()

    root = brentq(lambda t: width(t)-z, 0., 1., xtol=1e-14)
    assert 0 < root < 1 and abs(width(root)/z-1) < 2e-10

def distance(x):
    return abs((x+.5) % 1.-.5)


def profile_cost(a, P, N, x, u, y, v, delta):
    """Average the two even squared profiles using independent copies."""
    g = 1/(2*a*tanh(a/2))
    d0 = 1/(2*a*sinh(a/2))
    plus, minus = free(a, P, N)
    k = N*d0/(plus+N*g)
    scale = sqrt(g*(1+k*k)-2*k*d0)

    def sq(t):
        return ((green(a, distance(t))-k*green(a, distance(t-.5)))/scale)**2

    dx = distance(x[:, None]-x)
    dy = distance(y[:, None]-y)
    first = .5*P*u @ (sq(0.)-sq(dx)) @ u
    second = .5*N*v @ (sq(.5+dy)-sq(.5)) @ v
    third = P*N*d0**2*a**2/(plus+minus)*delta**2
    assert min(first, second, third) >= -1e-14
    return first+second+third


def dispersion(a, P, N, case, e):
    cx, cy = .22, .72
    x, y = np.array([cx]), np.array([cy])
    u, v = np.ones(1), np.ones(1)
    h = e**2
    if case == "split":
        x, u = cx+np.array([-h, h]), np.full(2, .5)
        y, v = cy+np.array([-h/2, h/2]), np.full(2, .5)
    elif case == "shift":
        cy += e
        y = np.array([cy])
    else:
        cy += e
        x, u = cx+np.array([0., -h, .17]), np.array([.75-h, .25, h])
        y, v = cy+np.array([0., h, -.31]), np.array([.8-2*h, .2, 2*h])
    delta = distance(cy-cx-.5)
    D = u @ distance(x[:, None]-x) @ u + v @ distance(y[:, None]-y) @ v + delta**2
    assert min(u.min(), v.min()) > 0
    exact = free(a, P, N)
    actual = edges(a, np.r_[x, y], np.r_[P*u, -N*v])
    defect = exact-actual
    predict = np.array([profile_cost(a, P, N, x, u, y, v, delta),
                        profile_cost(a, N, P, y, v, x, u, delta)])
    assert np.all(defect > 0) and np.all(predict > 0)
    excess = np.sum(1/actual-1/exact)
    leading = np.sum(predict/exact**2)
    return D, max(np.max(abs(defect/predict-1)), abs(excess/leading-1))


if __name__ == "__main__":
    for a in [.5, 1., 3.]:
        for r in [.35, 1., 5.]:
            transfer(a, r)
        for s in [-.3, 0., .6]:
            for z in [1., 3., 11.]:
                inverse(a, s, z)
    print("9 transfer tests and 27 inverse tests passed")
    for case in ["shift", "split", "distant mass"]:
        worst = 0.
        ratios = []
        for a in [.5, 1., 3.]:
            for P, N in [(1., 1.), (.25, .75), (2., 1.)]:
                tests = np.array([dispersion(a, P, N, case, 2.**(-k)) for k in range(5, 11)])
                assert np.all(np.diff(tests[:, 0]) < 0)
                worst = max(worst, tests[-1, 1])
                ratios.append(tests[-1, 1]/tests[-3, 1])
        print(f"{case} worst relative error {worst:.4g}, largest quotient {max(ratios):.4g}")
        limit = .002 if case == "distant mass" else 6e-6
        assert worst < limit and max(ratios) < .3
