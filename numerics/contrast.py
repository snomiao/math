"""Check the perturbation proof against independent Fourier matrix pencils.

The angular quadrature constructs test weights. The first and second
variation matrices below are obtained by diagonalization and elimination
of the complement, independently of the third-order product identities.
"""
from dataclasses import dataclass
from math import pi, sqrt

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.special import roots_legendre


@dataclass
class Model:
    name: str
    anti: bool
    a: float
    alpha: float
    beta: float
    x: np.ndarray
    w: np.ndarray
    dw: np.ndarray
    upper: np.ndarray
    waves: list


def constant(points):
    x = np.arange(points)/points
    a = 1.5
    alpha, beta = a*a, a*a+4*pi*pi
    H, k = beta**2-alpha**2, beta-alpha
    upper = sqrt(beta)*np.array([np.cos(2*pi*x), np.sin(2*pi*x)]).T
    waves = []
    for j in (1, 3):
        z = a*a+(j*pi)**2
        G = H-alpha*beta*k/z
        waves.append((z, G*np.ones_like(x), np.zeros_like(x), j*pi*x, j*pi))
    return Model("constant", False, a, alpha, beta, x, np.ones_like(x),
                 np.zeros_like(x), upper, waves)


def variable(points, order=128):
    """The antiperiodic example with one turn of the radius."""
    v, weights = roots_legendre(order)
    t = np.sin((v+1)*pi/4)**2
    weights *= pi/2

    def averages(b):
        U = 1+(b-1)*t
        J = weights*np.sqrt(U/(3-U))
        return U, J, (J/U).sum()/(J/U**2).sum()-1

    def spin(b, L):
        return sqrt((1-L)*(b-L)*(3-L)/L)

    def advance(b, L):
        U, J, _ = averages(b)
        return spin(b, L)*(J/(U-L)).sum()

    b = brentq(lambda b: advance(b, averages(b)[2])-3*pi, 1.2, 1.8, xtol=5e-15)
    _, J, alpha = averages(b)
    a = J.sum()
    assert abs(advance(b, alpha)-3*pi) < 2e-11
    lt = brentq(lambda l: advance(b, l)-2*pi, alpha, .95, xtol=5e-15)
    gt = brentq(lambda l: advance(b, l)-4*pi, .01, alpha, xtol=5e-15)
    L = np.array([alpha, lt, gt])
    freq = a*np.array([spin(b, l) for l in L])

    def ode(_, y):
        U = 1+(b-1)*np.sin(y[0])**2
        return [a*sqrt((3-U)/U), *(freq/(U-L))]

    x = np.arange(points+1)/points
    aux = solve_ivp(ode, (0., 1.), np.zeros(4), t_eval=x, method="DOP853",
                    atol=1e-14, rtol=5e-14, max_step=1/80)
    assert aux.success and np.max(abs(aux.y[:, -1]/pi-[1, 3, 2, 4])) < 2e-11
    phi, theta, minus, plus = aux.y[:, :-1]
    U = 1+(b-1)*np.sin(phi)**2
    dU = a*(b-1)*np.sin(2*phi)*np.sqrt((3-U)/U)
    w = 3*b*a*a/(alpha*U**2)
    dw = -2*w*dU/U
    k = (1-alpha)/w.mean()
    upper = np.sqrt(k*(U-alpha)/(1-alpha))[:, None]*np.array(
        [np.cos(theta), np.sin(theta)]).T
    waves = [(alpha/l, k*(U-l), k*dU, angle, scale/(U-l))
             for l, angle, scale in zip(L[1:], [minus, plus], freq[1:])]
    return Model("variable", True, a, alpha, 1., x[:-1], w, dw, upper, waves)


def energy_basis(model, modes):
    """Real Fourier functions normalized by the unperturbed energy."""
    j = np.arange(1 if model.anti else 2, 2*modes+1, 2)
    t = pi*np.outer(model.x, j)
    factors = np.sqrt(2/(model.a**2+(pi*j)**2))
    pair = [np.cos(t)*factors, np.sin(t)*factors]
    if not model.anti:
        pair.insert(0, np.ones((len(t), 1))/model.a)
    return np.hstack(pair)


def solve_case(model, modes):
    x, w, dw = model.x, model.w, model.dw
    alpha, beta = model.alpha, model.beta
    F = energy_basis(model, modes)
    count = len(x)

    def matrix(v):
        return (F.T*v) @ F / count

    T = matrix(w)
    rho, frame = np.linalg.eigh(T)
    rho, frame = rho[::-1], frame[:, ::-1]
    levels = 1/rho
    lo = np.flatnonzero(abs(levels-alpha) < 1e-9)
    hi = np.flatnonzero(abs(levels-beta) < 1e-9)
    assert len(lo) == 1 and len(hi) == 2
    m = lo[0]
    U = F @ frame
    # Columns of model.upper are the two square roots defining Y.
    coeff = U[:, hi].T @ (w[:, None]*model.upper)/count
    support = coeff @ coeff.T
    assert np.linalg.eigvalsh(support)[0] > .01
    assert abs(np.trace(support)-1) < 3e-10
    X = alpha**2*U[:, m]**2
    Y = beta**2*np.sum((U[:, hi] @ support)*U[:, hi], axis=1)
    k = (beta-alpha)/np.mean(w)
    assert np.max(abs(Y-X-k)) < 3e-8*abs(k)

    def blocks(h, i, t):
        V = (U[:, i].T*h) @ U/count
        keep = np.setdiff1d(np.arange(len(rho)), i)
        return -t*t*V[:, i], -t**3*(V[:, keep]/(1-t*rho[keep])) @ V[:, keep].T

    def contrast(h):
        A, Z = blocks(h, lo, alpha)
        B, W = blocks(h, hi, beta)
        return B-A.item()*np.eye(2), W-Z.item()*np.eye(2), max(
            abs(A.item()), np.max(abs(B)))

    # Correct at second order by an ordinary mean-zero Fourier polynomial.
    freq = 2*pi*np.outer(x, np.arange(1, 9))
    basis = np.hstack([np.cos(freq), np.sin(freq)])
    action = np.column_stack([contrast(v)[0].ravel() for v in basis.T])
    assert np.linalg.matrix_rank(action, tol=np.linalg.norm(action)*1e-9) == 2
    results = []
    for side, (z, G, dG, theta, dtheta) in zip([1, -1], model.waves):
        trig = np.array([np.cos(2*theta), np.sin(2*theta)])
        f = trig*G
        df = trig*dG+np.array([-trig[1], trig[0]])*(2*G*dtheta)
        perturb = 2*w*df+dw*f
        # Use one scale for both functions to preserve the summed coefficient.
        scale = np.abs(perturb).max()/np.mean(w)
        perturb /= scale
        assert max(abs(perturb.mean(axis=1))) < 5e-10*np.mean(w)
        tests = [contrast(h) for h in perturb]
        first = max(t[2] for t in tests)
        assert first < 2e-9*beta
        values = np.array([np.trace(support @ t[1]) for t in tests])
        prediction = -4*z/((beta-z)*(alpha-z))*np.mean(w*G**3*dtheta**2)/scale**2
        assert prediction*side > 0
        rel = abs(values.sum()/prediction-1)
        assert rel < 1e-9
        j = np.argmax(side*values)
        h, Z, v = perturb[j], tests[j][1], values[j]
        target = v*np.eye(2)-Z
        coeffs = np.linalg.lstsq(action, target.ravel(), rcond=1e-9)[0]
        ell = basis @ coeffs
        corrected = Z+contrast(ell)[0]
        assert abs(ell.mean()) < 1e-10*np.mean(w)
        assert np.max(abs(corrected/v-np.eye(2))) < 1e-7
        errors = []
        for eps in [.004, .002, .001]:
            numerical = 1/np.linalg.eigvalsh(T+matrix(eps*h+eps**2*ell))[::-1]
            shifts = numerical[hi]-numerical[m]-(beta-alpha)
            assert np.all(side*shifts > 0)
            errors.append(np.max(abs(shifts/(eps**2*v)-1)))
        assert errors[-1] < .01
        results.append([z, prediction, rel, first, errors[-1]])
    return np.array(results)


def main():
    print("case          z        trace sum      relative error    first block    cluster error")
    for model in [constant(1024), variable(1024)]:
        result = solve_case(model, 24)
        refined = solve_case(model, 36)
        assert np.max(abs(result[:, 1]-refined[:, 1])) < 1e-10
        for row in refined:
            print(f"{model.name:10} {row[0]:9.5f} {row[1]:13.7g} {row[2]:15.3g}"
                  f" {row[3]:15.3g} {row[4]:15.3g}")


if __name__ == "__main__":
    main()
