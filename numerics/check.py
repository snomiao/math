"""Independent checks of the phase diagram, clustered wells and additive gaps.

Run with Python 3.12, NumPy and SciPy. No network access or local data files.
"""
from math import cos, pi, sin, sinh, sqrt, tanh
import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq, root
from scipy.linalg import eigvalsh_tridiagonal

A = 0.5
CAP = 2*A*tanh(A/2)


def periodic_shoot(s, width, mass):
    # Restrict to a half-period. Each terminal triangle has half of its
    # full-period mass. For s >= CAP interpolate a flat positive weight
    # with spikes, retaining a negative part on the right.
    if s < CAP:
        plus, minus, flat = (mass+s)/2, (mass-s)/2, 0.
    else:
        # Fixed tiny negative bump. Leave holes for it by using a flat
        # segment up to 1/2-width. 'mass' is the positive spike mass.
        minus, plus = sqrt(width), mass
        flat = (s+minus-plus)/(1-2*width)
    y = np.array([1., 0.])
    least = 1.
    for lo, hi, w in [
        (0., width, lambda x: flat+plus*(1-x/width)/width),
        (width, .5-width, lambda x: flat),
        (.5-width, .5, lambda x: -minus*(1-(.5-x)/width)/width)
    ]:
        sol = solve_ivp(lambda x, z: [z[1], (A*A-w(x))*z[0]], (lo,hi), y,
                        method="DOP853", atol=1e-13, rtol=1e-12,
                        max_step=(hi-lo)/12)
        assert sol.success
        least = min(least, min(sol.y[0]))
        y = sol.y[:, -1]
    return y[1], least, plus+minus+flat*(1-2*width)


def periodic():
    print("periodic   mean       width            TV          excess       residual")
    for s in (-.2, .2, CAP, .247, .249):
        target = sqrt(s*s+4*(1-s/CAP)) if s < CAP else s
        errors = []
        for width in (1e-4, 1e-6, 1e-8):
            domain = (abs(s), target+.25) if s < CAP else (0., s+sqrt(width))
            root = brentq(lambda m: periodic_shoot(s,width,m)[0], *domain, xtol=5e-14)
            residual, least, tv = periodic_shoot(s,width,root)
            errors.append(tv-target)
            assert least > .5 and abs(residual) < 2e-8 and tv > abs(s)
            print(f"        {s:10.7f}    {width:8.1e}    {tv:12.9f}   {tv-target:10.3g}   {residual:10.3g}")
        assert 0 < errors[2] < errors[1] < errors[0]


def segment(v, length):
    """Diagonal and off-diagonal of the exact endpoint energy for -u''+vu."""
    if v > 0:
        k = sqrt(v)
        return k/tanh(k*length), -k/sinh(k*length)
    if v == 0:
        return 1/length, -1/length
    k = sqrt(-v)
    assert k*length < pi  # positive form on zero-trace remainder
    return k*cos(k*length)/sin(k*length), -k/sin(k*length)


def count(lam, segments, bc):
    """Negative inertia of the pencil, using exact interval elimination."""
    diag = np.zeros(len(segments)+1)
    off = np.zeros(len(segments))
    for i, (length, weight) in enumerate(segments):
        entry, off[i] = segment(A*A-lam*weight,length)
        diag[i:i+2] += entry
    if bc == "DD":
        diag, off = diag[1:-1], off[1:-1]
    elif bc == "Robin":
        diag[0] += .4
        diag[-1] += .7
    else:
        assert bc == "NN"
    vals = eigvalsh_tridiagonal(diag, off)
    return np.count_nonzero(vals < 0)


def wells():
    print("wells    baseline       targets / baseline    max absolute error")
    for L in (1e6, 1e8):
        b = L**(-1/3)
        for factors in ((1,1+1/L,1+3/L), (1,1.7,2.9)):
            targets = L*np.array(factors)
            radius = .25/sqrt(L*b)
            segments = []
            for lam in targets:
                decay = sqrt(A*A+b*lam)
                k = brentq(lambda x: x*np.tan(x*radius)-decay, 0., 1.5/radius)
                segments.extend([((1/6-radius),-b), (2*radius,(k*k+A*A)/lam),
                                 ((1/6-radius),-b)])
            assert abs(sum(d for d,w in segments)-1) < 1e-14
            assert max(abs(w) for d,w in segments) < 6*b
            errors = []
            for bc in ("DD", "NN", "Robin"):
                for i, t in enumerate(targets):
                    lo, hi = t-.2,t+.2
                    assert count(lo,segments,bc)==i and count(hi,segments,bc)==i+1
                    for _ in range(40):
                        mid = (lo+hi)/2
                        if count(mid,segments,bc) > i:
                            hi = mid
                        else:
                            lo = mid
                    errors.append(max(abs(lo-t),abs(hi-t)))
            assert max(errors) < 1e-5
            print(f"        {L:9.1e}       {factors!s:35s}  {max(errors):.3g}")


def single_atom(mass, location):
    # Ground and second Neumann eigenvalues of -d² - mass*delta_x.
    k = brentq(lambda r:r*(tanh(r*location)+tanh(r*(1-location)))-mass, 0, mass+2)
    def characteristic(r):
        return r*sin(r)+mass*cos(r*location)*cos(r*(1-location))
    omega = pi if location == .5 else brentq(characteristic, 0, pi)
    return -k*k, omega*omega


def additive():
    print("additive   budget    endpoint gap   midpoint gap    best sampled single-atom gap")
    for mass in (.2, 1., 3., 6.):
        spectrum = np.array([single_atom(mass,x) for x in np.linspace(0,.5,201)])
        gaps = spectrum[:,1]-spectrum[:,0]
        assert np.min(spectrum[:,0]) >= spectrum[0,0]-1e-9
        assert np.max(gaps) < pi*pi-spectrum[0,0]
        assert abs(sqrt(-spectrum[0,0])*tanh(sqrt(-spectrum[0,0]))-mass) < 1e-10
        print(f"           {mass:5.1f}      {gaps[0]:10.6f}     {gaps[-1]:10.6f}      {max(gaps):10.6f}")


def green_checks():
    # Discrete signed Birman--Schwinger operator in an orthonormal basis
    # of the span of the evaluation vectors.
    rng = np.random.default_rng(4127)
    g = 1/CAP
    def rho(x, w):
        r = np.abs(np.subtract.outer(x, x))
        mat = np.cosh(A*(.5-r))/(2*A*sinh(A/2))
        chol = np.linalg.cholesky(mat)
        return np.linalg.eigvalsh(chol.T @ np.diag(w) @ chol)[-1]
    errors = []
    for s in (-.5, 0., .2, .244):
        radius = sqrt(s*s+4*(1-g*s))
        p, n = (radius+s)/2, (radius-s)/2
        errors.append(abs(1-rho([.1, .6], [p, -n])))
        for _ in range(100):
            x = rng.random(8)
            weights = np.r_[p*rng.dirichlet(np.ones(4)), -n*rng.dirichlet(np.ones(4))]
            level = rho(x, weights)
            assert 0 < level <= 1 + 1e-11
            # Rescale to exact spectral level one and integrate the squared
            # antipodal distance against the product of the Jordan laws.
            pp, nn = p/level, n/level
            gap = g*(pp-nn)+pp*nn-1
            d0 = 1/(2*A*sinh(A/2))
            dist = np.abs(x[:4,None]-x[None,4:])-.5
            moment = (weights[:4]/p) @ dist**2 @ (-weights[4:]/n)
            assert moment <= (1+nn*g)*gap/(pp*nn*A*A*d0*d0) + 1e-11
    for dx in (.05,.025,.0125):
        product = 1/(1-(d0*sinh(A*dx))**2)
        assert abs(rho([0.,.5+dx], [sqrt(product),-sqrt(product)])-1) < 1e-12
        assert 3 < (product-1)/dx**2 < 5
    assert max(errors) < 1e-12
    print(f"green   400 random signed tests, antipodal error {max(errors):.2g}")


def supremum_norm():
    # Find the matching root, then propagate the Cauchy data across both
    # constant pieces, independently checking the zero outgoing slope.
    print("sup norm    mean      q         height       residual")
    for s in (-.1, 0., .2, .249):
        for q in (1, 2):
            def length(r):
                return (1+s/r)/2
            def phase(r):
                return sqrt(r-A*A)*length(r)/q
            def match(r):
                beta = sqrt(r+A*A)
                return (sqrt(r-A*A)*np.tan(phase(r))
                        - beta*tanh(beta*(1-length(r))/q))
            upper = brentq(lambda r:phase(r)-1.56, A*A, 100.)
            root = brentq(match, A*A, upper, xtol=1e-14)
            d = length(root)
            state = np.array([1., 0.])
            for width, weight in ((d/q,root), ((1-d)/q,-root)):
                sol = solve_ivp(lambda x, z: [z[1], (A*A-weight)*z[0]],
                                (0,width), state, method="DOP853",
                                rtol=1e-12, atol=1e-13, max_step=width/16)
                assert sol.success and min(sol.y[0]) > 0
                state = sol.y[:, -1]
            assert abs(state[1]) < 1e-11
            print(f"          {s:7.3f}    {q}    {root:12.8f}     {state[1]:9.2g}")


def flat_branch():
    # Prescribe a wave number above the free value and use the predicted
    # mean. Reconstruct each plateau and check the opposite Robin condition.
    print("flat branch     j       k         mean      boundary error")
    for left, right, j in ((None,None,1), (0.,0.,2), (.4,.7,1), (None,.8,3)):
        k = (j+.75)*pi
        angle = lambda b: pi/2 if b is None else np.arctan(b/k)
        t0, t1 = angle(left), angle(right)
        span = (j-1)*pi+t0+t1
        flat = (1-span/k)/j
        expected = A*A+k*span
        assert flat > 0
        segments = [(t0/k, k*k+A*A)]
        for i in range(j):
            segments.append((flat, A*A))
            segments.append((((pi if i+1<j else t1)/k), k*k+A*A))
        assert abs(sum(h for h,w in segments)-1) < 1e-12
        assert abs(sum(h*w for h,w in segments)-expected) < 1e-10
        y = [0., 1.] if left is None else [1.,left]
        for length, w in segments:
            if length == 0:
                continue
            sol = solve_ivp(lambda x,z: [z[1],(A*A-w)*z[0]], (0,length), y,
                            method="DOP853", rtol=1e-12, atol=1e-13, max_step=length/16)
            assert sol.success
            y = sol.y[:, -1]
        residual = y[0] if right is None else y[1]+right*y[0]
        assert abs(residual)<1e-10
        print(f"                {j}   {k:7.3f}    {expected:9.4f}       {residual:9.2g}")


def finite_p():
    # Solve the p=2 stationarity system at zero mean by half-interval
    # shooting. This verifies a candidate without presuming global optimality.
    def shoot(params):
        a,b = params
        def ode(x,y):
            w = a+b*y[0]**2
            return [y[1],(A*A-w)*y[0],w,w*w]
        sol = solve_ivp(ode,(0,.5),[0.,1.,0.,0.],method="DOP853",
                        max_step=.01,rtol=1e-12,atol=1e-13)
        assert sol.success
        return sol.y
    ans = root(lambda v: shoot(v)[1:3,-1],[-10.,120.],tol=1e-10)
    y = shoot(ans.x)
    a,b = ans.x
    assert ans.success and max(abs(y[1:3,-1])) < 1e-10
    assert min(y[0,1:]) > 0 and a < 0 < a+b*y[0,-1]**2
    cost = sqrt(2*y[3,-1])
    assert cost > 2*A/tanh(A/2)
    print(f"p=2 Dirichlet   A={a:.8f}   B={b:.8f}   norm={cost:.8f}")


def coupled():
    # Exact point-evaluation matrix for q equidistant atoms on the circle.
    for q in range(1,11):
        x = (np.arange(q)+.5)/q
        r = np.abs(x[:,None]-x)
        sign = (-1)**q
        g = (np.exp(-A*r)+sign*np.exp(-A*(1-r)))/(2*A*(1-sign*np.exp(-A)))
        cost = 2*q*A/tanh(A/(2*q))
        levels = np.linalg.eigvalsh(g*(cost/q))
        assert abs(levels[0]-1) < 5e-12
    print("coupled   q=1,...,10 passed")


if __name__ == "__main__":
    periodic()
    wells()
    additive()
    green_checks()
    supremum_norm()
    flat_branch()
    finite_p()
    coupled()
