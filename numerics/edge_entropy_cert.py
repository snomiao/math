"""Validated simultaneous mean/exponent limit for Neumann a=1/2, kappa=1.

The proof uses a polynomial for both sides of the ratio bound. The
pointwise differential inequality supplies a lower bound for the
energy at one cut. Feasible trials give upper bounds at ALL cuts.
No stationary point computation is trusted by this certificate.
"""

from math import factorial
from flint import arb, arb_poly, arb_series, ctx

D0 = "0.35202096941120750529087200602332507421117"
M0 = "0.75924916555101128904599300001824428500211"
C0 = "0.67284382496492771102751944587121565737879"
RATIO = "40.966750851923108801"
GAP = "10.138726518483163907"


def norm(p):
    return sum(abs(v) for v in p.coeffs())


def integrate(p):
    return p.integral()(arb(1))


def build_profile():
    # Taylor polynomial in y about the outer Neumann endpoint.
    # The coefficient choices only define a trial.
    l = 1-arb(D0)
    m, c = arb(M0), arb(C0)
    v, t, e = [m], [], []
    for n in range(18):
        t.append(-sum(v[i]*v[n-i] for i in range(n+1)))
        e.append(sum(i*t[i]*e[n-i] for i in range(1, n+1))/n if n else t[0].exp())
        src = sum(v[i]*e[n-i] for i in range(n+1))
        v.append(l*l*(v[n]/4-c*src)/((2*n+1)*(2*n+2)))
    v[1] += arb("1e-25")
    return arb_poly([item for x in v for item in [x, arb(0)]])


def lower(v):
    d, c = arb(D0), arb(C0)-arb("1e-22")
    l = 1-d
    t = v*v
    r = v[0]**2-t
    h = (d/2).tanh()/2
    assert v[0] > norm(v-v[0]) and v.derivative()(arb(0)) == 0
    assert v.derivative()(arb(1))+l*h*v(arb(1)) > 0
    # Uniform error of the degree-16 expansion of exp(r).
    assert norm(r) < arb(1)/25
    err = ((arb(1)/25).exp()/25**17)/factorial(17)
    E = arb_poly([1])
    for i in range(16, 0, -1):
        E = 1+(E*r)*(arb(1)/i)
    scale = (-v[0]**2).exp()
    E = E*scale
    err *= scale
    # Verify the differential inequality by coefficient bounds.
    residual = v*arb("0.25")
    residual -= v.derivative().derivative()*(1/(l*l)) + (E*v)*c
    assert residual[0] > norm(residual-residual[0])+c*norm(v)*err
    # The tangent line gives a lower bound even without exact normalization.
    J = integrate(E) + arb(0, err)
    gain = integrate(E*(1+t))-err*(1+norm(t))
    value = c*(l*gain-(-arb(1)).exp())*(d/2).tanh()*2
    assert value > 0 and 2/value < arb(RATIO)+arb("1e-18")
    return J, value


def upper(v, J):
    t = v*v
    r = v[0]**2-t
    integrand = t*(v.derivative()**2)
    moments = []
    for _ in range(28):
        moments.append(integrate(integrand))
        integrand *= r
    mean = integrate(t)
    top = t(arb(1))
    assert norm(r) < arb("0.04") and norm(t*(v.derivative()**2)) < 1
    # C = v(0)^2 + log(l*J) + 1 exceeds .4 on [1/4, 7/16].
    assert v[0]**2+(arb(9)/16*J).log()+1 > arb("0.4")
    assert (arb(1)/10)**28/(arb("0.4")-arb("0.04")) < arb("1e-26")

    def trial(d):
        l = 1-d
        th = (d.exp()-1)/(d.exp()+1)
        shift = (l*J).log()+1
        inv = 1/(v[0]**2+shift)
        polynomial = moments[-1]
        for term in reversed(moments[:-1]):
            polynomial = polynomial*inv+term
        A = (polynomial*inv+arb("1e-26"))/l
        A += l*(mean+shift)/4 + th*(top+shift)/2
        return 2*th*A

    # Elsewhere use the constant trial on K. The stopping threshold
    # applies to max A/B. Every interval has dyadic endpoints.
    limit = 2/arb(RATIO)
    todo = [(arb(0), arb(1), 0)]
    checked, max_depth = 0, 0
    while todo:
        x, y, depth = todo.pop()
        checked += 1
        max_depth = max(depth, max_depth)
        assert depth < 80
        if x > 1-(-arb(1)).exp():
            continue
        m, half = (x+y)/2, (y-x)/2
        box = arb(m, half)
        if x >= arb(1)/4 and y <= arb(7)/16:
            # The branch uses the derivative of an explicit majorant.
            slope = trial(arb_series([box, 1], prec=2))[1]
            if trial(m)+half*abs(slope) < limit:
                continue
        else:
            th = (y/2).tanh()
            if (1+(1-x).log())*((1-x)/2+th)*th < limit:
                continue
        todo.extend([(x, m, depth+1), (m, y, depth+1)])
    return checked, max_depth


def gap():
    d = arb("0.3548707527681068148482")
    r = arb("1e-21")

    def station(x):
        return (1-x)*(1+(1-x).log())-x.sinh()

    assert station(d-r) > 0 > station(d+r)
    x = arb(d, r)
    value = 1/((x/2).tanh()*(1+(1-x).log()))
    assert arb(GAP) < value < arb(GAP)+arb("1e-18")
    return value


if __name__ == "__main__":
    ctx.prec = 240
    print("Gap limit", gap().str(23))
    profile = build_profile()
    integral, value = lower(profile)
    print("Ratio upper", (2/value).str(24))
    count, depth = upper(profile, integral)
    print("Ratio lower", RATIO, "verified on", count, "boxes, depth", depth)
