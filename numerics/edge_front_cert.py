"""Validated upper absolute ratios at fixed N/P for opposite edges.

L is one quarter of the first integer. The next two integers give
C = N/P. The two decimal centers are T and k = 1/j in the cut equations.
Use a preconditioned contraction on a two-dimensional box. All derivative
bounds use real ball arithmetic. Only the residual at the center uses
complex quadrature.
"""
from flint import arb, acb, arb_mat, arb_series, ctx

PANELS = 1024
DATA = [
    (1, 51, 50,
     "0.994286465142258638659993641332882301896765662401",
     "0.644459709470883755348965606631561939452301753301"),
    (1, 11, 10,
     "0.681996018902130730530715111230176169203042926129",
     "0.898300444952421500855642157297321858190543532333"),
    (2, 51, 50,
     "1.21730321725945659757345304505819351785621201186",
     "0.473076831461146464894706006813677868573715759691"),
    (2, 11, 10,
     "0.929351399568124126774212070890635710765456083854",
     "0.678297500335408174901605636163750662446881802974"),
    (2, 3, 2,
     "0.427744866362450000395687627360035096327883005289",
     "0.790560621776187429470457772645807943817922089897"),
    (4, 2, 1,
     "0.478562820776544312280421994563982505271836417713",
     "0.676348237705004854791104871841895483467905320341"),
]


def profile(T, k, C):
    d = (C-1).sqrt()
    b = (1+C*k*k).sqrt()
    v = (T+1)*d*b
    e = (v + (v*v+4*T).sqrt()) / 2
    t = (e-d/b) / (1+e*d/b)
    j = 1/k
    r2 = 1 - (1+j*j)*(T-t*t)/(T*(1+t*t))
    s = ((C-1)/(1+j*j)).sqrt()
    c = (1+s*s).sqrt()
    x = (s+c).log()
    p = T*(t*s+j*c)/(t*c+j*s)
    return t, j, r2, x, p


def integrands(T, j, r2, t, analytic=False):
    y2 = (t*j)**2
    a = (r2+y2)*(1 + T*(1-r2)+y2)
    g = j*T.sqrt() / (a.sqrt(analytic=analytic) if isinstance(a, acb) else a.sqrt())
    return g*(1-r2)/(1+y2), g*(1+y2)


def system(L, C, T, k, jet=False):
    t, j, r2, x, p = profile(T, k, C)
    if not jet:
        def value(i):
            def integrand(y, analytic):
                return integrands(T, j, r2, y, analytic)[i]

            a = acb.integral(integrand, 0, 1,
                             rel_tol=arb("1e-42"), abs_tol=arb("1e-42"))
            assert a.imag.contains(0) and a.real.is_finite()
            assert a.real.rad() < arb("1e-36")
            return a.real
        length, mass = value(0), value(1)
    else:
        length = mass = 0
        for i in range(PANELS):
            cell = (arb(i, arb(1)/2)+arb(1)/2)/PANELS
            f, g = integrands(T, j, r2, cell)
            length += f/PANELS
            mass += g/PANELS
    return x+length-L, C*p-mass


def certify(row):
    l4, a, b, first, second = row
    L, C = arb(l4)/4, arb(a)/b
    assert 2*L.tanh()**2 > 1-1/C
    radius = arb("1e-25")
    center = [arb(t).mid() for t in (first, second)]
    box = [arb(x, radius) for x in center]
    T, k = box
    assert T > 0 and k > 0
    t, j, r2, x, p = profile(T, k, C)
    assert t > 0 and t*t < T and 0 < r2 < 1 and 0 < x < L
    F = arb_mat([[v] for v in system(L, C, *center)])
    D = arb_mat(2, 2)
    for i in range(2):
        jet = [arb_series([val, int(i == k)]) for k, val in enumerate(box)]
        for h, y in enumerate(system(L, C, *jet, jet=True)):
            D[h, i] = y[1]
    B = arb_mat([[D[i, h].mid() for h in range(2)] for i in range(2)]).inv()
    M = arb_mat([[1, 0], [0, 1]])-B*D
    R = B*F
    bound = max((abs(R[i, 0])/radius+sum(abs(M[i, h]) for h in range(2))).upper()
                for i in range(2))
    lo = first[:22]
    assert arb(lo) < T < arb(lo)+arb("1e-20")
    print(f"L={l4}/4 C={a}/{b} Q in {lo} + (0, 1e-20), bound", bound.str(10))
    assert bound < arb(1)/8


if __name__ == "__main__":
    ctx.prec = 200
    ctx.cap = 2
    for line in DATA:
        certify(line)
