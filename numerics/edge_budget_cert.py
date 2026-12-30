"""A posteriori balls for the optimal forward gap and opposite ratio.

The negative trial is the limiting profile cut at H/sqrt(2), shifted
down continuously to zero. The positive trial has constant modulus.
The lower bound uses the entire feasible class. R = 1 and a = 1/2.
"""
from flint import arb, ctx


def trial(p, k, eps):
    r = arb(2).sqrt()
    H = arb(25)
    s = 1-eps
    if p == 2:
        m = H.tanh()
        delta = 1/H.cosh()
        a = H.sinh().atan()
        mom = [H/r, a/r, m/r, (a+m*delta)/(2*r), (m-m**3/3)/r]
        B, C = 2*mom[2], 4*(mom[2]-mom[4])
        u = 2*B-s*s*C
        l = 2*(1-s*s)/(u+(u*u-4*B*B*(1-s*s)).sqrt())/k
        scale = s/(1-k*l*B)
        assert (scale*(1-k*l*B)-s).contains(0)
        assert (scale**2*(1-k*l*C)-1).contains(0)
        A = 2*(mom[2]-mom[4])
        V = mom[2]-2*delta*mom[1]+delta**2*mom[0]
        N = 2*(mom[4]-2*delta*mom[3]+delta**2*mom[2])-V
        I = r/3
    else:
        assert p == "inf"
        g = arb.pi()/4
        t = H-g
        delta = (-t).exp()/r
        L = [g/r, arb(1)/2, (g/2+arb(1)/4)/r]
        D = [t/r, (1-(-t).exp())/2, (1-(-2*t).exp())/(4*r)]
        scale = arb(1)
        l = eps/(2*k*L[0])
        assert (1-2*k*l*L[0]-s).contains(0)
        A = 2*(L[0]-L[2]+D[2])
        v1 = L[2]-2*delta*L[1]+delta**2*L[0]
        v2 = D[2]-2*delta*D[1]+delta**2*D[0]
        V, N = v1+v2, v1-v2
        I = g/r
    assert 0 < k*l*H/r < 1 and A > 0 and V > 0 and N > 0
    y = scale*l*l*N/(A+l*l*V/4)
    low = I-eps/((2-eps)*r)
    assert low > 0
    return 8*k*k*low**2, y, scale, 8*k*k*I**2


def verify():
    eps = arb(1)/1000000
    s = 1-eps
    for p in [2, "inf"]:
        for k, phase in [(1, 0), (2, 0), (2, arb.pi()/3), (2, arb.pi())]:
            lam = arb(1)/4 + phase**2
            low, y, a, D = trial(p, k, eps)
            gap = low/D, (1/y+lam/s)*eps**2/D
            ratio = s*low/D, a*eps**2/(y*D)
            assert 1-2*eps < gap[0] < gap[1] < 1+eps
            assert 1-3*eps < ratio[0] < ratio[1] < 1+eps
            print(f"p={p} k={k} phase={float(phase):.5f}",
                  *[x.str(13) for x in (*gap, *ratio)])


if __name__ == "__main__":
    ctx.prec = 180
    verify()
