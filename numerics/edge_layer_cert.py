"""Positive layers at one or two Dirichlet ends, a = s = 1/2.

Upper bounds use disjoint trials with both constraints exact. Lower
bounds use the complementary amplitude for every admissible weight.
All inequalities use Arb with no conversion to binary floats.
"""

from flint import arb, ctx


def moments(z, q):
    """Return C_q(z) and M_q(z) by integration by parts."""
    assert q >= 2 and q % 2 == 0
    C = z
    t = z
    for i in range(2, q+1, 2):
        t *= 1-z*z
        C, M = (t+i*C)/(i+1), C
    return C, M


def bracket(q, j):
    assert j in (1, 2)
    s = a = arb(1)/2
    B = j*a/(a/j).tanh()
    G = 2*(1+s)*B*q*s**q/(arb.pi()*j*j)
    # The sup bound on f is one. No inverse integrals needed.
    C, _ = moments(arb(1), q)
    xi = 1-arb(2)**(-q//4)
    r = s*(1-arb(q).log()/q)
    assert 0 < xi < 1 and 0 < r < s
    ell = (s**q-r**q)/(j*C)
    lo = (xi+r)*B/(j*C/ell+a*a+B*xi/(1-xi))
    # Negative material occupies width 1/q around the peak.
    width = arb(1)/q
    n = s/(q*(1+s))
    p = arb(q)/(q-1)
    P = s+n
    u = width*(n/width)**p
    z = arb(1)/2
    N, M = moments(z, q)
    ell_pos = P**q/(j*M)*(N/(M*(1-u)))**(q-1)
    assert 0 < u < 1 and 0 < N < M and ell_pos > 0
    assert (P**p*(j*ell_pos)**(1-p)*N/M**p+u-1).contains(0)
    # Reserve an upper bound on the positive layer at each Dirichlet end.
    cut = ell_pos*z*(1-z*z)**(-q//2)
    length = 1-j*cut
    assert length > width and cut > 0
    peak_cost = j*a/(a*length/j).tanh()
    height = (a*(length-width)/j).sinh()/(a*length/j).sinh()
    assert peak_cost > 0 and height > 0
    Y = n*height**2/peak_cost
    X = P*ell_pos/(q*j*M)
    hi = X/Y
    assert 0 < lo < hi
    return G, lo/G, hi/G


def verify():
    for j in [1, 2]:
        old = arb(1)
        for q in [128, 512, 1024, 2048, 4096]:
            leading, low, high = bracket(q, j)
            print(f"j={j} q={q}", *[x.str(13) for x in (leading, low, high)])
            assert high-low < old
            old = high-low
            if q >= 1024:
                assert 1000*low > 998 and 1000*high < 1003
            if q == 4096:
                assert 10000*low > 9994 and 10000*high < 10008


if __name__ == "__main__":
    ctx.prec = 1408
    verify()
