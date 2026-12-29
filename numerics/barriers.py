"""Rational enclosures for the atomic Dirichlet barrier construction.

The shape parameter is t=1/j, q=t**2 and c=t**3. The matrix in
integrating-factor coordinates has 4k-1 interior nodes. In every block
of four equal subintervals the three interior sites carry signed masses.
All inertia and enclosure tests use exact Python integers or fractions.
"""
from fractions import Fraction as F


def larger(k, j, r):
    """Number of reciprocals strictly greater than c*r for r>0."""
    assert k >= 1 and j >= 2 and r > 0
    # Count negative directions of r*stiffness - diag(weights).
    # The positive common multiplier is j^2 times the denominator of r.
    z = j*j
    h = r.numerator*z
    masses = (0, -(z-1)*z, 2*(z-1), -(z-1)*z)
    # Leading determinants, with zeros omitted from the sign sequence.
    prev, cur, sign, count = 0, 1, 1, 0
    for i in range(1, 4*k):
        diag = 2*h-r.denominator*masses[i % 4]
        prev, cur = cur, diag*cur-h*h*prev
        if cur:
            new = 1 if cur > 0 else -1
            count += new != sign
            sign = new
    return count


def bounds(k, j, level):
    lo, hi = 1-F(4, j**4), F(1)
    assert larger(k, j, lo) == k and larger(k, j, hi) == 0
    for _ in range(36):
        mid = (lo+hi)/2
        if larger(k, j, mid) >= level:
            lo = mid
        else:
            hi = mid
    return j**3/hi, j**3/lo


def main():
    runs = 0
    print("barriers        k      j         enclosed gap / t")
    for k in (2, 5, 12):
        for j in (5, 20, 100, 500, 10000):
            lo, hi = bounds(k, j, 1)
            last_lo, last_hi = bounds(k, j, k)
            a, b = (last_lo-hi)*j, (last_hi-lo)*j
            assert 0 < a < b <= 8
            assert b-a < F(1, 10**9)
            print(f"{k:17d}{j:8d}         {float((a+b)/2):.8f}")
            runs += 1
    print(f"{runs} rational enclosures passed")


if __name__ == "__main__":
    main()
