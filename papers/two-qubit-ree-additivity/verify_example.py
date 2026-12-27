"""Exact auxiliary inequalities for the explicit two-copy descent example."""
from fractions import Fraction as F


def h(v):
    # Monotone decreasing on positive arguments.
    return F(25, 238)/(v*v) + F(5, 24)/v - 1


def main():
    # sigma outer block has eigenvalues 17/32, 7/32 and axis (4/5,0,3/5);
    # the two middle eigenvalues both equal 1/8.
    m, w, s = F(3, 8), F(1, 8), F(3, 32)
    r = F(5, 32)
    assert w*w + s*s == r*r
    assert (m+r, m-r) == (F(17, 32), F(7, 32))
    assert (w/r, s/r) == (F(4, 5), F(3, 5))
    eta = F(1, 2)
    assert m-r-eta*(m+r)*F(1, 2) == F(11, 128) > 0
    assert F(1, 8)*(1-eta/2) == F(3, 32) > 0

    # q = log(17/7)/2 = atanh(5/12).
    u = F(5, 12)
    n = 10
    q_lo = sum(u**(2*k+1)/F(2*k+1) for k in range(n))
    q_hi = q_lo + u**(2*n+1)/(F(2*n+1)*(1-u*u))
    assert 0 < q_lo < q_hi < F(44366, 100000)
    v_lo = F(9, 625)*h(q_hi)
    assert v_lo > F(1, 25000)

    # Along the segment up to this epsilon, the objective's second
    # derivative is bounded by 128^2; see the paper.
    e = F(1, 10**9)
    assert e < F(1, 2)
    assert F(1, 25000)*e - 8192*e*e > F(3, 10**14)
    print("Explicit two-copy improvement exceeds 3e-14 nats (exact rational inequalities).")


if __name__ == "__main__":
    main()
