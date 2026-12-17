"""Rational endpoint and unequal-slope checks (not a Lean proof)."""
from fractions import Fraction as Q
from math import comb, isqrt

SCALE = 10**22
BOXES = (
    (4, "0.953032168", "0.953036582"),
    (5, "0.972621766462", "0.972621775893"),
    (6, "0.9821124489665", "0.9821124491154"),
    (8, "0.99066657738444613", "0.99066657738444743"),
)


def root_floor(x):
    """Rational lower bound on the nonnegative square root."""
    q = x * SCALE**2
    a = Q(isqrt(q.numerator // q.denominator), SCALE)
    assert a*a <= x < (a+1/SCALE_Q)**2
    return a


SCALE_Q = Q(SCALE)


def krawtchouk(n, ell, j):
    return sum(comb(ell, i) * (-3)**i * comb(n-ell, j-i)
               for i in range(max(0, j-(n-ell)), min(ell, j)+1))


def excludes(n, f):
    t = 1/f - 1
    k = [[krawtchouk(n, ell, j) for j in range(n+1)]
         for ell in range(n+1)]
    alpha = [Q(1)] + [root_floor(t**j * n / (n-j)) for j in range(1,n)]
    ev = [sum(a * b for a,b in zip(alpha,row)) for row in k]
    cap = min((ev[0]-ev[ell])/(3**ell-1) for ell in range(2,n+1,2))
    assert cap > 0
    alpha.append(cap)
    ev = [v + cap*(-3)**ell for ell,v in enumerate(ev)]
    assert all(v <= ev[ell % 2] for ell,v in enumerate(ev))
    # Independently compare swap-support maximum with the localized P.
    a = (3*ev[0]+ev[1])/4 - 1
    assert a == sum(comb(n-1,j)*alpha[j] for j in range(1,n))
    return a * sum(comb(n,j)*t**j/alpha[j] for j in range(1,n+1)) < 1


def includes(n, f):
    t = 1/f - 1
    d = 1 << n
    remainder = 1 - Q(d,4)*t**n
    assert remainder > 0 and Q(d+4,4)*(1-f)**n < 1
    assert all(n*t**j/(n-j) < remainder for j in range(1,n))
    b = sum(root_floor(Q(comb(n,j)*comb(n-1,j))*t**j)
            for j in range(1,n))
    assert b + Q(n-1,SCALE) < 1  # r is below the reference root.
    return b*b > remainder


def sign_radical(o,e):
    """Sign of 1 - sqrt(2o) - sqrt(e), exactly."""
    c = 1-2*o-e
    if c < 0:
        return -1
    v = c*c-8*o*e
    return (v > 0) - (v < 0)


def verify_slope(c, should_pass):
    h = Q(1, 10**15)

    def parity(x):
        return x*(2+c)+c*x**3, x*x*(1+2*c)

    lo,hi = 0,10**15//4
    while hi-lo > 1:
        mid = (lo+hi)//2
        sign = sign_radical(*parity(mid*h))
        if sign > 0:
            lo = mid
        else:
            hi = mid
    x_lo,x_hi = lo*h,hi*h
    assert sign_radical(*parity(x_lo)) > 0 > sign_radical(*parity(x_hi))
    # Other two shadow inequalities hold for the entire 0<c<=1 slice.
    boundary = (1-c)/(1+c)
    assert (x_lo*x_lo > boundary) if should_pass else (x_hi*x_hi < boundary)
    # Check the sign of each color feasibility via interval inequalities.
    s_lo,s_hi = (x_lo,x_lo,c*x_lo),(x_hi,x_hi,c*x_hi)
    if should_pass:
        for i,j,k in ((0,1,2),(0,2,1),(1,2,0)):
            assert s_lo[k]*(s_lo[i]+s_lo[j])*(1+s_lo[i]*s_lo[j]) > (
                s_hi[i]**2+s_hi[j]**2-2*(s_lo[i]*s_lo[j])**2)
    else:
        assert s_hi[2]*(s_hi[0]+s_hi[1])*(1+s_hi[0]*s_hi[1]) < (
            s_lo[0]**2+s_lo[1]**2-2*(s_hi[0]*s_hi[1])**2)
    return "sharp" if should_pass else "excluded"


def verify_split_witness():
    """Replay in the computational basis before twirling, exactly."""
    z,h = Q(1,2),Q(1,10)
    y = {0:Q(0), 1:-h, 2:-h, 4:Q(0), 7:Q(0),
         3:1-z+h, 5:1-z, 6:1-z}
    l = 2+z+h
    lam = l/(l+1)
    norms = set()

    def chi(mask,word):
        return (-1)**((mask & word).bit_count() % 2)

    for s,t in ((1,2),(1,4),(2,7),(2,4),(1,7)):
        u = s ^ t
        coeff = [Q(1) if m == 0 else
                 -(1-y[m])/l if m in (s,t,u) else Q(0)
                 for m in range(8)]
        diag = [sum(a*chi(m,w) for m,a in enumerate(coeff)) for w in range(8)]
        assert sum(v == 0 for v in diag) == 2
        powers = [sum(diag[w]*chi(m,w) for w in range(8))**2/64
                  for m in range(8)]
        assert powers == [a*a for a in coeff]
        assert powers[0] == lam * sum(powers[m]/(1-y[m]) for m in range(8))
        norms.add(sum(powers))
    assert len(norms) == 2  # mixing the unnormalized seeds is material.


def verify_two_equal(q, c_lower, c_upper):
    """Bound certified slopes of a couple of non-parity witnesses."""
    def sqrt_iv(a,b):
        return root_floor(a), root_floor(b)+1/SCALE_Q

    m = 2/(1+q*q)
    u,v = sqrt_iv(m,m)
    w,z = sqrt_iv(m+1/q,m+1/q)
    yl,yu = 1/(v+z),1/(u+w)
    xl,xu = yl**2,yu**2
    pl,pu = u*yl,v*yu
    zl,zu = sqrt_iv(2*xl/(1+xu**2),2*xu/(1+xl**2))
    ll,lu = (1+zl)/(1-pl),(1+zu)/(1-pu)
    hl,hu = pl*ll-1,pu*lu-1
    assert 0 < hl < hu < zl
    cl = (1-q*q)/(lu**2*xu*(1+xu**2))
    cu = (1-q*q)/(ll**2*xl*(1+xl**2))
    assert Q(c_lower) < cl < cu < Q(c_upper)


def main():
    for n,lo,hi in BOXES:
        assert includes(n,Q(lo)) and excludes(n,Q(hi))
        print(f"n={n}: {lo} < F_(D-2,n) < {hi} [rational]")
    for c,yes in ((Q("0.9760704162778"),False),
                  (Q("0.9760704162780"),True),
                  (Q("0.99"),True),(Q("0.97"),False)):
        print(f"heterogeneous 1:1:{c}: parity root {verify_slope(c,yes)}")
    verify_split_witness()
    print("split witness: five exact diagonal seeds, two distinct norms")
    verify_two_equal(Q(3,4), "0.49267456519617", "0.49267456519618")
    verify_two_equal(Q(9,10), "0.17109101237794", "0.17109101237796")
    print("two-equal non-parity branch: two exact rational slope enclosures")


if __name__ == "__main__":
    main()
