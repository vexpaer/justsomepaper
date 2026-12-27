"""Exact finite checks for primitive Tate-grid orbit and Lambert coefficient separation."""
from collections import defaultdict
from itertools import combinations
from math import gcd, prod
import sympy as S

T = S.Symbol("T")
orders = moments = lambert = 0
for n in range(3, 65):
    a = [j for j in range(1, (n+1)//2) if gcd(j,n) == 1]
    e = [j for j in range(1,n+1) if n%j == 0]
    N = n*(n+1)
    key = {}
    for j in a:
        for d in e:
            assert 0 < j*d < N and gcd(j*d,n) == d
            assert j*d not in key
            key[j*d] = (j,d)
            for ell in range(d,3*n+1):
                if gcd(ell,n)==d:
                    assert j*d <= j*ell < (n-j)*ell
                    orders += 1
    # Compare Lambert series by explicitly collecting its geometric expansions.
    pol = {j: defaultdict(int) for j in a}
    for j in a:
        for ell in range(1,n+1):
            for off, sign in ((j,1),(n-j,-1)):
                for p in range(off*ell,n+1,n*ell):
                    pol[j][p] += sign
        for k in range(1,n+1):
            assert pol[j][k] == sum((d%n==j)-(d%n==n-j)
                                     for d in range(1,k+1) if k%d==0)
            lambert += 1
    # The coefficient matrix of odd Lambert series plus E2 has full rank.
    mat = S.Matrix([[pol[j][k] for j in a]+[sum(d for d in range(1,k+1) if k%d==0)]
                    for k in range(1,n+1)])
    assert mat.rank() == len(a)+1

for n in range(3,25):
    for mset in [(-5,-1,0,2,9),(-6,-4,-3,0,8),(-7,1,5,6,8)]:
        assert S.Matrix([[m**j for m in mset] for j in range(len(mset))]).det() == \
            prod(v-u for u,v in combinations(mset,2))
        for e in [e for e in range(1,n+1) if n%e==0]:
            cyc = S.Poly(S.cyclotomic_poly(n//e,T), T)
            # Two rational test coefficient patterns. Zero status is stable
            # at all primitive conjugates, including the negative harmonics.
            for j in range(len(mset)):
                c = [sum((((7*m+3*b+j)%11)-5)*m**j for m in mset) for b in range(n)]
                c0 = S.Poly(sum(y*T**b for b,y in enumerate(c)),T).rem(cyc).is_zero
                for h in range(1,n//e+1):
                    if gcd(h,n//e)==1:
                        p = S.Poly(sum(y*T**((b*h)%(n//e)) for b,y in enumerate(c)),T)
                        assert p.rem(cyc).is_zero == c0
                        moments += 1
print(f"{orders} harmonic-order checks, {lambert} Lambert coefficients, {moments} cyclotomic moment tests")
