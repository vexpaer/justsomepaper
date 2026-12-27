"""Exact arithmetic checks of frequency counts and exponent bookkeeping.
The analytic proof and rank-nullity argument are independent of these tests.
"""
from itertools import combinations
from math import gcd, lcm
from fractions import Fraction as F

def e(q):
    return q // gcd(q, 2)

def density(Q):
    return sum(F(1,e(q)) for q in Q)

triples = [q for q in combinations(range(3,13),3) if density(q)>1]
assert triples == [(3,4,5),(3,4,6),(3,4,8),(3,4,10),(4,5,6),(4,6,8),(4,6,10)]
assert density((3,4,5))-1 == F(1,30)
assert density((3,4,6))-1 == F(1,6)
assert max(map(density, combinations(range(3,33),2))) == F(5,6)
cases=0
for N in range(3,7):
    for Q in combinations(range(3,16),N):
        delta=density(Q)-1
        if delta<=0: continue
        L=lcm(*map(e,Q))
        for K in (1,2,4,8):
            M=L*K
            count=sum(M//e(q)+1 for q in Q)
            assert count==(1+delta)*M+N
            assert sum(len(range(0,M+1,e(q))) for q in Q)==count
            exponent=2*(1+delta/2)*M-2*(count-1)
            assert exponent==-delta*M-2*(N-1)
            assert exponent.denominator==1 and exponent<0
            cases+=1
        # Use exact fractions for the squared tail bound. Its ratio between
        # successive K is ((a*(K+1)+N)/(a*K+N))*2**(-delta*L).
        # Since delta*L is a positive integer and dimension ratio < 2, it decreases.
        a=(1+delta)*L
        assert (delta*L).denominator==1 and delta*L>=1
        assert F(2*a+N,a+N)*F(1,2**int(delta*L))<1
print('supercritical triples:',triples)
print('frequency-count / exact exponent cases:',cases)
print('ALL CHECKS PASSED (exact integer/rational; analytic theorem is not a numerical extrapolation)')
