from fractions import Fraction as Q
from math import comb
from itertools import product
for k in range(3,130):
    m=k//2
    b=2-k%2
    c=2**(k-1)-b-k
    assert c>=0
    t=Q(c+2**m*m,2**m-b)
    d=t.numerator//t.denominator+1
    for q in (d,d+1,2*d,3*d):
        assert b+Q(c,q)<2**m*(1-Q(1,q))**m
for k in range(3,200):
    m=k//2
    E=sum(comb(k,j)*Q(1,5)**min(j,k-j) for j in range(0,k+1,2))
    assert E<=Q(8,5)**m and (k==3 or E<Q(8,5)**m)
print('exact graph and even-cut profile comparisons',127*4+197)
