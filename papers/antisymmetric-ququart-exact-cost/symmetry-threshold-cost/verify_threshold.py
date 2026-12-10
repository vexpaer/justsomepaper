#!/usr/bin/env python3
"""Rational scalar checks of branch inequalities and isotropic threshold constants."""
from fractions import Fraction as F
import itertools as it

def pos(x):
    return max(x,0)

r=[F(i,12) for i in range(13)]
checks=0
for t,q in it.product(r, repeat=2):
    # Isotropic b/d normalized to 1 and a=q, endpoints by zero branches.
    assert pos(t-q)<=t*pos(1-q)
    assert pos(t-q)*(4*q+2)<=pos(1-q)*(4*q+2*t)
    checks+=1
print(f"{checks} exact isotropic compressed-branch inequalities")

checks=0
for k,l,b in it.product(r,r,r):
    a=F(1)
    t=k*l
    z2=(a-b*k*k)*(a-b*l*l)
    assert z2>=(a-b)**2
    # With a-b <= z and t <= 1, the following rational bound is
    # the largest possible homogeneous concurrence before filtering.
    assert pos(b*t-(a-b))<=t*pos(2*b-a)
    assert pos(b*t-(a-b))*(2*a-b)<=pos(2*b-a)*(2*a-b)
    # The diagonal balancing preserves the product of the corner entries.
    assert z2>=0
    checks+=1
print(f"{checks} exact Werner compressed-branch inequalities")

for d in range(2,101):
    a=F(1,d*(d+1))
    b=F(1,d+1)
    p=F(d,2)*(4*a+2*b/d)
    assert p==F(3,d+1)
    derivative=F(2,d-1)/(4*a+2*b/d)
    low=p*derivative**2/4
    up=F(d*d,4*(d-1))
    assert low/up==F(d+1,3*(d-1))
print("99 exact threshold-coefficient checks")
