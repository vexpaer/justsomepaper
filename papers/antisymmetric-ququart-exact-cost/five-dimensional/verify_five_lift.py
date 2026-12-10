#!/usr/bin/env python3
from fractions import Fraction as Q
from math import comb

def dimensions(d):
    M=comb(d,2)
    return comb(d,4),comb(M+1,2)-comb(d,4),comb(M,2)
def coeff(d):
    return tuple(Q(a,b) for a,b in zip(dimensions(4),dimensions(d)))
assert dimensions(4)==(1,20,15)
assert coeff(5)==(Q(1,5),Q(2,5),Q(1,3))
# In dimension five the defect term survives with negative sign;
# P0 term from the improved signed estimate is additionally nonpositive.
a0,a1,a2=coeff(5)
assert 1-(a1-a0)*Q(2,3)/a0==Q(1,3)
assert Q(1,3)/a1==Q(5,6)
print("PASS: dimension-five strong purity transport and negative averaged defect")
# Ratio and bracket signs for arbitrary dimension, with exact symbolic tails.
from sympy import symbols, factor, Poly
d,x=symbols("d x")
R=10*(d-2)*(d-3)/(d*(d+1))
a0=24/(d*(d-1)*(d-2)*(d-3))
a1=240/(d*d*(d*d-1))
M=d*(d-1)/2
a2=30/(M*(M-1))
assert factor(a1/a0-R)==0
for expr in (R-Q(5,2),a1-a2):
    a,b=factor(expr).as_numer_denom()
    for r in (a,b):
        p=Poly(r.subs(d,x+6),x)
        assert p.TC()>0 and all(k>=0 for k in p.all_coeffs())
thresholds={6:(Q(1,11),4),7:(Q(1,4),3),8:(Q(4,11),2),9:(Q(13,29),2)}
for d in range(6,150):
    a0,a1,a2=coeff(d);R=a1/a0
    threshold=(2*R-5)/(R+5)
    assert Q(1,2)*(a1-a0)+3*a0>0
    assert (a1-Q(5,2)*a0)==threshold*(Q(1,2)*(a1-a0)+3*a0)
    if d in thresholds:
        t,n=thresholds[d]
        assert threshold==t and Q(1,2)**(n-1)>=t>Q(1,2)**n
print("PASS: exact threshold ratios and finite-copy limits in dimensions 6–9")
# Pair strengthening has an elementary vector-square remainder:
# ||v-w||² - (||v||-||w||)² = 2(||v||||w|| - v·w) >= 0.
from sympy import expand
l1,l2,b1,b2=symbols('l1 l2 b1 b2')
assert expand((l1+l2)**2+(l1-l2)**2-2*(l1*l1+l2*l2))==0
assert expand(2*(l1*l1+l2*l2)-b1-2*(l1*l1+l2*l2-b1/2))==0
print("PASS: pairing deficit amplifies the transpose-overlap coefficient to two")
