#!/usr/bin/env python3
"""Finite independent checks of the integration and test-exponent formulas."""
from fractions import Fraction as F
from math import sqrt, acosh, tanh, log

# Integer q finite exact scalar Dirichlet comparison.
vals=[F(j,9) for j in range(1,15)]
count=0
for q in (2,4,6,8):
    for x in vals:
        for y in vals:
            assert (x-y)*(x**(q-1)-y**(q-1)) >= F(4*(q-1),q*q)*(x**(q//2)-y**(q//2))**2
            count+=1
print(f"{count} exact rational scalar Dirichlet-form tests")
# At the claimed maximizer of A*tanh(x)-B*x the derivative is zero,
# and the value agrees with the closed form (floating cross-check only).
for A in (1.0,2.5,5.1):
    for ratio in (.01,.1,.5,.93,.999):
        B=A*ratio
        x=acosh(sqrt(A/B))
        peak=A*sqrt(1-B/A)-B*x
        assert abs(A*(1-tanh(x)**2)-B)<1e-12
        assert abs(A*tanh(x)-B*x-peak)<1e-12 and peak>0
        assert peak>=max(A*tanh(j*x/50)-B*j*x/50 for j in range(100))-2e-12
print("15 numerical cross-checks of the closed-form test exponent")
