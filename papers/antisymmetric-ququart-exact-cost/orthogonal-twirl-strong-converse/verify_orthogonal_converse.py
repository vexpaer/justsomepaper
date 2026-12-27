#!/usr/bin/env python3
"""Exact rate-exponent algebra for the spectral test."""
from fractions import Fraction as F

checks=0
for den in range(2,39):
    for j in range(1,den):
        margin=F(j,den) # d_q-R log(2), nats
        delta=margin/2
        for M in (F(1,2),F(1),F(3),F(10)):
            t=min(F(1,8),margin/(16*M))
            p=1/(F(1,2)-t)
            assert 1-2/p==2*t
            assert -2*t*(margin-delta)+8*M*t*t<=-t*margin/2
            checks+=1
print(f"{checks} exact rational Schmidt-number test-exponent checks")
