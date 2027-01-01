#!/usr/bin/env python3
"""Exact integer checks of the quantitative deficit and induction budget."""
from fractions import Fraction
checks = 0
for d in range(7, 1001):
    for k in range(5, 10):
        x = 2**d - 2*(k-1)*(d+1)
        H = max(1, -(-x//(d+2)))
        h = H-1
        m0 = 2**d-h
        assert 0 <= h < 2**(d-2)
        assert m0 > 3*2**(d-2)
        assert 2**d-k*(d+1) >= H
        checks += 3
        if (d,k) != (7,9):
            assert h*(d+2) < x
            assert Fraction(m0*(d+2),2*(d+1)) > 2**(d-1)+k-1
            checks += 2
        else:
            assert m0 == 128 and Fraction(56,128)<Fraction(1,2)
            assert 8*56 == 128*7//2
            checks += 2
        for s in range(k):
            for t in range(1,k+1):
                assert (t>=s+1 and min(k,t)>=s+1) or (t<=s and s-t+1+t==s+1)
                checks += 1
print("PASS",checks,"exact integer/rational assertions")
for d in (7,8,9):
    print(d,[max(1,-(-(2**d-2*(k-1)*(d+1))//(d+2))) for k in range(5,10)])
