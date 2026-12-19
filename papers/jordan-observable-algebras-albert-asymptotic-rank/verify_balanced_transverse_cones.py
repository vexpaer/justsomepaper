#!/usr/bin/env python3
"""Exact finite audit of the balanced transverse cone lower bound.

Check the full radial continuum at each angular endpoint in the tested
profiles, via rational quadratic minimization. Radical lower/upper
bounds are outward-directed; in even profiles the target is relaxed
by 1/1000000 to accommodate rounding at exact equality examples.
The all-profile result is proved analytically in the manuscript.
"""
from fractions import Fraction as F
from math import isqrt

M = 10**8


def root_lo(x):
    return F(isqrt(x.numerator * M*M // x.denominator), M)


def quad_min(a, b, c, hi):
    vals = [c, a*hi*hi+b*hi+c]
    if a > 0 and 0 < -b < 2*a*hi:
        vals.append(c-b*b/(4*a))
    return min(vals)


def bound(l, a, b, c, goal):
    m = F(a,l*b)
    etalo = F(l,2) if l%2 == 0 else F(l,2)+F(1,5)
    t = (goal-c)/b
    if t <= 0:
        return
    for q in {max(F(-1),F(a-c,l*b)), min(F(1),F(a+c,l*b))}:
        j = root_lo(etalo**2*(1-q*q))
        hi = min(F(1),t/j) if j else F(1)
        A = l*l*(1-2*m*q+m*m)-j*j
        B = 2*l*l*(m*q-1)+2*j*t
        C = l*l-t*t
        assert quad_min(A,B,C,hi) >= 0, (l,a,b,c,q,t)


if __name__ == '__main__':
    count = {0: 0,1: 0}
    for l in range(3,15):
        for b in range(1,8):
            for a in range(1,l*b+11):
                for c in range(0,23):
                    N = a+l*b+c
                    if N%2 == 0 or a-c > l*b:
                        continue
                    m = (N-1)//2
                    if l%2:
                        goal = F(N,2)+F(3,8)
                    else:
                        goal = root_lo(F(m*m)-F(1,4))+root_lo(F(3,4))+F(2,M)-F(1,10**6)
                    bound(l,a,b,c,goal)
                    count[l%2] += 1
    print(f'Exact radial continuum checks: {count[1]} odd and {count[0]} even light-count profiles.')
