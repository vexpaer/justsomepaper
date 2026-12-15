#!/usr/bin/env python3
"""Replay formal half-period coefficients and example supersingular reductions."""
from fractions import Fraction
import sympy as S

A, B, C, W, t, k = S.symbols("A B C W t k")
for q in range(2, 402):
    Aq = A/q + k*W/q**2
    T = q*t
    raw = S.Matrix([Aq, T**2*Aq-T*B, (1+T)**2*Aq-(1+T)*B])
    basis = S.Matrix([[1,0,0],[-1,-1,1],[0,1,0]])*raw
    assert [S.factor(z) for z in basis.diff(k)] == [W/q**2, 2*W*t/q, W*t**2]
    forms=[A/q+k*W/q**2, 2*t*A-B+2*t*k*W/q, q*(t*t*A-t*B)+t*t*k*W]
    assert all(S.expand(x-y)==0 for x,y in zip(forms,basis))

assert Fraction(-6912,23).denominator != 1
for p in (59,97,109,157,227,1321):
    assert S.isprime(p) and p not in (2,3,23)
    squares = {x*x % p for x in range(1,p)}
    chars = [0 if not y else 1 if y in squares else -1
             for y in ((x*x*x-x+1)%p for x in range(p))]
    assert sum(chars)==0, p
print("PASS: 400 exact half-period coefficient matrices and six supersingular point counts.")
