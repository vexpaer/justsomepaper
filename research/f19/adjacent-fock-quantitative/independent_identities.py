#!/usr/bin/env python3
from fractions import Fraction as F
from math import comb,factorial
count=0
for n in range(1,10):
 p=[F((-1)**n*(-2)**k*comb(n,k),factorial(k)) for k in range(n+1)]
 if sum(x*factorial(k) for k,x in enumerate(p))!=1:raise ArithmeticError(('integral',n))
 d=[p[k+1]*(k+1) for k in range(n)]
 r=[F((-1)**n*(-2)**k*comb(n,k+1),factorial(k))*(-2) for k in range(n)]
 if d!=r:raise ArithmeticError(('derivative',n))
 count+=2
print(count,'exact diagonal integrals and associated-Laguerre derivative identities passed.')
