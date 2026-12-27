#!/usr/bin/env python3
"""Exact rational checks of the local two-copy witness and asymptotic splice."""
from fractions import Fraction as F

def add(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0)
                 for i in range(max(len(a),len(b))))
def scale(a,t): return tuple(x*t for x in a)
def mul(a,b):
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): out[i+j]+=x*y
    return tuple(out)

# Polynomial checks on the full real half-lines, not integer sampling.
# x=d-4, L=d(d-1)(d-2). A,B,C below are L times the last CSW row.
d=(4,1)
L=mul(mul(d,(3,1)),(2,1))
d2=mul(d,d)
A=add(L,add(scale(d2,2),add(scale(d,-2),(2,))))
B=add(L,add(scale(d2,-1),add(d,(2,))))
C=add(L,(-2,))
for p in (A,B,C,add(A,scale(B,-1)),add(A,add(scale(B,2),scale(C,-1)))):
    assert all(c>=0 for c in p) and p[0]>0
assert add(A,scale(B,2))==scale(add(L,(2,)),3)
N=add(A,scale(B,2)); D=scale(add(A,B),2)
cost=add(mul(D,d),scale(mul(N,(6,1)),-1))
assert cost==(44,54,30,9,1) and all(c>0 for c in cost)

# x=d-11; 993/1000 dominates mu(d)(1+2/d)^2 via a positive polynomial.
d=(11,1); d2=mul(d,d); L=mul(mul(d,(10,1)),(9,1))
N=scale(add(L,(2,)),3)
D=scale(add(add(scale(L,2),d2),add(scale(d,-1),(4,))),2)
gain=add(scale(mul(D,d2),993),scale(mul(N,mul((13,1),(13,1))),-1000))
assert gain==(256764,11271462,4354698,631158,40530,972)
assert all(c>0 for c in gain)
print('Symbolic finite-dimension witnesses and PPT-gap polynomial pass.')

# Independent rational substitution across bounded dimensions:
# sanity check for the two signed extrema and three PPT rows.
for d in range(4,101):
    L=d*(d-1)*(d-2)
    A=1+F(2*(d+1),d*(d-2))-F(2,d*(d-1))
    B=1-F(1,d)-F(2,d*(d-1))
    C=1-F(2,d*(d-2))+F(2,d*(d-1))
    R=((1,1,-1),(F(-2*(d+1),d-2),1,F(2,d-2)),(A,B,C))
    t=(-1,F(1,2),0)
    assert tuple(F(1,d)*a+F(d-2,2*d)*b for a,b in zip(*R[:2]))==t
    lam=1/(2*(A+B))
    u=tuple(x+lam*y for x,y in zip(t,R[2]))
    m=F(3*(L+2),2*(2*L+d*d-d+4))
    assert max(map(abs,u))==m and 0<m<F(3,4)
    s=(-B/(A+B),A/(A+B),0)
    assert sum(map(abs,s))==1
    assert all(sum(x*y for x,y in zip(v,s))>=0 for v in R)
    assert sum(x*y for x,y in zip(s,t))==m
    if d>=11: assert m*(1+F(2,d))**2 < F(993,1000)

# Parity comparison via the 14-site universal separable cap, then a
# monotone squared-purity bound beginning at n=28.
assert (1+F(13,11)**27)/128 < F(25,27)
assert F(3,4)**14+F(993,1000)**14 < F(25,27)
# Rational qutrit-rich comparison and induction multipliers.
for k in (6,7):
    assert F(3**(k//2)*2**(k%2),1+F(5,3)**k)>F(27,25)
assert F(5,3)**2<3
assert F(5,3)**4*F(9,8)==F(625,72)<9
print('Both unlimited-length regimes pass, including both qutrit parities.')
