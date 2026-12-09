#!/usr/bin/env python3
"""Exact algebra checks of the two-copy PPT primal barrier."""
from fractions import Fraction as F
from math import prod

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

t=(-1,F(1,2),0)
e=(0,1,0)
g=(-F(1,2),F(1,2),0)
a=tuple(map(abs,g))
R=((1,1,-1),(-2,1,0),(1,1,1))
assert tuple(dot(r,g) for r in R)==(0,F(3,2),0)
assert tuple(dot(r,a) for r in R)==(1,-F(1,2),1)
assert tuple(dot(r,e) for r in R)==(1,1,1)
assert (dot(t,g),dot(t,a),dot(t,e))==(F(3,4),-F(1,4),F(1,2))
# Independently replay all orbit types for the first twelve lengths.
for n in range(1,13):
    for n1 in range(n+1):
        for n2 in range(n+1-n1):
            n3=n-n1-n2
            b=(0,F(3,2),0)
            c=(1,-F(1,2),1)
            assert prod(x**z for x,z in zip(b,(n1,n2,n3)))+prod(x**z for x,z in zip(c,(n1,n2,n3)))+F(1,2)>=0
    lower=F(2,3)*(F(3,4)**n+(-F(1,4))**n+F(1,2)**(n+1))
    assert 0<lower<=F(3,4)**n
for d in range(4,101):
    L=d*(d-1)*(d-2)
    A,B,C=(F(L+2*d*d-2*d+2,L),F(L-d*d+d+2,L),F(L-2,L))
    R=((1,1,-1),(F(-2*(d+1),d-2),1,F(2,d-2)),(A,B,C))
    s=(-B/(A+B),A/(A+B),0)
    a=tuple(map(abs,s))
    K=2*A/(A+B)
    assert sum(a)==1 and sum(s)>0
    assert all(dot(r,s)>=0 and abs(dot(r,a))<=K*dot(r,e) for r in R)
    assert abs(dot(t,a))<dot(t,s)==(A+2*B)/(2*(A+B))
    assert dot(t,s)/K==(A+2*B)/(4*A)
# y=d-4; check (2A-(a-1)B) times L(d-2) > 0,
# written directly rather than relying on point substitutions.
def poly_mul(p,q):
    a=[0]*(len(p)+len(q)-1)
    for i,v in enumerate(p):
        for j,w in enumerate(q):
            a[i+j]+=v*w
    return a
L=poly_mul(poly_mul([4,1],[3,1]),[2,1])
# L A = L+2d^2-2d+2; L B = L-d^2+d+2.
AL=[v+w for v,w in zip(L,[26,14,2,0])]
BL=[v+w for v,w in zip(L,[-10,-7,-1,0])]
pol=[u-v for u,v in zip(poly_mul([4,2],AL),poly_mul([8,1],BL))]
assert pol==[88,94,41,10,1]
print("Full limiting LP primal and finite-dimensional obstruction: exact checks pass.")
