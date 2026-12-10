#!/usr/bin/env python3
"""Exact symbolic sign/identity checks and independent direct tensor tests."""
from fractions import Fraction as Q
from itertools import product
from math import prod
import sympy as S

d, x = S.symbols("d x")
f = S.factor
a, b = 2*(d+1)/(d-2), 2/(d-2)
L = d*(d-1)*(d-2)
A, B, C = (L+2*d*d-2*d+2)/L, (L-d*d+d+2)/L, (L-2)/L
X, Y, Z = S.Matrix([[1,1,-1],[-a,1,b],[A,B,C]]).tolist()
R = S.Matrix([X,Y,Z])
t = S.Matrix([[-1,S.Rational(1,2),0]])
I = S.ones(1,3)
g = S.Matrix([-(2*d-5)/(6*d),(d-1)/(3*d),1/(2*d)])
s, v = S.Matrix([-B,A,0]), S.Matrix([B,A,0])
m = f(a*B-A)
h = v+2*m*g
j = S.diag(1,1,-1)*h
H = 2*d**4-3*d**3+d*d-8*d-8
r0 = (2*d-1)/(3*d)
r = 3*d*(L+2)/(2*H)
c = d*(d-1)*(d*d-10*d+4)/(2*H)
w0 = r0*I-(1/(2*(a+1)))*R[1,:]
w = r*(I-2*R[1,:]/d)
u = t+c*R[2,:]

def eq(left, right):
    delta = left-right
    if isinstance(delta,S.MatrixBase):
        assert all(f(entry)==0 for entry in delta), delta
    else:
        assert f(delta)==0, delta

def positive(expr, lower):
    num, den = S.cancel(expr).as_numer_denom()
    if S.Poly(den,d).LC()<0:
        num, den = -num, -den
    for poly in (num,den):
        p = S.Poly(poly.subs(d,x+lower),x)
        assert p.TC()>0 and all(k>=0 for k in p.all_coeffs()), (lower,expr,p)

eq(S.Matrix([[2/(d*(d-1)),1/d,1]])*R,I)
eq(S.Matrix([[1/d,(d-2)/(2*d),0]])*R,t)
eq(R*g,S.Matrix([0,1,0]))
eq((R*v)[1],-m)
eq((R*s)[2],0)
eq(h[2],m/d)
eq(I*h,I*v+S.Matrix([2*m/d]))
eq(I*j,I*v)
eq(t*h,t*j)
eq(w[0],-u[0]); eq(w[1],u[1])
eq((t*s)[0], r*(I*h)[0])
eq(w0[0],1); eq(w0[1],S.Rational(1,2))
eq(r-r0,(d+1)*(d*d-10*d+4)*(d*d-2*d-4)/(6*d*H))
mu = 3*(L+2)/(2*(2*L+d*d-d+4))
for val in (A,B,C,m,H,A-B,h[0],h[1],h[2],*(R*j),mu-r0):
    positive(val,4)
for val in (c,w[0],w[1],w[2]-u[2],mu-r,r-r0):
    positive(val,10)
for dim in range(4,10):
    for val in (w0[2], 2*r0/d-1/(2*(a+1))):
        assert val.subs(d,dim)>0
assert r.subs(d,10)==S.Rational(5415,8506)
assert S.limit(r,d,S.oo)==S.Rational(3,4)
print("PASS: exact identities, branch signs, positive polynomial tails, limiting rate")

def local(dim):
    if dim==2: return (((Q(1),),),(Q(1,2),),(Q(1),)*4,Q(1,2))
    if dim==3: return (((Q(1),Q(-1)),(Q(1),Q(2))),(Q(1,2),Q(0)),((Q(1),Q(0)),)*4,Q(1,2))
    # Direct rational local formulas, independent of numeric optimization.
    ell=dim*(dim-1)*(dim-2)
    aa,bb=Q(2*(dim+1),dim-2),Q(2,dim-2)
    AA,BB,CC=Q(ell+2*dim*dim-2*dim+2,ell),Q(ell-dim*dim+dim+2,ell),Q(ell-2,ell)
    rows=((Q(1),Q(1),Q(-1)),(-aa,Q(1),bb),(AA,BB,CC))
    tt=(Q(-1),Q(1,2),Q(0))
    if dim<10:
        vecs=((-Q(1),aa,Q(0)),(Q(1),aa,Q(0)),(Q(1),aa,Q(0)),(Q(1),aa,Q(0)))
        bound=(aa+2)/(2*(aa+1))
    else:
        ss=(-BB,AA,Q(0)); vv=(BB,AA,Q(0))
        mm=aa*BB-AA
        hh=(BB-mm*Q(2*dim-5,3*dim), AA+mm*Q(2*(dim-1),3*dim), mm/dim)
        vecs=(ss,vv,hh,(hh[0],hh[1],-hh[2]))
        bound=(BB+AA/2)/sum(hh)
    return rows,tt,vecs,bound

def audit(profile):
    data=list(map(local,profile))
    # For the trivial singlet use a four-vector system as at other sites.
    data=[(r,t,tuple((z,) for z in v) if q==2 else v,b)
          for q,(r,t,v,b) in zip(profile,data)]
    cols=list(product(*(range(len(z[1])) for z in data)))
    probs=[sum(prod(data[i][2][k][j] for i,j in enumerate(col)) for k in range(4)) for col in cols]
    mass=sum(probs)
    assert mass>0
    assert all(p>=0 for p in probs)
    for col,p in zip(cols,probs):
        if sum((dim>=3 and j==len(data[i][1])-1) for i,(j,dim) in enumerate(zip(col,profile)))%2:
            assert not p
    for row in product(*(range(len(z[0])) for z in data)):
        assert sum(p*prod(data[i][0][k][j] for i,(k,j) in enumerate(zip(row,col))) for p,col in zip(probs,cols))>=0
    obj=sum(p*prod(data[i][1][j] for i,j in enumerate(col)) for p,col in zip(probs,cols))/mass
    cap=prod(z[3] for z in data)
    assert cap/4<=obj<=cap, (profile,obj,cap)
    return True

profiles=[(i,j) for i in (2,3,4,6,9,10,11,15,100) for j in (2,3,5,7,9,10,14,20)]
profiles += [(3,4,8,9),(2,3,6,10),(4,10,10,11),(6,7,8,9),(9,10,11,12),(10,10,10,10),(111,17,9,2)]
for profile in profiles:
    audit(profile)
print(f"PASS: all {len(profiles)} direct mixed-profile tensors are nonnegative, PPT and parity-preserving")
