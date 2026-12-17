#!/usr/bin/env python3
"""Exact finite certificates for the five-grade and torus refinements."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import prod

SCALE = 10**9
def root_lower(x, k):
    x *= SCALE**k
    lo, hi = 0, 1 << ((x.bit_length()+k-1)//k)
    while hi-lo > 1:
        mid = (lo+hi)//2
        if mid**k <= x:
            lo = mid
        else:
            hi = mid
    assert lo**k <= x < (lo+1)**k
    return F(lo, SCALE)

def four_inputs(u,v,is_alt):
    b1 = root_lower((u*u*v)**3,4)
    if is_alt and u == 2:
        b3 = root_lower((2*v)**3, 4)
    else:
        r=u//2
        s=u-r
        factor = 2**3 if is_alt and r==2 else r**4
        b3=root_lower(2**16*factor*(r*s)**9*v**12,16)
    return b1,b3

checked=0
for n in range(3,64):
    a=2*n//3
    if 2*a==n: a+=1
    b=n-a
    assert a!=b and 81*(a*a*b)**3 > (n*n-1)**4
    checked+=1
    a=(n+1)//3
    b=n-2*a
    for alt in (False,True):
        if (not alt and n<12) or (alt and n==4):
            continue
        u,v=(2*a,2*b) if alt else (a,b)
        assert 2*u!=v
        b1,b3=four_inputs(u,v,alt)
        d=n*(2*n-1)-1 if alt else n*(n+1)//2-1
        assert 27*(b1**3+2*b3**3)>d**3,(n,alt)
        for tag,k in [(('plus',12),7847), (('minus',5),4598)]:
            if (('minus' if alt else 'plus'),n)==tag:
                assert 27*(b1**3+2*b3**3)>F(k,100)**3
        checked+=1

def mat(terms):
    d={}
    for i,j,c in terms:
        d[i,j]=d.get((i,j),0)+c
    return {k:v for k,v in d.items() if v}
def mult(a,b):
    return mat((i,l,u*v) for (i,j),u in a.items() for (k,l),v in b.items() if j==k)
def trace(a):
    return sum(v for (i,j),v in a.items() if i==j)
def tri(a,b,c):
    return trace(mult(mult(a,b),c))+trace(mult(mult(b,a),c))

def pair(i,j,eps):
    def h(x):
        return eps if x<0 else 1
    return mat([(i,-j,h(j)),(j,-i,eps*h(i))])

support=0
for n in range(3,33):
    diagonal={i:2**i for i in range(1,n)}
    diagonal[n]=-sum(diagonal.values())
    h=mat((i,i,v) for i,v in diagonal.items())
    for i,j in combinations(range(1,n+1),2):
        assert tri(h,{(i,j):1},{(j,i):1})!=0
        support+=1
    assert tri({(1,2):1},{(2,3):1},{(3,1):1})!=0
    support+=1

for eps in (-1,1):
  for m in range(2 if eps==1 else 3,19):
    for odd in (False,True) if eps==1 else (False,):
        if not odd and m==2:
            continue
        labels=[j for j in range(-m,m+1) if j or odd]
        eigen={i:2**i for i in range(1,m+(1 if odd else 0))}
        if odd:
            eigen[0]=-2*sum(eigen.values())
        else:
            eigen[m]=-sum(eigen.values())
        hh=mat((i,i,eigen[abs(i)]) for i in labels)
        assert trace(hh)==0
        pairs=combinations_with_replacement(labels,2) if eps==1 else combinations(labels,2)
        counts=[0,0,0]
        for i,j in pairs:
            if i+j==0:  # zero weight iff the signed basis labels are opposite
                continue
            assert tri(hh,pair(i,j,eps),pair(-i,-j,eps))!=0,(eps,m,odd,i,j)
            support+=1
            k=(i==j)*1+(i==0 or j==0)*2
            counts[k]+=1
        cross,long,single=counts
        assert cross==2*m*(m-1)
        if eps==-1:
            assert long==single==0
            assert tri(pair(1,-2,eps),pair(2,-3,eps),pair(3,-1,eps))!=0
            support+=1
        else:
            assert long==2*m and single==2*m*odd
            assert tri(pair(1,1,eps),pair(-1,2,eps),pair(-1,-2,eps))!=0
            support+=1
            if m>=3:
                assert tri(pair(1,-2,eps),pair(2,-3,eps),pair(3,-1,eps))!=0
                support+=1
            if odd:
                assert tri(pair(-1,-1,eps),pair(1,0,eps),pair(1,0,eps))!=0
                support+=1
                mixture=[F(3,2*(m+1)),1-F(3,m+1),F(3,2*(m+1))]
            else:
                mixture=[F(3,m),1-F(3,m),F(0)]
            assert all(x>=0 for x in mixture) and sum(mixture)==1
            assert [mixture[0]*F(2,3)+mixture[1],(mixture[0]+mixture[2])/3,mixture[2]*F(2,3)]==[F(x,sum(counts)) for x in counts]
            support+=1

# Verify trace compensation and grade-three polarization against independent
# full matrix multiplications, over both form types and various dimensions.
import sympy as sp
samples=0
for eps in (1,-1):
    for u,v in product((2,3,4),(2,4)):
        J=sp.eye(v) if eps==1 else sp.BlockDiagMatrix(*([sp.Matrix([[0,1],[-1,0]])]*(v//2))).as_explicit()
        zero=lambda x,y:sp.zeros(x,y)
        A=sp.Matrix(u,u,lambda i,j: (i*31+j*19+i*j+1)%11-5)
        B=-F(2,v)*sp.trace(A)*sp.eye(v)
        K=sp.diag(A,B,A.T)
        for t in range(1,17):
            P=sp.Matrix(u,v,lambda i,j:(i*t*11+j*7+i*j*t+t*t)%23-11)
            D=sp.Matrix(u,v,lambda i,j:(i*13+j*t*17+i*j*t+t)%19-9)
            R=D.T
            X=lambda Z:sp.BlockMatrix([[zero(u,u),Z,zero(u,u)],[zero(v,u),zero(v,v),J.inv()*Z.T],[zero(u,u),zero(u,v),zero(u,u)]]).as_explicit()
            Y=sp.BlockMatrix([[zero(u,u),zero(u,v),zero(u,u)],[R,zero(v,v),zero(v,u)],[zero(u,u),R.T*J,zero(u,u)]]).as_explicit()
            assert sp.trace(K)==0
            assert sp.trace(K*(X(P)*Y+Y*X(P)))==2*sp.trace((A+B[0,0]*sp.eye(u))*P*R)
            C=sp.Matrix(u,u,lambda i,j:(i*7+j*13+t*i*j+t*t)%17-8)
            C=C+eps*C.T
            W=sp.BlockMatrix([[zero(u,u),zero(u,v),zero(u,u)],[zero(v,u),zero(v,v),zero(v,u)],[C,zero(u,v),zero(u,u)]]).as_explicit()
            assert sp.trace(W*(X(P)*X(D)+X(D)*X(P)))==2*sp.trace(C*P*J.inv()*D.T)
            samples+=2
print(f"{checked} exact thresholds, {support} supported weight and orbit checks, {samples} exact grade-block identities")

