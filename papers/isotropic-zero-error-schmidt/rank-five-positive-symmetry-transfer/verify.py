#!/usr/bin/env python3
"""Exact rational positive Bell-weight certificates. No numerical optimizer."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
count=0
def ck(v):
    global count
    assert v
    count+=1
f_lo=F('0.7476743906'); f_hi=F('0.7476743907')
ck(16*f_lo**4<5<16*f_hi**4)
A=[0,1,0,-1,-10]
M=F(22,80); L=F(7,250); N=F(11,1000)
B=[0,1,0,-F(11,10),-4]
U=F(17197,610); J=F(53,100000); K=F(27,100000)
W=lambda a,m,l,n:[1+l*(x-m)+n*(int(k==0)-F(5,16)) for k,x in enumerate(a)]
w4=W(A,M,L,N); wa=W(B,U/80,J,K)
ck(w4==[F(i,80000) for i in [79989,81349,79109,76869,56709]])
ck(wa==[F(i,4880000000) for i in [4879994409,4881263209,4878676809,4875831769,4868331209]])
def H(x,w):
    return 16*x**4/5-sum(F(comb(4,k))*x**(4-k)*(1-x)**k/w[k] for k in range(5))
for w in [w4,wa]:
    ck(all(x>0 for x in w))
    d=[F(16,5)-1/w[0]]+[-1/x for x in w[1:]]
    for i in range(4):ck(d[i]>d[i+1])
for e,lower in [('0','0.02342'),('.00005','.01658'),('.0001','.00973'),('.00015','.00289'),('.00017','.000154')]:
    x=f_lo-F(e)
    ck(H(x,w4)>0); ck(min(w4)*H(x,w4)/L>F(lower))
for e,lower in [('0','.000194'),('.00000001','.0000938'),('.000000015','.0000435'),('.000000019','.00000323')]:
    x=f_lo-F(e)
    ck(H(x,wa)>0); ck(min(wa)*H(x,wa)/J>F(lower))
# DPP transition sector constraints and positive Bell witness for zero E1.
def diagonal_enumerator(I):
    return [sum(sum((-1)**((x&v).bit_count()) for x in I)**2 for v in range(16) if v.bit_count()==k) for k in range(5)]
for I in combinations(range(16),5):
    a=diagonal_enumerator(I)
    ck(sum(a)==80 and a[0]==25)
    ck(sum(x*y for x,y in zip(A,a))<=22)
    ck(sum(x*y for x,y in zip(w4,a))<=80)
for j in range(1,5):
    v=[4*sum(1 for mask in range(16) if mask.bit_count()==k and (mask&((1<<j)-1)).bit_count()%2) for k in range(5)]
    ck(sum(v)==32)
    for k in range(j,5):
        change=32*w4[k]-sum(w4[i]*v[i] for i in range(5))
        ck(change<=(80*L if j==1 else 0))
# Check pinching variance and block orthogonality for exact random Gaussian integer projectors.
# Real/imag pairs with integer arithmetic; H(v) scaled by |v|².
import random
def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
def ns(a):return a[0]*a[0]+a[1]*a[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def scale(a,k):return a[0]*k,a[1]*k
def inner(a,b):
    r=(0,0)
    for x,y in zip(a,b):r=add(r,mul(x,conj(y)))
    return r
def Pgen(rng,blocks=None):
    C=[[(int(i==j),0) for j in range(5)] for i in range(16)]
    den=1
    for it in range(3):
        group=rng.choice(sorted(set(blocks))) if blocks is not None else None
        v=[rng.choice([(0,0),(1,0),(-1,0),(0,1),(0,-1)]) if blocks is None or blocks[i]==group else (0,0) for i in range(16)]
        s=sum(map(ns,v))
        if not s:continue
        a=[inner([C[i][j] for i in range(16)],v) for j in range(5)]
        C=[[sub(scale(C[i][j],s),scale(mul(v[i],a[j]),2)) for j in range(5)] for i in range(16)]
        den*=s
    return [[inner(C[i],C[j]) for j in range(16)] for i in range(16)],den**2
def pauli(P):
    a=[0]*5
    for mask in range(16):
        for z in range(16):
            r=(0,0)
            for i in range(16):
                # X^mask Z^z, global phase irrelevant.
                r=add(r,scale(P[i,i^mask] if isinstance(P,dict) else P[i][i^mask],(-1)**((z&i).bit_count())))
            a[(mask|z).bit_count()]+=ns(r)
    return a
def sq(A):return sum(ns(x) for row in A for x in row)
rng=random.Random(20261231)
for _ in range(96):
    act=[rng.randrange(4) for _ in range(4)]
    if not any(act):act[0]=1
    blocks=[sum(act[i] for i in range(4) if (x>>i)&1)%4 for x in range(16)]
    P,d=Pgen(rng)
    R=[[P[i][j] if blocks[i]==blocks[j] else (0,0) for j in range(16)] for i in range(16)]
    E=[[sub(P[i][j],R[i][j]) for j in range(16)] for i in range(16)]
    ck(sq(P)==5*d*d);ck(sq(R)+sq(E)==5*d*d)
    p,r,e=map(pauli,[P,R,E])
    for i in range(5):ck(p[i]==r[i]+e[i])
    ck(sum(p)==80*d*d)
    Q,dq=Pgen(rng,blocks)
    ck(all(Q[i][j]==(0,0) for i in range(16) for j in range(16) if blocks[i]!=blocks[j]))
    q=pauli(Q)
    ck(sum(x*y for x,y in zip(B,q))<=U*dq*dq)
print('PASS:',count,'exact rational/integer assertions; analytic argument, samples are supporting checks only.')
