"""Exact independent replay of the spin-factor squared-Frobenius comparison."""
from fractions import Fraction as F
from itertools import product, permutations
from random import Random
from math import prod
import numpy as np

def same(a, b, g, w):
    """Sandwich recurrence with the Gram matrix, keeping coefficients per label."""
    s, weights = F(1), [F(0) for _ in g]
    for i in w:
        q = sum(x*y for x,y in zip(g[i],weights))
        c,d,e = a*a+b*b,2*a*b,a*a-b*b
        eta = d*s+2*b*b*q
        assert eta >= 0
        s = c*s+d*q
        weights = [e*x for x in weights]
        weights[i] += eta
    return s

def unforced(a,b,rho,m):
    s,T = F(1), F(0)
    c,d,e = a*a+b*b,2*a*b,a*a-b*b
    for _ in range(m):
        s,T=c*s+d*rho*T,d*s+(e+2*b*b*rho)*T
    return s

def clifford(k):
    z=np.diag([1,-1]); x=np.array([[0,1],[1,0]])
    mats=[]
    for i in range(k):
        mats=[np.kron(A,z) for A in mats]+[np.kron(np.eye(2**i,dtype='int64'),x)]
    ident=np.eye(2**k,dtype='int64')
    for i,A in enumerate(mats):
        assert np.array_equal(A@A,ident) and np.trace(A)==0
        for B in mats[:i]:
            assert np.array_equal(A@B+B@A,0*ident)
    return ident,mats

rng=Random(12)
nword=ndirect=nfull=0
for n in range(2,8):
    for rho in (F(-1,n-1),F(-1,2*(n-1)),F(0),F(1,4),F(1)):
        g=[[F(1) if i==j else rho for j in range(n)] for i in range(n)]
        for a,b in ((F(1),F(0)),(F(1),F(1)),(F(5,4),F(1)),(F(2),F(1,3))):
            for m in range(2,n+1):
                base=unforced(a,b,rho,m)
                assert same(a,b,g,list(range(m)))==base
                for _ in range(40):
                    w=[rng.randrange(n) for _ in range(m)]
                    assert same(a,b,g,w)>=base
                    nword+=1
                if n<=4:
                    weights=[F(i,2) for i in range(n)]
                    wrap=lambda w:same(a,b,g,w)*prod(weights[i]**2 for i in w)
                    wr=sum(map(wrap,product(range(n),repeat=m)))/n**m
                    wor=sum(map(wrap,permutations(range(n),m)))/prod(range(n-m+1,n+1))
                    assert wr>=wor
                    if rho<1 and b>0: assert wr>wor
                    nfull+=1
for n in range(2,5):
    for shift in (0,1,3):
        coords=[[n*(i==j)-1 for j in range(n)]+[shift] for i in range(n)]
        ident,gamma=clifford(n+1)
        G=[[sum(a*b for a,b in zip(u,v)) for v in coords] for u in coords]
        B=G[0][0]
        a=next(t for t in range(1,10) if t*t>=B)
        mats=[a*ident+sum((x*M for x,M in zip(u,gamma)),0*ident) for u in coords]
        for m in range(2,n+1):
            for w in product(range(n),repeat=m):
                s, q=1,[0]*n
                P=ident.copy()
                for i in w:
                    P=mats[i]@P
                    dot=sum(G[i][j]*q[j] for j in range(n))
                    old=s
                    s=(a*a+B)*s+2*a*dot
                    q=[(a*a-B)*x for x in q]
                    q[i]+=2*a*old+2*dot
                assert int(np.sum(P*P))==s*len(ident)
                ndirect+=1
# Direct matrix check for arbitrary scales/boosts of anticommuting Clifford generators.
ident,gamma=clifford(4)
for _ in range(30):
    pairs=[(a,rng.randrange(a+1)) for a in [1,2,3,4]]
    mats=[a*ident+b*gamma[i] for i,(a,b) in enumerate(pairs)]
    for m in range(2,5):
        for w in product(range(4),repeat=m):
            P=ident.copy()
            for i in w:P=mats[i]@P
            val=int(np.sum(P*P))
            base=len(ident)*prod(pairs[i][0]**2+pairs[i][1]**2 for i in w)
            assert val>=base
            if len(set(w))==m: assert val==base
            ndirect+=1
print(f'{nword} exact equicorrelated words; {nfull} weighted full sampling means; {ndirect} direct integer Clifford matrix products.')
