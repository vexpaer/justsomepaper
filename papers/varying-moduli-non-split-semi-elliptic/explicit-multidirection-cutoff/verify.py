from random import Random
from itertools import product
from collections import defaultdict
from math import comb
rng=Random(1418)
def calc(n,P,ell):
    J=0;D=[]
    for p in P:
        d=1+(J+2)*p; D.append(d);J+=d
    I=n**3
    for p in range(2,n+1):
        if n%p==0 and all(p%i for i in range(2,int(p**.5)+1)):
            I=I//(p*p)*(p*p-1)
    K=2*(I*max(30,J+1)//12)
    T=max([K]+[a+b for a,b in zip(D,ell)])+2
    W=[2*n*T**(len(P)-i) for i in range(len(P))]
    V=[0]*len(P)
    for i in reversed(range(len(P))):
        rhs=K+sum((D[j]+ell[j])*V[j] for j in range(i+1,len(P)))
        V[i]=2*n*(1+rhs//(2*n))
    return D,K,T,W,V
checks=0
for _ in range(10000):
    n=rng.randrange(3,30);d=rng.randrange(1,6)
    P=[rng.randrange(100) for _ in range(d)];ell=[rng.randrange(20) for _ in range(d)]
    D,K,T,W,V=calc(n,P,ell)
    for U in (W,V):
        for i in range(d):
            assert U[i]>K+sum((D[j]+ell[j])*U[j] for j in range(i+1,d))
            checks+=1
        e=[rng.randrange(m+l+1) for m,l in zip(D,ell)]+[rng.randrange(K+1)]
        if all(x==0 for x in e): continue
        i=rng.randrange(d)
        f=e[:i]+[e[i]+1]+[0]*(d-i)
        assert sum(a*b for a,b in zip(f,U+[1]))>sum(a*b for a,b in zip(e,U+[1]))
        checks+=1
# Exact rational cusp degeneration of theta logarithmic derivative, in variables X=1+Y.
# Nonvertical torsion at 0 or a half-period gives ratios (M+N)/(M-N) or (M-N)/(M+N).
def add(a,b,s=1):
    z=defaultdict(int,a)
    for k,v in b.items():z[k]+=s*v
    return {k:v for k,v in z.items() if v}
def mul(a,b):
    z=defaultdict(int)
    for u,x in a.items():
        for v,y in b.items():z[tuple(i+j for i,j in zip(u,v))]+=x*y
    return {k:v for k,v in z.items() if v}
def mon(ex):
    return {j:prod_int(comb(e,i) for e,i in zip(ex,j)) for j in product(*[range(e+1) for e in ex])}
def prod_int(xs):
    z=1
    for x in xs:z*=x
    return z
cases=0
for _ in range(200):
    d=rng.choice((2,3));n=4
    slopes=[]
    for j in range(5):
        m=tuple(rng.randrange(-2,3) for _ in range(d))
        if any(m):slopes.append((m,rng.choice((1,-1)),rng.choice((-2,-1,1,2))))
    if not slopes:continue
    Num={};Den={(0,)*d:1};P=[0]*d;ell=[0]*d
    for m,sgn,c in slopes:
        M=mon(tuple(max(i,0) for i in m));N=mon(tuple(max(-i,0) for i in m))
        num=add(M,N,sgn);den=add(M,N,-sgn)
        Num=add(mul(Num,den),mul(Den,num),c);Den=mul(Den,den)
        for i,k in enumerate(m):P[i]+=k*k
        if sgn==1:ell[max(i for i,k in enumerate(m) if k)]+=1
    if not Num:continue
    x,y=min(Num),min(Den);j=[a-b for a,b in zip(x,y)]
    D,K,T,W,V=calc(n,P,ell)
    assert all(0<=j[i]+ell[i]<=D[i]+ell[i] for i in range(d))
    for U in (W,V):
        score=lambda e:sum(a*b for a,b in zip(e,U))
        # numerator and denominator independently under exact monomial specialization
        assert min(score(e) for e in Num)-min(score(e) for e in Den)==sum(a*b for a,b in zip(j,U))
        checks+=1
    cases+=1
D,K,T,W,V=calc(3,[8,8],[0,0])
print("PASS",checks,"exact hierarchical valuation inequalities;",cases,"exact rational cusp tests")
print("level-three six slopes: increments",D,"w-cutoff",K,"T",T,"adaptive heights",[w//6 for w in V],"paired-character cutoff",K+sum(a*b for a,b in zip(D,V)))
