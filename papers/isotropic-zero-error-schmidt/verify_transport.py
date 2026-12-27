"""Independent exact finite checks for the size-tilted transport."""
from fractions import Fraction as Q
from itertools import product,combinations
from collections import defaultdict
from math import prod,ceil

def test(d,r,K,divisible=True):
    mu,flux={},defaultdict(dict)
    for u in product(range(2),repeat=len(d)):
        mu[u]=prod(r[i] if x else 1-r[i] for i,x in enumerate(u))
    m={u:prod(x for x,b in zip(d,u) if b) for u in mu}
    assert sum(mu[u]*m[u] for u in mu)==K
    b=[Q(di)*ri/(1+(di-1)*ri) for di,ri in zip(d,r)]
    for u,v in product(mu,repeat=2):
        if u==v or any(i>j for i,j in zip(u,v)):continue
        f=prod((r[i] if x else b[i]-r[i] if y else 1-b[i])
               for i,(x,y) in enumerate(zip(u,v)))
        if f:flux[u][v]=f
    imbalance={u:mu[u]*(1-Q(m[u],K)) for u in mu}
    pieces=[]
    for u in sorted(mu,key=sum):
        while imbalance[u]>0:
            p=[u]
            while imbalance[p[-1]]>=0 or len(p)==1:
                p.append(next(v for v,t in flux[p[-1]].items() if t))
            v=p[-1]
            z=min([imbalance[u],-imbalance[v]]+[flux[x][y] for x,y in zip(p,p[1:])])
            imbalance[u]-=z;imbalance[v]+=z
            for x,y in zip(p,p[1:]):flux[x][y]-=z
            aa=z*K/(K-m[u]);bb=z*K/(m[v]-K)
            if divisible:assert K%m[u]==0
            mean=Q(K,m[u])
            lo=mean.__floor__();hi=mean.__ceil__()
            eta=mean-lo
            assert 1<=lo<=hi<=m[v]//m[u]
            assert m[u]*hi < 2*K
            pieces.extend((u,v,aa+bb,card,prob) for card,prob in ((lo,1-eta),(hi,eta)) if prob)
    assert not any(imbalance.values())
    for x in product(range(2),repeat=len(d)):
        contains=lambda u:all(a<=b for a,b in zip(x,u))
        baseline=prod(ri for a,ri in zip(x,r) if a)
        got=sum(mu[u] for u in mu if m[u]==K and contains(u))
        for u,v,weight,card,prob in pieces:
            if contains(v):
                ratio=Q(card-1,m[v]//m[u]-1)
                got+=weight*prob*(1 if contains(u) else ratio)
        assert baseline==got
    return len(pieces)

count=sum(test(d,r,k) for d,r,k in [
 ((6,6,6),(Q(1,5),Q(1,5),Q(2,5)),12),
 ((2,4,8),(Q(1,3),Q(1,6),Q(3,7)),8),
 ((3,3,3),(Q(1,4),Q(1,2),Q(1,2)),6),
 ((2,4,8),(Q(1),Q(0),Q(1,7)),4),
 ((2,2,2),(Q(1,2),Q(2,3),Q(3,5)),4),
 ((2,2),(Q(1),Q(1)),4),
 ((4,4),(Q(0),Q(0)),1),
])
fractional=sum(test(d,r,q,False) for d,r,q in [
 ((2,3,5),(Q(1,2),Q(1,3),Q(1,10)),Q(7,2)),
 ((6,4),(Q(1,2),Q(1,12)),Q(35,8)),
 ((2,3,6),(Q(1,2),Q(1,4),Q(1,5)),Q(9,2)),
])
# Direct counting in a composite quotient, including translations of
# different cycle lengths.  No linear-space assumption is used here.
QG=tuple(product(range(2),range(3)))
for t in range(1,len(QG)+1):
    A=list(map(set,combinations(QG,t)))
    for a,b in QG:
        expected=1 if (a,b)==(0,0) else Q(t-1,len(QG)-1)
        got=Q(sum(len(S & {((x+a)%2,(y+b)%3) for x,y in S}) for S in A),t*len(A))
        assert got==expected
print(f"Exact size-tilted transport: {count} path components across 7 products, {fractional} fractional-cardinality components and composite quotient counts passed")
