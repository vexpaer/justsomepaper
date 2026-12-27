from random import Random
from itertools import product
from math import prod
from functools import lru_cache
from fractions import Fraction
from bisect import bisect_left

def w(m,a,b):
    return prod(bi if m>>i&1 else ai for i,(ai,bi) in enumerate(zip(a,b)))

def model(a,b):
    d=len(a); N=prod(x+y for x,y in zip(a,b)); H=[i for i in range(d) if a[i]>=b[i]]
    L=sorted((i for i in range(d) if a[i]<b[i]),key=lambda i:-Fraction(a[i],a[i]+b[i]))
    ha,hb=map(tuple,zip(*[(a[i],b[i]) for i in H])) if H else ((),())
    la,lb=map(tuple,zip(*[(a[i],b[i]) for i in L])) if L else ((),())
    R,C=1<<len(H),1<<len(L)
    heavy=[w(j,ha,hb) for j in range(R)]; light=[w(j,la,lb) for j in range(C)]
    hh=sorted(range(R),key=lambda j:(-heavy[j],j.bit_count()))
    ll=[sum(t<<i for i,t in enumerate(bits)) for bits in product((0,1),repeat=len(L))]
    P,Q=[0],[0]
    for j in ll:
        P.append(P[-1]+light[j]);Q.append(Q[-1]+light[j^(C-1)])
    return N, [(heavy[i],heavy[i^(R-1)]) for i in hh], P, Q

def profile(a,b):
    N, rows, P, Q = model(a,b)
    C=len(P)-1
    prev={C:{0:0}}
    for h,cost in rows:
        suff={}
        curr={}
        for r in range(C,-1,-1):
            for v,c in prev.get(r,{}).items(): suff[v]=min(c,suff.get(v,N+1))
            u=h*P[r]; c=cost*Q[r]
            curr[r]={v+u:k+c for v,k in suff.items()}
        prev=curr
    out=[N+1]*(N+1)
    for state in prev.values():
        for v,c in state.items():out[v]=min(out[v],c)
    for i in range(N-1,-1,-1):out[i]=min(out[i],out[i+1])
    return out
def rounded(a,b,t):
    """Return exact feasible costs, each within N/t of the optimum."""
    N,rows,P,Q=model(a,b)
    C=len(P)-1
    scale=len(rows)*t
    # (rounded cost -> (maximum exact mass, exact cost)).
    prev={C:{0:(0,0)}}
    for h,cost in rows:
        suff={}
        curr={}
        for r in range(C,-1,-1):
            for z,pair in prev.get(r,{}).items():
                suff[z]=max(pair,suff.get(z,(-1,0)))
            u=h*P[r]
            v=cost*Q[r]
            shift=scale*v//N
            curr[r]={z+shift:(m+u,c+v) for z,(m,c) in suff.items()}
        prev=curr
    frontier={}
    for state in prev.values():
        for z,pair in state.items():
            frontier[z]=max(pair,frontier.get(z,(-1,0)))
    masses=[]; costs=[]
    for z,(m,c) in sorted(frontier.items()):
        if not masses or m>masses[-1]:
            masses.append(m); costs.append(c)
    return masses,costs

def actual_profile(parts):
    """Exhaustive vertex-subset check; no part or Boolean compression."""
    words=list(product(*(tuple(i for i,n in enumerate(p) for _ in range(n)) for p in parts)))
    N=len(words)
    nb=[sum(1<<j for j,y in enumerate(words) if all(u!=v for u,v in zip(x,y))) for x in words]
    union=[0]*(1<<N)
    out=[N+1]*(N+1)
    out[0]=0
    for S in range(1,1<<N):
        bit=S&-S
        union[S]=union[S^bit]|nb[bit.bit_length()-1]
        k=S.bit_count()
        out[k]=min(out[k],union[S].bit_count())
    for k in range(N-1,-1,-1):
        out[k]=min(out[k],out[k+1])
    return out

@lru_cache(None)
def ds(d):
    if not d: return (frozenset(),frozenset({0}))
    D=ds(d-1)
    return tuple(a|frozenset(x+(1<<(d-1)) for x in b) for a in D for b in D if b<=a)
rng=Random(544)
cases=0;mix=0;thresholds=0;approx=0
for d in range(1,6):
    for k in range(25):
        a=[rng.randint(1,4) for i in range(d)]; b=[rng.randint(1,4) for i in range(d)]
        N=prod(x+y for x,y in zip(a,b)); F=(1<<d)-1; z=[w(j,a,b) for j in range(F+1)]
        exact={}
        for D in ds(d):
            v=sum(z[j] for j in D); c=sum(z[j^F] for j in D)
            exact[v]=min(exact.get(v,N+1),c)
        masses=sorted(exact)
        costs=[exact[v] for v in masses]
        for i in range(len(costs)-2,-1,-1):costs[i]=min(costs[i],costs[i+1])
        got=profile(a,b)
        qs={0,1,N//2,N-1,N}|set(masses)
        for k1 in qs: assert got[k1]==costs[bisect_left(masses,k1)],(d,a,b,k1,got[k1],costs[bisect_left(masses,k1)])
        for t in (3, 10, 37):
            mx, cx = rounded(a,b,t)
            for k1 in qs:
                c = cx[bisect_left(mx,k1)]
                assert 0 <= t*(c-got[k1]) < N
                approx+=1
        cases+=1;mix+=bool(any(x>=y for x,y in zip(a,b)) and any(x<y for x,y in zip(a,b)));thresholds+=len(qs)
print(cases,"profiles;",mix,"mixed;",thresholds,"thresholds match exhaustive downsets")
print(approx,"rounded-profile bounds against the exact optimum")
count=0
for f in ([(2,1),(1,1,1)],[(3,1),(1,1,1)],[(2,2),(2,1,1,1)],
          [(2,1),(2,1),(1,1)],[(3,1,1),(2,1)],[(1,1),(1,1),(1,1,1)]):
    a=[max(x) for x in f]
    b=[sum(x)-max(x) for x in f]
    u=actual_profile(f)
    assert u==profile(a,b),f
    count+=len(u)
print(count,"thresholds match direct exhaustive vertex-subset neighborhoods")
assert profile([2,2,2,1],[1,1,1,2])[49]==19
a,b=[2,2,2,1],[1,1,1,2]
mass=cost=0
for bits in product((0,1),repeat=4):
    j=sum(t<<i for i,t in enumerate(bits))
    mass+=w(j,a,b); cost+=w(j^15,a,b)
    if mass>=49: break
assert cost==23
print("mixed folding counterexample: at threshold 49 of 81, optimum 19 versus naive lex 23")
