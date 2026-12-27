#!/usr/bin/env python3
"""Independent exact minimax replay; finite controls, not the proof."""
from functools import lru_cache
from itertools import product, combinations
from random import Random

def symbolic(S,q,r):
    @lru_cache(None)
    def f(T,h,d):
        if not T: return -h,-d
        if h==1 and len(T)==1: return 0,T[0]-d
        values=[]
        for i,x in enumerate(T):
            U=T[:i]+T[i+1:]
            if h==0:
                g=f(U,1,x-d)
                values.append((-g[0],-g[1]))
            elif x>=d:
                g=f(U,0,x-d)
                values.append((-g[0],-g[1]))
            else:
                for j,y in enumerate(U):
                    g=f(U[:j]+U[j+1:],1,x+y-d)
                    values.append((-g[0],-g[1]))
        return max(values)
    return f(tuple(sorted(S)),q,r)

def physical(S,a,d):
    @lru_cache(None)
    def f(T,r):
        if not T: return -r
        return max((-f(T[:i]+T[i+1:],x-r) if x>=r else f(T[:i]+T[i+1:],r-x))
                   for i,x in enumerate(T))
    return f(tuple(a+x for x in S),d)

def unit(ds):
    c=0; S=[0,1]
    for d in ds:
        c+=d
        S.extend([c,c+1])
    return S

rng=Random(20261226)
# Exhaust every small 4-pair spacing; plus deterministic wide spacings.
count=0
for ds in list(product(range(2,6),repeat=3))+[tuple(rng.randint(2,100) for _ in range(3)) for _ in range(25)]:
    S=unit(ds); assert symbolic(S,0,0)<=(0,0),(S,symbolic(S,0,0))
    count+=1
print('P4,r=0 exhaustive small + wide spacing:',count,'PASS',flush=True)

# m=5 extension via one-step reduction; m=6 is new independent boundary.
count=0
for m,r,cap,reps in [(5,1,0,16),(6,1,-1,28),(6,2,0,8),(7,2,-1,3)]:
    cases=[tuple([2]*(m-1)),tuple([3]*(m-1))]+[tuple(rng.randint(2,12) for _ in range(m-1)) for _ in range(reps)]
    for ds in cases:
        S=unit(ds)
        assert symbolic(S,0,r)<=(0,cap),(m,S,r,symbolic(S,0,r))
        count+=1
print('Residual-four/five controls:',count,'PASS',flush=True)

# First pair unit, arbitrary gaps after it, at total gap minus 1.
count=0
for m in range(2,5):
    for gs in product(range(1,4),repeat=m-1):
        for h in [1,2,7]:
            S=[0,1]; end=1; G=1
            for g in gs:
                start=end+h; end=start+g; S.extend([start,end]);G+=g
            assert symbolic(S,0,G-1)<=(0,-1),(S,G,symbolic(S,0,G-1))
            count+=1
print('Mixed ordered-pair residual-one controls:',count,'PASS',flush=True)
# Exact top-singleton and two-singleton subgame controls.
count=0
for p,R,cap in [(2,0,0),(2,1,-1),(4,1,-1)]:
    for i in range(14):
        S=unit(tuple(rng.randint(2,8) for _ in range(p-1)))
        t=S[-1]+rng.randint(1,6)
        assert symbolic(S+[t],1,t+R)<=(0,cap)
        count+=1
for p,R,cap,gmin in [(1,0,-1,1),(2,0,0,1),(2,1,-1,1),(3,2,-1,2),(4,1,-1,2)]:
    for i in range(16):
        S=unit(tuple(rng.randint(2,8) for _ in range(p-1)))
        u=S[-1]+rng.randint(1,6);g=rng.randint(gmin,12)
        assert symbolic(S+[u,u+g],0,g+R)<=(0,cap),(S,u,g,R)
        count+=1
print('Auxiliary singleton controls:',count,'PASS',flush=True)

# Physical game tested independently of symbolic recurrence at strict threshold.
count=0
for m,r,cap in [(4,0,0),(5,1,0),(6,1,-1)]:
    for i in range(6):
        S=unit(tuple(rng.randint(2,5) for _ in range(m-1)))
        a=r+sum(S)+1; val=physical(S,a,r)
        assert (0,val)==symbolic(S,0,r),(S,a,r,val,symbolic(S,0,r))
        assert val<=cap
        count+=1
print('Independent physical threshold comparisons:',count,'PASS',flush=True)
print('Original finite-shift a=1 conjecture not asserted.')
