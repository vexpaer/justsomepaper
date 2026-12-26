#!/usr/bin/env python3
"""Independent exact whole-position minimax and algebraic controls.
Finite replay supplements the proof, not a claim of exhaustive spacings."""
from functools import lru_cache
from itertools import product
from random import Random
rng=Random(20261226)

def symbolic_solver(S):
    S=tuple(sorted(S)); full=(1<<len(S))-1
    def picks(mask):
        while mask:
            b=mask&-mask; mask^=b; yield b,S[b.bit_length()-1]
    @lru_cache(None)
    def f(mask,q,r):
        if not mask: return -q,-r
        if q==1 and mask&(mask-1)==0:
            return 0,S[mask.bit_length()-1]-r
        out=[]
        for b,x in picks(mask):
            rem=mask^b
            if q==0 or x>=r:
                g=f(rem,1-q,x-r);out.append((-g[0],-g[1]))
            else:
                for c,y in picks(rem):
                    g=f(rem^c,1,x+y-r);out.append((-g[0],-g[1]))
        return max(out)
    return lambda q,r:f(full,q,r)

def physical(S,a,r):
    X=tuple(a+x for x in S)
    @lru_cache(None)
    def f(T,d):
        if not T:return -d
        return max(-f(T[:i]+T[i+1:],x-d) if x>=d else f(T[:i]+T[i+1:],d-x)
                   for i,x in enumerate(T))
    return f(X,r)

def units(ds):
    b=0;S=[0,1]
    for d in ds:b+=d;S.extend([b,b+1])
    return S

def mixed(gs,hs):
    x=0;S=[]
    for j,g in enumerate(gs):
        S.extend([x,x+g])
        if j<len(hs):x+=g+hs[j]
    return S

def cap(m,r):
    if r>=m:return m-r
    if (m-r)%2==0:return 0
    return 1 if r==0 else -1

count=0; strict=0
for m in range(1,8):
    ds=[tuple([2]*(m-1)),tuple([3]*(m-1))]
    if m<=4:ds+=list(product(range(2,5),repeat=m-1))
    elif m<=6:ds += [tuple(rng.randrange(2,20) for _ in range(m-1)) for _ in range(12)]
    else:ds += [tuple(rng.randrange(2,7) for _ in range(m-1))]
    for gaps in ds:
        S=units(gaps);f=symbolic_solver(S)
        for r in range(m+3):
            val=f(0,r)
            assert val<=(0,cap(m,r)),(m,S,r,val)
            if r in (0,1): assert val==(0,(m%2 if r==0 else -((m-1)%2)))
            strict += val<(0,cap(m,r));count+=1
print('All residual/parity bounds, exact r=0,1:',count,'PASS; strict upper bounds',strict,flush=True)

count=0
for p in range(0,7):
    for j in range(8 if p<5 else 3):
        S=units(tuple(rng.randint(2,8) for _ in range(p-1))) if p else []
        t=(S[-1] if S else 0)+rng.randrange(1,7)
        f=symbolic_solver(S+[t])
        for R in (0,1):
            assert f(1,t+R)<=(0,p%2-R)
            count+=1
print('Top-singleton general bounds:',count,'PASS',flush=True)

count=0
for p in range(2,7):
    for j in range(16):
        k=rng.randrange(1,p+1)
        gs=[1]*k+[rng.randrange(1,8) for _ in range(p-k)]
        S=mixed(gs,[rng.randrange(1,5) for _ in range(p-1)])
        f=symbolic_solver(S);G=sum(gs)
        for s in range(1,k+1):
            b=0 if s%2==0 else (1 if k==s else -1)
            assert f(0,G-s)<=(0,b),(S,s,k,b)
            count+=1
print('Mixed ordered-gap prefix controls:',count,'PASS',flush=True)

count=0
for m in range(1,6):
    for j in range(10):
        gs=[rng.randrange(1,7) for _ in range(m)]
        S=mixed(gs,[rng.randrange(1,8) for _ in range(m-1)])
        D=sum(S[m:])-sum(S[:m])
        f=symbolic_solver(S)
        for r in (0,1,3):
            a=r+D+1
            assert f(0,r)==(0,physical(S,a,r)),(S,r,a,f(0,r),physical(S,a,r))
            count+=1
print('Independent finite physical threshold comparisons:',count,'PASS',flush=True)

# Check quantitative cross-gap identities on random ordered pairs
count=0
for p in range(2,40):
    for j in range(20):
        Gs=[rng.randrange(1,20) for _ in range(p)]
        S=mixed(Gs,[rng.randrange(1,20) for _ in range(p-1)])
        G=sum(Gs)
        i=rng.randrange(p-1);z=S[2*i+1];t=S[-1]
        U=[u for u in S if u not in (z,t)]
        GU=sum(U[l+1]-U[l] for l in range(0,len(U),2))
        s=rng.randrange(1,G+1);r=G-s
        assert GU-(r+t-z)==s-2*(Gs[-1]+sum(Gs[i+1:-1]))
        count+=1
print('Mixed cross-gap algebra controls:',count,'PASS',flush=True)

# Strict inequality counterexample for equality at r>1; retained boundary.
S=units((50,50,50,50,50))
assert symbolic_solver(S)(0,2)==(0,-2)
print('Non-equality at r>1 witness: six unit pairs, consecutive bases 50 apart, r=2, value -2.')
print('No original a=1 conjecture or Lean claim.')
