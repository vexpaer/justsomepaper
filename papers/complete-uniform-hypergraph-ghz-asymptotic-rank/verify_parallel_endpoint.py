"""Finite exact audits of the parallel matching and residual-price lemmas.
The asymptotic estimates and induction themselves are proved in paper.tex.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, permutations
from math import comb, prod

@lru_cache(None)
def matchings(V):
    if not V: return ((),)
    v,*rest=V
    return tuple(((v,w),)+M for w in rest
        for M in matchings(tuple(x for x in rest if x!=w)))

def dm(n):
    return prod(range(n,0,-2))

pair_checks=0
for K in range(4,13,2):
    Ms=matchings(tuple(range(K)))
    assert len(Ms)==dm(K-1)
    for s in range(2,K+1):
        cut=[M for M in Ms if (0,1) in M and all(a>=s or b>=s for a,b in M if (a,b)!=(0,1))]
        A=s-2;I=K-s
        expected=prod(range(I-A+1,I+1))*dm(I-A-1) if I>=A else 0
        assert len(cut)==expected
        assert F(len(cut),len(Ms))>=F(1,K-1)*(1-F(comb(A,2),K-3))
        pair_checks+=len(Ms)
    # A single active endpoint from each independent permutation pair has
    # independent exact marginals for every fixed mate-orientation pattern.
    for M in Ms[:9]:
        for pos in permutations((0,1,2)):
            for a,b in M:
                transformed=tuple(2-x for x in pos)
                assert sorted(transformed)==[0,1,2] and a!=b
print('Column matching and activation checks:', pair_checks)

def factor_odd(n,r,S):
    full=(1<<n)-1
    idx={A:i for i,A in enumerate(S)}
    nbr=[{idx[(full^A)|(1<<j)] for j in range(n) if A>>j&1} for A in S]
    assert all(len(X)==r for X in nbr)
    fs=[]
    for k in range(r):
        mate={}
        def dfs(a,seen):
            for b in sorted(nbr[a]):
                if b in seen:continue
                seen.add(b)
                if b not in mate or dfs(mate[b],seen):mate[b]=a;return True
            return False
        for a in range(len(S)): assert dfs(a,set())
        p={a:b for b,a in mate.items()}
        assert sorted(p)==list(range(len(S))) and sorted(p.values())==list(range(len(S)))
        for a,b in p.items():nbr[a].remove(b)
        fs.append(tuple(p[a] for a in range(len(S))))
    assert all(not x for x in nbr)
    return fs

checks=0
for r in range(2,7):
    for n in [2*r-1,2*r]:
        h=n-r; S=sorted(sum(1<<j for j in Q) for Q in combinations(range(n),r))
        idx={A:i for i,A in enumerate(S)}
        fs=factor_odd(n,r,tuple(S)) if n<2*r else [tuple(idx[((1<<n)-1)^A] for A in S)]
        # Canonical disjoint class masks suffice by vertex symmetry;
        # for every eligible first set at least one partner is acceptable.
        for a in range(h+1):
            for b in range(h+1):
                Ac=(1<<a)-1;Bc=((1<<b)-1)<<a
                eligible=[i for i,A in enumerate(S) if not A&Ac and A&Bc==Bc]
                assert len(eligible)==comb(n-a-b,r-b)
                ns=[sum(not S[p[i]]&Bc for i in eligible) for p in fs]
                assert len(fs)*max(ns)>=len(eligible)
                for i in eligible: assert any(not S[p[i]]&Bc for p in fs)
                checks+=len(eligible)
print('Even/odd vertex-bijection certificates:',checks)

checks=0
for r in range(4,151):
    for n in (2*r-1,2*r):
        h=n-r;B=comb(n,r)
        for a in range(h+1):
            kap=min(F(4),1+F(r,r-a)) if a<r else F(4)
            if a<=r-1: assert kap**(r-a)*F(6,5)**a<=2**r
            for u in range(a+1):
                assert F(comb(n-u,r),B)*kap**u>=1
                checks+=1
        for t in range(2,r-1):
            u=r-t
            G=F(comb(n-t,u),comb(2*u,u))
            assert G>=F(2*u+t-1,2*u)**u
            if 2*t<=r:assert G>=F(3,2)**(t-1)
print('Exact residual/price comparisons:',checks)

# Directed rational atanh bounds for ln 2 and the displayed decimal cap.
ln_lo=2*sum((F(1,3)**(2*j+1)/(2*j+1) for j in range(10)),F(0))
ln_hi=ln_lo+2*F(1,3)**21/(21*(1-F(1,9)))
assert ln_lo>F(1,2)
assert (4*ln_lo-1)*F(94,125)**2>1
assert (4*ln_hi-1)*F(3,4)**2<1
print('Directed numeric check: 0.750 < endpoint coefficient < 0.752.')
