#!/usr/bin/env python3
"""Exact integer regression, independent of the submitted draft's checker."""
from itertools import combinations
import random

rng=random.Random(202612260409)
counts=dict(types=0, families=0, flips=0, path_edges=0, parallel=0,tight=0,
            pairs=0, proper_shores=0, skipped=0)

def component_types(p,q):
    # Every degree <=2 bipartite graph is a union of paths and even cycles.
    out=[(1,0,()),(0,1,())]
    for a in range(1,p+1):
        for b in range(1,q+1):
            if abs(a-b)>1:continue
            seq=[(0 if a>=b else 1)^ (i%2) for i in range(a+b)]
            v=[0,0];nodes=[]
            for s in seq:
                nodes.append((s,v[s]));v[s]+=1
            assert v==[a,b]
            E=tuple((u[1],z[1]) if u[0]==0 else (z[1],u[1]) for u,z in zip(nodes,nodes[1:]))
            out.append((a,b,E))
            if a==b and a>=2:out.append((a,b,E+((nodes[0][1],nodes[-1][1]),)))
    return out

def graphs(p,q):
    C=component_types(p,q)
    def rec(a,b,k,E):
        if a==p and b==q:yield frozenset(E);return
        for i in range(k,len(C)):
            x,y,F=C[i]
            if a+x<=p and b+y<=q:
                yield from rec(a+x,b+y,i,E+tuple((u+a,v+b) for u,v in F))
    yield from rec(0,0,0,())

def maximal(p,q,H):
    # Determine by exhausting every nonempty size-1/2 subset on both sides.
    X=[]
    for i in range(p):
        for A in [(i,),*((i,k) for k in range(i+1,p))]:
            B=tuple(j for j in range(q) if all((u,j) in H for u in A))
            if B and tuple(u for u in range(p) if all((u,v) in H for v in B))==A:X.append((frozenset(A),frozenset(B)))
    assert len(X)==len(set(X))
    return X

def audit(p,q,H,M,C,trial):
    A0,B0=C
    S=[i for i in range(p) for _ in range(1+(rng.randrange(3) if trial else 0))]
    T=[j for j in range(q) for _ in range(1+(rng.randrange(3) if trial else 0))]
    allE=[(i,j) for i,a in enumerate(S) for j,b in enumerate(T) if (a,b) not in H]
    cross=[e for e in allE if (S[e[0]] in A0)!=(T[e[1]] in B0)]
    outside=[e for e in allE if S[e[0]] not in A0 and T[e[1]] not in B0]
    def inc(E,side,v):return [e for e in E if e[side]==v]
    if not outside or any(not inc(cross,side,v) for side,L in enumerate([S,T]) for v in range(len(L))):
        counts['skipped']+=1;return
    color=[];E=[]
    def add(e,c):
        E.append(e);color.append(c)
    # Choose red edges to meet every vertex, entirely outside the selected cut.
    for side,L in enumerate([S,T]):
        for v in range(len(L)):
            if not any(e[side]==v and c==0 for e,c in zip(E,color)):add(rng.choice(inc(cross,side,v)),0)
    for _ in range(2 if trial%2==0 else 2+rng.randrange(5)):add(rng.choice(outside),1)
    for side,L in enumerate([S,T]):
        for v in range(len(L)):
            if not any(e[side]==v and c==1 for e,c in zip(E,color)):add(rng.choice(inc(cross,side,v)),1)
    if trial%3:
        for _ in range(rng.randrange(5)):add(rng.choice(cross),rng.randrange(2))
    I=[[[] for v in L] for L in [S,T]]
    for k,e in enumerate(E):
        I[0][e[0]].append(k);I[1][e[1]].append(k)
    cut=lambda A,B:tuple(k for k,(u,v) in enumerate(E) if S[u] not in A and T[v] not in B)
    C0=cut(A0,B0);assert len(C0)>=2 and all(color[k]==1 for k in C0)
    Cset=[cut(A,B) for A,B in M]
    req=[K for K in Cset if len(K)>=2]
    def missing(c):return {(i,k) for i,K in enumerate(req) for k in [0,1] if not any(c[z]==k for z in K)}
    initial=missing(color)
    used=set();success=False
    def path(side,v):
        F=[];removed=1;seen=set()
        while True:
            available=I[side][v]
            n=sum(color[k]==removed for k in available)
            if n>=2:return F
            assert n==1 and (side,v) not in seen
            seen.add((side,v))
            # choose a fresh edge in a deterministic order, varied by seed
            k=rng.choice([j for j in available if color[j]!=removed]);F.append(k)
            v=E[k][1-side];side=1-side;removed=1-removed
    for k in C0:
        u,v=E[k];f=[k,*path(0,u),*path(1,v)]
        assert len(set(f))==len(f) and not set(f)&used
        used.update(f)
        col=color.copy()
        for z in f:col[z]^=1
        assert all({col[z] for z in ids}=={0,1} for side in I for ids in side)
        bad=missing(col)
        assert not any(g==0 for _,g in bad-initial)
        success|=len(bad)<len(initial)
        counts['flips']+=1;counts['path_edges']+=len(f)
    assert success
    counts['families']+=1;counts['pairs']+=len(C0)*(len(C0)-1)//2
    counts['tight']+=len(C0)==2;counts['parallel']+=len(E)!=len(set(E))
    # Independently verify cut characterization by checking every physical shore
    # in the unblown 5x5 instance. This is independent of the coloring paths.
    if trial==0 and p==q==5:
        edgeid={e:k for k,e in enumerate(allE)}
        mS=[set(edgeid[e] for e in allE if e[0]==v) for v in range(p)]
        mT=[set(edgeid[e] for e in allE if e[1]==v) for v in range(q)]
        lists=mS+mT+[set(edgeid[e] for e in allE if e[0] not in A and e[1] not in B) for A,B in M]
        for mask in range(1,(1<<(p+q))-1):
            inside=lambda s,i:bool(mask&(1<<(i+(p if s else 0))))
            if any(not inside(0,u) and inside(1,v) for u,v in allE):continue
            D={edgeid[u,v] for u,v in allE if inside(0,u) and not inside(1,v)}
            assert any(K<=D for K in lists)
            counts['proper_shores']+=1

def main():
    for p,q in [(5,5),(5,6),(6,5),(6,6),(5,7),(7,5)]:
        for H in graphs(p,q):
            counts['types']+=1
            M=maximal(p,q,H)
            for C in M:
                for trial in range(3):audit(p,q,H,M,C,trial)
        print(f'completed {(p,q)}',counts)
    print('ALL EXACT INTEGER CHECKS PASSED',counts)
if __name__=='__main__':main()
