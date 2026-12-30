"""Deterministic integer verification of condensation/anchor construction."""
from itertools import permutations
from random import Random
from collections import deque, Counter

RNG = Random(202612301618)
COUNT = Counter()

def comp(f,g): return tuple(f[x] for x in g)
def inv(f): return tuple(f.index(x) for x in range(len(f)))
def shift(k,j): return tuple((x+j)%k for x in range(k))

def reach(G,s):
    seen={s}; q=[s]
    for i in q:
        for j in G[i]:
            if j not in seen: seen.add(j); q.append(j)
    return seen

def graph(n,edges):
    G=[set() for _ in range(n)]
    for u,v in edges: G[u].add(v)
    return G

def scc(n,edges):
    G=graph(n,edges); H=graph(n,[(v,u) for u,v in edges])
    C=[]; unassigned=set(range(n))
    while unassigned:
        v=min(unassigned); b=reach(G,v)&reach(H,v)
        C.append(b);unassigned-=b
    ix={v:i for i,b in enumerate(C) for v in b}
    return C,ix

def strong(n,edges):
    return len(reach(graph(n,edges),0))==n and len(reach(graph(n,[(v,u) for u,v in edges]),0))==n

def latin(k):
    if k%2: return [[(2*t-c)%k for c in range(k)] for t in range(k)]
    n=k-1
    H=[[(2*t-c)%n for c in range(n)]+[(t-1)%n] for t in range(n)]
    H.append([(c-2)%n for c in range(n)]+[n])
    for t in range(n):H[t][(t+1)%n]=n
    return H

def constraints(k,n,edges,pi,ell):
    C,ix=scc(n,edges)
    I=[[] for _ in range(n)];O=[[] for _ in range(n)]
    cross=[]
    for e,(u,v) in enumerate(edges):
        if ix[u]!=ix[v]:cross.append(e); I[v].append(e); O[u].append(e)
    links=[]; role={}
    for B in C:
        if len(B)>1: continue
        u=next(iter(B)); a,b=I[u],O[u];l=ell[u]
        if not a:
            h=max(0,k-l)
            if h>len(b):return None
            if h:
                for j in range(1,h):links.append((b[0],b[j],shift(k,j)))
            role[u]=('root',b[:h])
        elif l:
            role[u]=('internal',a[0])
        elif b:
            links.append((a[0],b[0],pi[a[0]]))
            role[u]=('through',None)
        else:
            if len(a)<2:return None
            links.append((a[0],a[1],comp(inv(pi[a[1]]),comp(shift(k,1),pi[a[0]]))))
            role[u]=('terminal',None)
    return C,ix,cross,links,role

def solve(k,cross,links):
    G={e:[] for e in cross}
    for a,b,f in links:G[a].append((b,f));G[b].append((a,inv(f)))
    sigma={}
    for a in cross:
        if a in sigma:continue
        sigma[a]=tuple(range(k)); q=[a]
        for e in q:
            for f,p in G[e]:
                v=comp(p,sigma[e])
                if f not in sigma:sigma[f]=v;q.append(f)
                elif sigma[f]!=v:return None
    for a,b,f in links:assert sigma[b]==comp(f,sigma[a])
    return sigma

def construct(k,n,edges,pi,ell):
    C,ix,cross,links,role=constraints(k,n,edges,pi,ell)
    sigma=solve(k,cross,links)
    if sigma is None:return False
    S=set(cross); H=latin(k); K=set(range(k))
    assert all(set(row)==K for row in H) and all({H[t][c] for t in range(k)}==K for c in range(k))
    assert all(H[t][t]==t for t in range(k))
    dirs=[[] for _ in range(k)]
    def sink(N,F):
        assert len(N)==len(F)==k and set(N)==set(F)
        COUNT['sinks']+=1
        for c,t in enumerate(F):
            dirs[c].extend((t,u) for u in N if u!=t)
            COUNT['arc_checks']+=k-1
    for e,(u,v) in enumerate(edges):
        for t in range(k):
            N=[u*k+t]+[v*k+x for x in range(k) if x!=pi[e][t]]
            if e not in S:F=[u*k+t]+[v*k+pi[e][(t+c)%k] for c in range(1,k)]
            else:F=[u*k+t if t==sigma[e][c] else v*k+pi[e][H[t][sigma[e][c]]] for c in range(k)]
            sink(N,F)
    for u in range(n):
        tailmaps=[]
        if u in role:
            kind,v=role[u]
            if kind=='root':
                h=len(v);a=sigma[v[0]] if h else tuple(range(k))
                tailmaps=[comp(shift(k,j),a) for j in range(h,k)]
            elif kind=='internal':tailmaps=[comp(pi[v],sigma[v])]
        tailmaps += [tuple(range(k)) for _ in range(ell[u]-len(tailmaps))]
        assert len(tailmaps)==ell[u]
        for f in tailmaps:sink([u*k+x for x in range(k)],[u*k+x for x in f])
    for c in range(k):
        assert strong(n*k,dirs[c]), (k,n,edges,pi,ell,c)
        COUNT['strong_colors']+=1
    COUNT['cases']+=1
    return True

def randpi(k,edges):
    out=[]
    for e in edges:
        a=list(range(k));RNG.shuffle(a);out.append(tuple(a))
    return out

def minima(k,n,edges,mode):
    C,ix=scc(n,edges); ell=[]
    for u in range(n):
        a=sum(v==u for x,v in edges);b=sum(x==u for x,v in edges)
        l=max(0,k-(k-1)*a-b) if mode=='tree' else (max(0,k-b) if a==0 else (1 if b==0 else 0))
        ell.append(l)
    return ell

def weak(n,E):return len(reach(graph(n,E+[(v,u) for u,v in E]),0))==n

def run():
    # All labeled directed simple macrographs on 2, 3, 4 nodes.
    for n in (2,3,4):
        A=[(i,j) for i in range(n) for j in range(n) if i!=j]
        for mask in range(1,1<<len(A)):
            E=[e for i,e in enumerate(A) if mask>>i&1]
            if not weak(n,E):continue
            for k in (3,4,5):
                ell=minima(k,n,E,'general')
                p=randpi(k,E)
                assert construct(k,n,E,p,ell)
                COUNT['all_digraphs']+=1
    # All directed trees on n≤5 generated by all rooted-parent constructions,
    # plus SCC inflation and random additional internal sinks.
    import itertools
    for n in (2,3,4,5):
        for parents in itertools.product(*(range(i) for i in range(1,n))):
            U=[(p,i) for i,p in enumerate(parents,1)]
            for bits in range(1<<len(U)):
                E=[(v,u) if bits>>i&1 else (u,v) for i,(u,v) in enumerate(U)]
                for k in (3,4,6):
                    ell=minima(k,n,E,'tree')
                    assert construct(k,n,E,randpi(k,E),ell)
                    COUNT['oriented_tree']+=1
    for _ in range(300):
        k=RNG.randrange(3,11);ncomp=RNG.randrange(2,9)
        sizes=[RNG.choice((1,1,1,2,3)) for _ in range(ncomp)]
        off=[0]
        for x in sizes:off.append(off[-1]+x)
        E=[]
        for i,x in enumerate(sizes):
            if x>1:E.extend((off[i]+j,off[i]+(j+1)%x) for j in range(x))
        for i in range(1,ncomp):
            j=RNG.randrange(i)
            a=RNG.randrange(off[i],off[i+1]);b=RNG.randrange(off[j],off[j+1])
            E.append((a,b) if RNG.randrange(2) else (b,a))
        n=off[-1]
        ell=minima(k,n,E,'tree')
        ell=[a+RNG.randrange(2) for a in ell]
        assert construct(k,n,E,randpi(k,E),ell)
        COUNT['SCC_tree']+=1
    # Cyclic consistent and inconsistent link systems (root-sink square).
    E=[(0,2),(0,3),(1,2),(1,3)]
    for k in (3,4,5,6):
        pi=[tuple(range(k)) for _ in E];ell=[k-2,k-2,0,0]
        assert construct(k,4,E,pi,ell)
        COUNT['holonomy_consistent']+=1
        pi[3]=shift(k,1)
        C,ix,cr,li,ro=constraints(k,4,E,pi,ell)
        assert solve(k,cr,li) is None
        COUNT['holonomy_inconsistent']+=1
    print('PASS',dict(sorted(COUNT.items())))

if __name__=='__main__':run()
