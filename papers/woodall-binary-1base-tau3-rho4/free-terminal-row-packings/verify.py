"""Exact independent replay of the all-k>=3 free-terminal construction.
No optimization, floating arithmetic, or unproved graph-recognition assumption.
"""
from collections import Counter
from itertools import permutations,product
from random import Random
RNG=Random(202612301718)
COUNT=Counter()
def shift(k,j):return tuple((i+j)%k for i in range(k))
def comp(f,g):return tuple(f[x] for x in g)
def reach(G,s):
    Q=[s];S={s}
    for u in Q:
        for v in G[u]:
            if v not in S:S.add(v);Q.append(v)
    return S
def graph(n,E):
    G=[set() for _ in range(n)]
    for u,v in E:G[u].add(v)
    return G
def strong(n,E):
    return len(reach(graph(n,E),0))==n and len(reach(graph(n,[(v,u) for u,v in E]),0))==n
def weak(n,E):return len(reach(graph(n,E+[(v,u) for u,v in E]),0))==n
def scc(n,E):
    G=graph(n,E);H=graph(n,[(v,u) for u,v in E]);C=[];rem=set(range(n))
    while rem:
        u=min(rem);B=reach(G,u)&reach(H,u);C.append(B);rem-=B
    return C,{u:i for i,B in enumerate(C) for u in B}
def latin(k):
    if k%2:return [[(2*t-c)%k for c in range(k)] for t in range(k)]
    n=k-1
    H=[[(2*t-c)%n for c in range(n)]+[(t-1)%n] for t in range(n)]
    H.append([(c-2)%n for c in range(n)]+[n])
    for t in range(n):H[t][(t+1)%n]=n
    return H
def terminal_rows(k,sigma,pi,target):
    # Entries -1 encode left owner; other entries actual head label.
    # For each c, ensure that its target (missing from first bridge) is owned in this bridge.
    K=set(range(k));F=[[-2]*k for _ in K]
    for c in K:F[sigma[c]][c]=-1
    for c in K:
        t=next(t for t in K if t!=sigma[c] and pi[t]!=target[c])
        assert F[t][c]==-2 and target[c] not in F[t]
        F[t][c]=target[c]
    for t in K:
        C=[c for c in K if F[t][c]==-2]
        avail=sorted(K-{pi[t]}-set(F[t]))
        assert len(C)==len(avail)
        for c,x in zip(C,avail):F[t][c]=x
        assert set(F[t])=={-1}|(K-{pi[t]})
    assert all(target[c] in [F[t][c] for t in K] for c in K)
    return F
def standard_rows(k,sigma,pi,H):
    return [[-1 if t==sigma[c] else pi[H[t][sigma[c]]] for c in range(k)] for t in range(k)]
def terminal_test(k,f,g=None):
    K=set(range(k));id=tuple(K);H=latin(k)
    if g is None:g=id
    assert max(Counter(g).values())<=k-2
    first=standard_rows(k,id,id,H)
    second=terminal_rows(k,f,g,id)
    # Check local tail-star reachability without assuming either predecessor strong.
    # Then independently contract both predecessor blocks and check terminal strong connectivity.
    for c in K:
        E=[]
        for side,F,pi in ((0,first,id),(1,second,g)):
            for t in K:
                N=[side*k+t]+[2*k+x for x in K if x!=pi[t]]
                a=side*k+t if F[t][c]<0 else 2*k+F[t][c]
                E.extend((a,x) for x in N if x!=a)
        G=graph(3*k,E)
        assert all(t in reach(G,c) for t in K)
        assert all(k+t in reach(G,k+f[c]) for t in K)
        def contract(x):return x//k if x<2*k else 2+x-2*k
        assert strong(k+2,[(contract(a),contract(b)) for a,b in E])
        COUNT['terminal_strong_colors']+=1
        COUNT['terminal_tail_star_checks']+=2*k
    COUNT['terminal_cases']+=1
def construct(k,n,E,pi,ell):
    K=set(range(k));H=latin(k);assert all(set(row)==K for row in H)
    assert all({H[t][c] for t in K}==K for c in K) and all(H[t][t]==t for t in K)
    C,ix=scc(n,E);I=[[] for _ in range(n)];O=[[] for _ in range(n)];cross=[]
    for e,(u,v) in enumerate(E):
        if ix[u]!=ix[v]:cross.append(e);I[v].append(e);O[u].append(e)
    nxt={};prev={};root={};inside={};term={}
    for B in C:
        if len(B)>1:continue
        u=next(iter(B));a,b=I[u],O[u]
        if not a:
            h=max(0,k-ell[u]);assert h<=len(b)
            root[u]=b[:h]
        elif ell[u]:inside[u]=a[0]
        elif b:
            nxt[a[0]]=b[0];prev[b[0]]=a[0]
        else:
            assert len(a)>=2;term[u]=(a[0],a[1])
    # Each selected through-link is a disjoint directed path; no terminal constraints.
    sigma={}
    for u,B in root.items():
        z=list(K);RNG.shuffle(z)
        for j,e in enumerate(B):sigma[e]=comp(shift(k,j),z)
    for e in cross:
        if e in prev:continue
        if e not in sigma:
            z=list(K);RNG.shuffle(z);sigma[e]=tuple(z)
        a=e
        while a in nxt:
            b=nxt[a];assert b not in sigma;sigma[b]=comp(pi[a],sigma[a]);a=b
    assert set(sigma)==set(cross)
    custom={}
    for u,(a,b) in term.items():
        custom[b]=terminal_rows(k,sigma[b],pi[b],comp(pi[a],sigma[a]))
        COUNT['free_terminal_pairs']+=1
    cross=set(cross);dirs=[[] for _ in K]
    def sink(N,F):
        assert len(N)==len(F)==k and set(N)==set(F)
        COUNT['sink_partitions']+=1
        for c,a in enumerate(F):
            dirs[c].extend((a,x) for x in N if x!=a)
            COUNT['contracted_arc_checks']+=k-1
    for e,(u,v) in enumerate(E):
        if e not in cross:
            rows=[[-1]+[pi[e][(t+c)%k] for c in range(1,k)] for t in K]
        else:rows=custom[e] if e in custom else standard_rows(k,sigma[e],pi[e],H)
        for t in K:
            N=[u*k+t]+[v*k+x for x in K if x!=pi[e][t]]
            F=[u*k+t if x<0 else v*k+x for x in rows[t]]
            sink(N,F)
    for u in range(n):
        maps=[]
        if u in root:
            R=root[u];h=len(R);z=sigma[R[0]] if h else tuple(K)
            maps=[comp(shift(k,j),z) for j in range(h,k)]
        elif u in inside:
            e=inside[u];maps=[comp(pi[e],sigma[e])]
        assert len(maps)<=ell[u]
        maps.extend([tuple(K)]*(ell[u]-len(maps)))
        for f in maps:sink([u*k+i for i in K],[u*k+x for x in f])
    for E2 in dirs:
        assert strong(n*k,E2),(k,n,E,ell,pi)
        COUNT['strong_colors']+=1
    COUNT['macro_cases']+=1
def minima(k,n,E):
    od=Counter(u for u,v in E);inc=Counter(v for u,v in E)
    return [max(0,k-od[i]-(k-1)*inc[i]) for i in range(n)]
def randpi(k,E):
    out=[]
    for e in E:
        a=list(range(k));RNG.shuffle(a);out.append(tuple(a))
    return out
def collide(k):
    while True:
        a=tuple(RNG.randrange(k) for _ in range(k))
        if max(Counter(a).values())<=k-2:return a
def custom_collisions(k,n,E,pi,ell):
    C,ix=scc(n,E);I=[[] for _ in range(n)];O=[[] for _ in range(n)]
    for e,(u,v) in enumerate(E):
        if ix[u]!=ix[v]:I[v].append(e);O[u].append(e)
    for B in C:
        if len(B)!=1:continue
        u=next(iter(B))
        if ell[u]==0 and not O[u] and len(I[u])>=2:
            pi[I[u][1]]=collide(k)
            COUNT['colliding_terminal_bridges']+=1
    return pi
def main():
    # Exhaust every relative anchor permutation through k=7, plus larger sampled sizes.
    for k in range(3,8):
        for f in permutations(range(k)):terminal_test(k,f)
    for k in range(8,25):
        for _ in range(50):terminal_test(k,randpi(k,[0])[0])
    # Arbitrary non-permutation missing maps on the second terminal bridge.
    # For k=4 exhaust normalized permutations against *all* maps with max multiplicity <=2.
    for f in permutations(range(4)):
        for g in product(range(4),repeat=4):
            if max(Counter(g).values())<=2:terminal_test(4,f,g)
    for k in range(5,16):
        for _ in range(200):terminal_test(k,randpi(k,[0])[0],collide(k))
    print('TERMINAL PASS',dict(sorted(COUNT.items())),flush=True)
    # All small labeled directed simple macrographs.
    for n in (2,3,4):
        poss=[(i,j) for i in range(n) for j in range(n) if i!=j]
        for mask in range(1,1<<len(poss)):
            E=[e for i,e in enumerate(poss) if mask>>i&1]
            if not weak(n,E):continue
            for k in (3,4,5,6,7):
                construct(k,n,E,randpi(k,E),minima(k,n,E));COUNT['all_small_graphs']+=1
    # Arbitrary extra parallel arcs, SCCs, and nonzero internal counts.
    for _ in range(1000):
        n=RNG.randrange(2,10);k=RNG.randrange(3,13);E=[]
        for i in range(1,n):
            p=RNG.randrange(i);E.append((p,i) if RNG.randrange(2) else (i,p))
        for _ in range(RNG.randrange(0,30)):E.append(tuple(RNG.sample(range(n),2)))
        ell=[l+RNG.randrange(2) for l in minima(k,n,E)]
        pi=randpi(k,E)
        if k>=4 and RNG.randrange(2):pi=custom_collisions(k,n,E,pi,ell)
        construct(k,n,E,pi,ell);COUNT['mixed_random_multigraphs']+=1
    # Many full zero-internal roots, colliding terminal anchors and arbitrary transports.
    for k in (3,4,5,6,7,8,10,12):
        for nroot in range(1,7):
            for _ in range(20):
                # guarantee k even or nroot even, use pairs with multiplicities and self pairs
                if (nroot*k)%2:continue
                A=[u for u in range(nroot) for _ in range(k)]
                RNG.shuffle(A);E=[];ell=[0]*nroot
                for j in range(0,len(A),2):
                    v=len(ell);ell.append(0)
                    for u in A[j:j+2]:
                        if RNG.randrange(2):
                            z=len(ell);ell.append(0);E.extend(((u,z),(z,v)))
                        else:E.append((u,v))
                if not weak(len(ell),E):continue
                pi=randpi(k,E)
                if k>=4 and RNG.randrange(2):pi=custom_collisions(k,len(ell),E,pi,ell)
                construct(k,len(ell),E,pi,ell);COUNT['closed_root_path_components']+=1
    print('PASS',dict(sorted(COUNT.items())),flush=True)
if __name__=='__main__':main()
