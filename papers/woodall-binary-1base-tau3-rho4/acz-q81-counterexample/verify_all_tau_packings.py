"""Independent exact constructive extension of R354 to every tau; finite replay."""
from collections import Counter
from itertools import combinations
from verify_r354_acz_q81_all_tau_refutation import build_hypergraph, build_digraph

def construct(tau):
    H=build_hypergraph(tau); n=3*tau; N=len(H); m=n-6
    chosen=[None]*n
    extra={0:0,1:0,3:0,2:1,4:1,5:3}
    for j in range(2,m-1):
        extra[6+j]={0:2,1:0,2:1}[j%3]
    for i in range(n):
        k=extra.get(i,next(k for k,x in enumerate(H) if i in x))
        chosen[i]=(k,H[k].index(i))
    remove=set(chosen)
    # Right dummy indices fill remaining degrees at passive vertices, producing
    # a balanced tau-regular bipartite multigraph. Each color is a matching.
    adj=[{} for _ in range(N)]
    for k,h in enumerate(H):
        for j,i in enumerate(h):
            if (k,j) not in remove:
                adj[k].setdefault(i,[]).append(j)
    deficits=[(k,j) for k,j in chosen]
    assert len(deficits)==n
    for z,(k,_) in enumerate(deficits):
        adj[k].setdefault(n+z//tau,[]).append(-1)
    assert all(sum(map(len,a.values()))==tau for a in adj)
    colors={}
    for c in range(tau):
        match=[-1]*N
        def aug(k,seen):
            for i in adj[k]:
                if i not in seen:
                    seen.add(i)
                    if match[i]<0 or aug(match[i],seen):
                        match[i]=k;return True
            return False
        for k in range(N): assert aug(k,set())
        for i,k in enumerate(match):
            a=adj[k][i];j=a.pop()
            if not a: del adj[k][i]
            if i<n:colors[k,j]=c
    for k,h in enumerate(H):
        missing=iter(sorted(set(range(tau))-{colors[k,j] for j in range(tau) if (k,j) in colors}))
        for j in range(tau):
            if (k,j) not in colors: colors[k,j]=next(missing)
        assert {colors[k,j] for j in range(tau)}==set(range(tau))
    dup=[colors[k,j] for k,j in chosen]
    groups=[{i for i,d in enumerate(dup) if d==c} for c in range(tau)]
    assert all(len(C)==3 for C in groups)
    def delta(A): return sum(bool(A.intersection(h)) for h in H)-len(A)
    assert all(delta(C)>=4 for C in groups)
    # Independently audit all triple obstructions up to tau=18.
    if tau<=18:
        for T in combinations(range(n),3):
            if delta(set(T))<=3: assert len({chosen[i][0] for i in T})<3
    n_act,n_pas,n_sink,in_arcs,_,slots=build_digraph(tau)
    arc_col={}
    for t,(k,j,i) in enumerate(slots): arc_col[n_act+k,t]=colors[k,j]
    for i in range(n):
        by=[[] for _ in range(tau)]
        for t in range(i*(tau+1),(i+1)*(tau+1)):
            k,j,_=slots[t];by[colors[k,j]].append(t)
        d=dup[i]
        assert [len(x) for x in by]==[1+(r==d) for r in range(tau)]
        ts=by[d][-1]
        for u,k in enumerate(r for r in range(tau) if r!=d):
            source=i*(tau-1)+u
            arc_col[source,ts]=k
            for r in range(tau): arc_col[source,by[r][0]]=(r+k-d)%tau
    assert len(arc_col)==sum(map(len,in_arcs))
    indeg=Counter();outdeg=Counter()
    for t,srcs in enumerate(in_arcs):
        for u in srcs:
            c=arc_col[u,t];indeg[t,c]+=1;outdeg[u,c]+=1
    assert all(indeg[t,c]==1 for t in range(n_sink) for c in range(tau))
    for u in range(n_act+n_pas):
        if u>=n_act:
            assert all(outdeg[u,c]==1 for c in range(tau))
        else:
            counts=[outdeg[u,c] for c in range(tau)]
            assert sorted(counts)==[1]*(tau-1)+[2]
            assert counts[dup[u//(tau-1)]]==1
    return n_sink*tau

if __name__=="__main__":
    total=sum(construct(t) for t in range(3,31))
    print(f"PASS: all 28 tau=3..30, {total:,} directed arcs; all obstruction triples tau<=18; exact rounded factors.")
