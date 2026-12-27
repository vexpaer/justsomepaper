"""Independent exact enumeration of dicuts and strong-connectivity certificates."""
import random
from itertools import combinations
R=random.Random(441442)
def matching(rows):
    n=len(rows); right={}
    def aug(i,seen):
        for j in sorted(rows[i]):
            if j in seen:continue
            seen.add(j)
            if j not in right or aug(right[j],seen):
                right[j]=i;return True
        return False
    assert all(aug(i,set()) for i in range(n))
    return {i:j for j,i in right.items()}
def factor(p,deleted,palette):
    perm=dict(deleted)
    perm.update(zip(sorted(set(range(p))-perm.keys()),sorted(set(range(p))-set(perm.values()))))
    assert len(perm)==p
    ids=list(range(p)); rows=[set(ids) for _ in ids]
    if palette is None:
        cols=[dict(perm)]
        for i,j in perm.items():rows[i].remove(j)
        while rows[0]:
            m=matching(rows);cols.append(m)
            for i,j in m.items():rows[i].remove(j)
        return [{(i,j) for i,j in m.items() if (i,j) not in deleted} for m in cols[1:]]
    # Two disjoint matchings: extension of deletion, and derangement with cycles of length 2 and p-2.
    if not deleted:
        return [{(i,(i+c)%p) for i in ids} for c in ids]
    q={i:perm[(1-i) if i<2 else 2+(i-1)%(p-2)] for i in ids}
    assert all(q[i]!=perm[i] for i in ids)
    cols=[None]*p
    a,b=palette; cols[a]=dict(perm);cols[b]=dict(q)
    for i in (0,1):cols[a][i],cols[b][i]=cols[b][i],cols[a][i]
    for i in ids:rows[i]-={perm[i],q[i]}
    for c in ids:
        if cols[c] is not None:continue
        m=matching(rows);cols[c]=m
        for i,j in m.items():rows[i].remove(j)
    return [{(i,j) for i,j in m.items() if (i,j) not in deleted} for m in cols]
def strong(n,A):
    for pair in (A,[(v,u) for u,v in A]):
        adj=[[] for _ in range(n)]
        for u,v in pair:adj[u].append(v)
        seen={0};stack=[0]
        while stack:
            for v in adj[stack.pop()]:
                if v not in seen:seen.add(v);stack.append(v)
        if len(seen)!=n:return False
    return True
def trial(p,T,mode,full,exhaust):
    n=len(T)+1; adj=[[] for _ in range(n)]
    for u,v in T:adj[u].append(v);adj[v].append(u)
    root=next(i for i in range(n) if len(adj[i])==1)
    depth={root:0}; stack=[root]
    for u in stack:
        for v in adj[u]:
            if v not in depth:depth[v]=depth[u]+1;stack.append(v)
    A=set();P=[set() for _ in range(p if mode else p-1)]
    for u,v in T:
        if depth[u]%2:u,v=v,u
        leaf=min(len(adj[u]),len(adj[v]))==1
        k=0 if (mode and leaf) else (p if full else R.randrange(p+1))
        if not mode and leaf:k=max(k,1)
        deleted=set(zip(R.sample(range(p),k),R.sample(range(p),k)))
        palette=([0,1] if min(depth[u],depth[v])%2==0 else [2,3]) if mode else None
        for i in range(p):
            for j in range(p):
                if (i,j) not in deleted:A.add((u*p+i,v*p+j))
        for c,m in enumerate(factor(p,deleted,palette)):
            assert m
            P[c]|={(u*p+i,v*p+j) for i,j in m}
    assert sum(map(len,P))==len(set.union(*P)) and set.union(*P)<=A
    for J in P:assert strong(n*p,list(A|{(v,u) for u,v in J}))
    cut_count=0
    if exhaust:
        masks=[(1<<u,1<<v) for u,v in A]; minimum=len(A)
        per=[[(1<<u,1<<v) for u,v in J] for J in P]
        for U in range(1,(1<<(n*p))-1):
            if any(not(U&u) and U&v for u,v in masks):continue
            cut_count+=1
            minimum=min(minimum,sum(bool(U&u) and not(U&v) for u,v in masks))
            for Q in per:assert any(U&u and not(U&v) for u,v in Q)
        assert minimum==len(P),(minimum,len(P))
    return cut_count
def main():
    checks=0;cuts=0
    for p in range(4,6):
        for T in [[(0,1)],[(0,1),(1,2),(2,3)],[(0,1),(1,2),(1,3)]]:
            for mode in (False,True):
                for full in (False,True):
                    cuts+=trial(p,T,mode,full,True);checks+=1
    for p in range(4,19):
        for i in range(25):
            T=[(j,R.randrange(j)) for j in range(1,R.randrange(3,19))]
            trial(p,T,i%2,i%3==0,False);checks+=1
    print(f'{checks} tree blowups, {cuts} exact dicuts, all color classes checked by bidirected reachability. PASS')
if __name__=='__main__':main()
