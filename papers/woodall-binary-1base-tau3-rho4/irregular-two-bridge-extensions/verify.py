#!/usr/bin/env python3
"""Exact constructive finite checks; general proof uses local list-edge coloring."""
from itertools import permutations, combinations
from random import Random
rng=Random(1818)
def matching(adj):
    n=len(adj); own={}
    def augment(i,seen):
        for j in sorted(adj[i]):
            if j not in seen:
                seen.add(j)
                if j not in own or augment(own[j],seen):
                    own[j]=i;return True
        return False
    assert all(augment(i,set()) for i in range(n))
    return {i:j for j,i in own.items()}
def regular(k,r):
    # random independent permutation decompositions of K_{k,k}
    adj=[set(range(k)) for _ in range(k)]
    R=[set() for _ in range(k)]
    for j in range(r):
        # permute right labels globally in each matching to obtain diverse regular graphs
        order=list(range(k));rng.shuffle(order); idx={x:i for i,x in enumerate(order)}
        A=[{idx[x] for x in row} for row in adj]
        M=matching(A)
        for i,j in M.items():
            x=order[j];R[i].add(x);adj[i].remove(x)
    return R
def equitable(adj):
    k=len(adj); C={}
    # Complete by artificial parallel edges to a k-regular bipartite multigraph,
    # decompose into k perfect matchings, discard the artificial edges.
    A=[[int(j in adj[i]) for j in range(k)] for i in range(k)]
    rd=[k-sum(A[i]) for i in range(k)];cd=[k-sum(A[i][j] for i in range(k)) for j in range(k)]
    for i in range(k):
        for j in range(k):
            x=min(rd[i],cd[j]);A[i][j]+=x;rd[i]-=x;cd[j]-=x
    assert not any(rd) and not any(cd)
    remain={(i,j) for i in range(k) for j in adj[i]}
    for c in range(k):
        M=matching([{j for j in range(k) if A[i][j]>0} for i in range(k)])
        for i,j in M.items():
            A[i][j]-=1
            if (i,j) in remain:C[(i,j)]=c;remain.remove((i,j))
    assert not remain
    while True:
        counts=[sum(v==c for v in C.values()) for c in range(k)]
        hi=max(range(k),key=lambda c:counts[c]);lo=min(range(k),key=lambda c:counts[c])
        if counts[hi]-counts[lo]<=1:break
        E={e:c for e,c in C.items() if c in (hi,lo)}
        adj2={}
        for e in E:
            i,j=e;adj2.setdefault(i,[]).append(e);adj2.setdefault(k+j,[]).append(e)
        visited=set();done=False
        for start in list(E):
            if start in visited:continue
            comp={start};todo=[start];visited.add(start)
            while todo:
                u,v=todo.pop()
                for z in (u,k+v):
                    for e in adj2[z]:
                        if e not in visited:visited.add(e);comp.add(e);todo.append(e)
            if sum(E[e]==hi for e in comp)>sum(E[e]==lo for e in comp):
                for e in comp:C[e]=lo if C[e]==hi else hi
                done=True;break
        assert done
    count=[sum(v==c for v in C.values()) for c in range(k)]
    assert max(count)-min(count)<=1
    for i in range(k):
        assert len({C[e] for e in C if e[0]==i})==len(adj[i])
        assert len({C[e] for e in C if e[1]==i})==sum(i in row for row in adj)
    return C
def lists_solve(k,M,head2):
    # Edges color c -> missing target x, and c -> dummy k; edge labels are rows.
    edges=[(c,x) for c in range(k) for x in sorted(M[c]|{k})]
    allowed=[(1<<k)-1 if x==k else sum(1<<i for i in range(k) if x in head2[i]) for c,x in edges]
    dc=[0]*k;dx=[0]*(k+1);ans=[-1]*len(edges)
    # MRV plus randomized tie-break, and Hall pruning at high degree dummy.
    nodes=0
    def rec(depth):
        nonlocal nodes
        nodes+=1
        if depth==len(edges):return True
        opts=[]
        for i,(c,x) in enumerate(edges):
            if ans[i]>=0:continue
            m=allowed[i]&~(dc[c]|dx[x])
            if not m:return False
            opts.append((m.bit_count(),-int(x==k),i,m))
        _,_,i,m=min(opts);c,x=edges[i]
        cand=[j for j in range(k) if m>>j&1]
        # least constraining choice for neighbors
        cand.sort(key=lambda j:sum((allowed[h]>>j)&1 for _,_,h,_ in opts if h!=i and (edges[h][0]==c or edges[h][1]==x)))
        for j in cand:
            bit=1<<j;ans[i]=j;dc[c]|=bit;dx[x]|=bit
            if rec(depth+1):return True
            dc[c]^=bit;dx[x]^=bit;ans[i]=-1
        return False
    assert rec(0)
    return dict(zip(edges,ans)),nodes
def reachable(A,start):
    R={start};todo=[start]
    while todo:
        for v in A[todo.pop()]:
            if v not in R:R.add(v);todo.append(v)
    return R
def check(k,r,s,miss1=None,miss2=None,return_rows=False):
    assert 1<=r<=k-2
    miss1=regular(k,r) if miss1 is None else miss1
    miss2=regular(k,s) if miss2 is None else miss2
    H1=[set(range(k))-x for x in miss1]; H2=[set(range(k))-x for x in miss2]
    # arbitrary repeated tail labels across rows; no regularity needed
    r=max(sum(x in S for S in miss1) for x in range(k))
    assert r>=1 and all(r<len(H)<k for H in H1+H2)
    assert all(sum(x in H for H in H1)>=k-r and sum(x in H for H in H2)>=r+1 for x in range(k))
    L1=[set(rng.sample(range(k),len(m))) for m in miss1]
    L2=[set(rng.sample(range(k),len(m))) for m in miss2]
    C=equitable(H1);M=[set(range(k)) for _ in range(k)]
    own1=[{} for _ in range(k)]
    for (i,x),c in C.items():M[c].remove(x);own1[i][c]=2*k+x
    for i in range(k):
        free=set(range(k))-set(own1[i])
        for c,x in zip(sorted(free),sorted(L1[i])):own1[i][c]=x
    assert all(1<=len(x)<=r for x in M)
    L,nodes=lists_solve(k,M,H2)
    own2=[{} for _ in range(k)]; used=[set() for _ in range(k)]
    for (c,x),i in L.items():
        v=k+min(L2[i]) if x==k else 2*k+x
        assert c not in own2[i] and v not in used[i]
        own2[i][c]=v;used[i].add(v)
    for i in range(k):
        V={k+x for x in L2[i]}|{2*k+x for x in H2[i]}
        assert used[i]<=V
        for c,v in zip(sorted(set(range(k))-set(own2[i])),sorted(V-used[i])):own2[i][c]=v
    total=0
    for c in range(k):
        A=[set() for _ in range(3*k)]
        for b in (0,k):
            for i in range(k):A[b+i].add(b+(i+1)%k) # preexisting strong predecessor color digraph
        for i in range(k):
            V1=L1[i]|{2*k+x for x in H1[i]};V2={k+x for x in L2[i]}|{2*k+x for x in H2[i]}
            assert set(own1[i])==set(own2[i])==set(range(k))
            assert set(own1[i].values())==V1 and set(own2[i].values())==V2
            A[own1[i][c]].update(V1-{own1[i][c]});A[own2[i][c]].update(V2-{own2[i][c]})
        assert len(reachable(A,0))==3*k
        AT=[set() for _ in A]
        for i,row in enumerate(A):
            total+=len(row)
            for j in row:AT[j].add(i)
        assert len(reachable(AT,0))==3*k
    if return_rows:return own1,own2
    return nodes,total
def all_regular(k,r):
    # enumerate regular Boolean matrices for small k directly
    pats=list(combinations(range(k),r))
    def go(rows,counts):
        if len(rows)==k:
            if counts==[r]*k:yield [set(x) for x in rows]
            return
        for row in pats:
            new=counts[:]
            for x in row:new[x]+=1
            if max(new)<=r and min(new)+k-len(rows)-1>=r:yield from go(rows+[row],new)
    yield from go([],[0]*k)
n=c=arcs=nodes=0
for k in range(3,6):
    for r in range(1,k):
        for s in range(r,k-r):
            # all regular omission pairs at k=3,4, and k=5 sampled
            R=list(all_regular(k,r));S=list(all_regular(k,s))
            pairs=[(a,b) for a in R for b in S] if k<=4 else [(rng.choice(R),rng.choice(S)) for _ in range(250)]
            for a,b in pairs:
                x,y=check(k,r,s,a,b);n+=1;c+=k;nodes+=x;arcs+=y
for k in range(6,13):
    for r in range(1,(k-1)//2+1):
        for s in range(r,k-r):
            for _ in range(12):
                x,y=check(k,r,s);n+=1;c+=k;nodes+=x;arcs+=y
regular_n=n
# Exhaust every k=3 omission map against all permutation second maps when admissible.
for k in (3,4):
    for m in __import__('itertools').product(range(k),repeat=k):
        r=max(m.count(x) for x in range(k))
        if r>k-2:continue
        for p in permutations(range(k)):
            x,y=check(k,r,1,[{v} for v in m],[{v} for v in p]);n+=1;c+=k;nodes+=x;arcs+=y
# Variable degrees and deliberate nonregular head omission patterns.
for k in range(5,17):
    for _ in range(120):
        # Draw regular omission patterns then delete some omissions, preserving at least one per row.
        r0=rng.randrange(1,k-1)
        rflat=min(r0,k-r0-1)
        A=regular(k,rflat)
        if rng.randrange(2) and r0>rflat:
            # Increase collision of selected omissions in one column without changing row degrees.
            j=rng.randrange(k)
            while sum(j in row for row in A)<r0:
                rows=[i for i,row in enumerate(A) if j not in row and row]
                i=rng.choice(rows);A[i].remove(rng.choice(sorted(A[i])));A[i].add(j)
        for row in A:
            if len(row)>1 and rng.randrange(2):row.remove(rng.choice(sorted(row)))
        r=max(sum(x in row for row in A) for x in range(k))
        if not all(1<=len(row)<k-r for row in A):continue
        B=regular(k,rng.randrange(1,k-r))
        for row in B:
            if len(row)>1 and rng.randrange(2): row.remove(rng.choice(sorted(row)))
        x,y=check(k,r,1,A,B);n+=1;c+=k;nodes+=x;arcs+=y
print(f'Irregular tests: {n-regular_n}, including all admissible singleton omission maps at k=3,4.')
print(f'PASS: {n} bridge pairs, {c} strong colors, {arcs} distinct contracted arcs, {nodes} exact list-color search nodes')

# Full recursive macrographs with strongly connected seeds and added arbitrary bridges.
macro=coltot=atot=sinktot=0
for k in range(3,11):
    for rep in range(40):
        n=rng.randrange(3,10)
        rows=[]
        # Two independent seed blocks, each k complete sinks.
        for b in (0,1):
            for i in range(k):rows.append({c:b*k+(i+c)%k for c in range(k)})
        for b in range(2,n):
            p1=rng.randrange(b);p2=rng.randrange(b)
            r=rng.randrange(1,(k-1)//2+1);s=rng.randrange(r,k-r)
            o1,o2=check(k,r,s,return_rows=True)
            for local,p,off in [(o1,p1,0),(o2,p2,k)]:
                for row in local:
                    rows.append({c:(p*k+(v-off) if v<2*k else b*k+v-2*k) for c,v in row.items()})
        # Extra arbitrary bridges guarantee macro weak connectivity, no order restriction.
        for b in range(1,n):
            a=rng.randrange(b)
            for i in range(k):
                r=rng.randrange(1,k);L=rng.sample(range(a*k,(a+1)*k),r);H=rng.sample(range(b*k,(b+1)*k),k-r)
                row={i:L.pop(),(i+1)%k:H.pop()}
                for c,v in zip(sorted(set(range(k))-set(row)),L+H):row[c]=v
                rows.append(row)
        for row in rows:
            assert len(set(row.values()))==k and set(row)==set(range(k))
        for c in range(k):
            A=[set() for _ in range(n*k)];AT=[set() for _ in A]
            for row in rows:A[row[c]].update(set(row.values())-{row[c]})
            for i,R in enumerate(A):
                atot+=len(R)
                for j in R:AT[j].add(i)
            assert len(reachable(A,0))==len(A) and len(reachable(AT,0))==len(A)
            coltot+=1
        macro+=1;sinktot+=len(rows)
print(f'PASS recursive macrographs: {macro}, {sinktot} sink color bijections, {coltot} strong full contractions, {atot} distinct contracted arcs')
