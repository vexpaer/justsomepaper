"""Replay the optimal one-rung-colour decompositions for all trees of order <=8
and seeded random trees up to 100 vertices. No third-party dependencies.
"""
from itertools import product
from heapq import heapify, heappop, heappush
from random import Random

def tree_from_prufer(n, seq):
    d = [1]*n
    for x in seq:
        d[x] += 1
    q = [i for i,x in enumerate(d) if x==1]
    heapify(q)
    edges = []
    for x in seq:
        y = heappop(q)
        edges.append((y,x))
        d[x] -= 1
        if d[x]==1:
            heappush(q,x)
    edges.append(tuple(q))
    return edges

def construct(n, edges):
    adj = [[] for _ in range(n)]
    for a,b in edges:
        adj[a].append(b)
        adj[b].append(a)
    d = max(map(len,adj), default=0)
    # Proper d-edge colouring by growing from roots, with all incident colours distinct.
    colours = {}
    seen = set()
    for root in range(n):
        if root in seen:
            continue
        seen.add(root)
        stack=[(root,-1)]
        while stack:
            v,pc = stack.pop()
            it=(c for c in range(d) if c!=pc)
            for u in adj[v]:
                if u in seen:
                    continue
                c=next(it)
                colours[tuple(sorted((u,v)))]=c
                seen.add(u)
                stack.append((u,c))
    count = 2 if d==1 else (d+2)//2 if d%2==0 else (d+1)//2
    partition=[[] for _ in range(count)]
    for v in range(n):
        partition[0].append((v,n+v))
    for (u,v),c in colours.items():
        for i in range(2):
            if d==1:
                t=1
            elif d%2==0:
                t=1+c//2
            elif c==0:
                t=1
            elif c==1:
                t=i
            elif c==2:
                t=1-i
            else:
                t=(c+1)//2
            partition[t].append((i*n+u,i*n+v))
    return partition

def verify(n, edges):
    parts=construct(n,edges)
    flat=[tuple(sorted(e)) for part in parts for e in part]
    truth={(i*n+min(u,v),i*n+max(u,v)) for u,v in edges for i in range(2)}|{(u,n+u) for u in range(n)}
    assert set(flat)==truth and len(flat)==len(truth)
    assert all((u,n+u) in parts[0] for u in range(n))
    for part in parts:
        parent=list(range(2*n))
        degree=[0]*(2*n)
        def find(v):
            while parent[v]!=v:
                parent[v]=parent[parent[v]]
                v=parent[v]
            return v
        for a,b in part:
            degree[a]+=1
            degree[b]+=1
            ra,rb=find(a),find(b)
            assert ra!=rb, (n,edges,part)
            parent[ra]=rb
        assert max(degree)<=2
    degree=[0]*n
    for u,v in edges:
        degree[u]+=1; degree[v]+=1
    d=max(degree)
    lower=(d+2)//2
    if d==1 and edges: lower=2  # the prism contains a square
    assert len(parts)==lower

if __name__=='__main__':
    verify(1,[])
    count=1
    for n in range(2,9):
        for seq in product(range(n),repeat=n-2):
            verify(n,tree_from_prufer(n,seq)); count+=1
    rng=Random(20261222)
    for _ in range(3000):
        n=rng.randint(2,100)
        verify(n,tree_from_prufer(n,[rng.randrange(n) for _ in range(n-2)])); count+=1
    print(f'{count:,} labelled-tree instances: all checked')
