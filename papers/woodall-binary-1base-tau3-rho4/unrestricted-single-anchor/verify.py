#!/usr/bin/env python3
from random import Random
from collections import Counter
rng=Random(181836)
def edgecolor(rows,k,n):
    # Split each head's incident rows into groups of k, giving clones.
    inc=[[] for _ in range(n)]
    for j,H in enumerate(rows):
        for x in sorted(H):inc[x].append(j)
    assert min(map(len,inc))>=k
    edges=[];clone=0
    for x,L in enumerate(inc):
        for i in range(0,len(L),k):
            for j in L[i:i+k]:edges.append((j,clone,x))
            clone+=1
    # Incremental two-color path swaps for proper bipartite edge-coloring.
    cols={};byrow=[{} for _ in rows];byclone=[{} for _ in range(clone)]
    for j,y,x in edges:
        A=set(range(k))-set(byrow[j]);B=set(range(k))-set(byclone[y])
        assert A and B
        common=A&B
        if not common:
            a=min(A);b=min(B)
            v=(0,j);path=[];seen=set()
            # Component of j in colors {a,b} is a path, starts with b, cannot contain y.
            while v not in seen:
                seen.add(v);side,i=v;tab=byrow[i] if side==0 else byclone[i]
                out=[(c,e) for c,e in tab.items() if c in (a,b) and e not in path]
                if not out:break
                assert len(out)==1
                c,e=out[0];path.append(e);v=(1,e[1]) if side==0 else (0,e[0])
            assert (1,y) not in seen
            old=[cols[e] for e in path]
            for e,c in zip(path,old):del byrow[e[0]][c];del byclone[e[1]][c]
            for e,c in zip(path,old):
                d=a if c==b else b;cols[e]=d;byrow[e[0]][d]=e;byclone[e[1]][d]=e
            common=set(range(k))-set(byrow[j])-set(byclone[y]);assert b in common
        c=min(common);e=(j,y,x);cols[e]=c;byrow[j][c]=e;byclone[y][c]=e
    own=[[-1]*k for _ in rows]
    for e,c in cols.items():own[e[0]][c]=e[2]
    return own,inc
def reachable(rows,own,c,n):
    A=[set() for _ in range(n+1)];P=n
    for H,R in zip(rows,own):
        x=P if R[c]<0 else R[c];A[x].update(H|{P})
    R={P};todo=[P]
    while todo:
        for y in A[todo.pop()]:
            if y not in R:R.add(y);todo.append(y)
    return R
def check(k,rows,n,initial=None,return_own=False):
    own,inc=edgecolor(rows,k,n)
    if initial is not None:own=[list(x) for x in initial]
    def validate():
        cnt=[Counter() for _ in range(k)]
        for row,H in zip(own,rows):
            assert len(row)==k and len([x for x in row if x>=0])==len(H) and set(x for x in row if x>=0)==H
            for c,x in enumerate(row):cnt[c][x]+=1
        assert all(cnt[c][x]>=1 for c in range(k) for x in range(n))
        return cnt
    cnt=validate()
    R=[reachable(rows,own,c,n) for c in range(k)];swaps=0;initial=sum(map(len,R))
    while min(map(len,R))<n+1:
        c=min(range(k),key=lambda c:len(R[c]));U=set(range(n))-R[c]
        x=next(x for x in sorted(U) if cnt[c][x]>=2)
        tails=Counter(d for j in inc[x] for d,v in enumerate(own[j]) if v<0)
        assert not tails[c]
        # Construct color graph edges owner -> tail over the distinct x rows.
        # BFS terminates at a tail color occurring in at least two distinct rows.
        from collections import deque
        parent={c:None};Q=deque([c]);target=None
        while Q and target is None:
            a=Q.popleft()
            for j in inc[x]:
                if own[j][a]!=x:continue
                for d,v in enumerate(own[j]):
                    if v>=0 or d in parent:continue
                    parent[d]=(a,j)
                    if tails[d]>=2:target=d;break
                    Q.append(d)
                if target is not None:break
        assert target is not None, (k,x,rows,own)
        chain=[];d=target
        while d!=c:
            a,j=parent[d];chain.append((j,a,d));d=a
        chain=chain[::-1]
        # Distinct colors and distinct owner rows (head x occurs once per row).
        assert len({j for j,a,d in chain})==len(chain)
        assert len(chain)<=k-1
        for j,a,d in chain:
            assert own[j][a]==x and own[j][d]==-1
            own[j][a],own[j][d]=own[j][d],own[j][a]
            cnt[a][x]-=1;cnt[d][x]+=1
        newR=[reachable(rows,own,a,n) for a in range(k)]
        assert R[c]<newR[c] and x in newR[c]
        assert all(old<=new for old,new in zip(R,newR))
        R=newR
        chainlengths[len(chain)]+=1
        swaps+=1;assert swaps<=k*n
    validate()
    return (swaps,k*(n+1)-initial,own) if return_own else (swaps,k*(n+1)-initial)
chainlengths=Counter()
n_graphs=n_rows=n_colors=n_swaps=n_defects=0
# Dense-head sparse-tail cases, including all sizes up to k-1.
for k in range(2,19):
    for t in range(180):
        n=rng.randrange(2,35);rows=[]
        maxh=min(n,k-1)
        for _ in range(rng.randrange(n*k//maxh,n*k//maxh+15)):
            rows.append(set(rng.sample(range(n),rng.randrange(1,maxh+1))))
        cnt=Counter(x for H in rows for x in H)
        for x in range(n):
            while cnt[x]<k:
                H={x}|set(rng.sample([y for y in range(n) if y!=x],rng.randrange(maxh)))
                rows.append(H);cnt.update(H)
        s,d=check(k,rows,n);n_graphs+=1;n_rows+=len(rows);n_colors+=k;n_swaps+=s;n_defects+=d
# Cyclic high-degree all-head fixtures with fixed tail colors. Construct k-1 head rows per head, c=0 owner in all.
# For every row j, unique tail color j mod k-1 + 1, other colors own cyclic heads.
# Each head has k-1 owner c rows, exceeds k (or add two cycles for k=2); other colors own at least once.
for k in range(3,19):
  for n in range(k-1,k+18):
    rows=[];O=[]
    for i in range(n):
      H={(i+j)%n for j in range(k-1)}
      for z in range(1,k):
        rows.append(H);row=[-1]*k;row[0]=i
        for a,d in enumerate([d for d in range(1,k) if d!=z],1):row[d]=(i+a)%n
        O.append(row)
    s,d=check(k,rows,n,O);assert d>=n and s>0
    n_graphs+=1;n_rows+=len(rows);n_colors+=k;n_swaps+=s;n_defects+=d
# Explicit fixtures in which x=0 has no length-one repair, and the shortest
# owner-to-repeated-tail route has arbitrary prescribed length L.
for L in range(2,9):
    k=2*L+1;n=k;rows=[];O=[]
    pairs=[(0,1),(0,2)]
    for depth in range(1,L-1):
        pairs.extend([(2*depth-1,2*depth+1),(2*depth,2*depth+2)])
    end=2*L-1;spare=2*L
    pairs.extend([(2*L-3,end),(2*L-2,end),(end,spare),(spare,end)])
    H=set(range(k-1))
    for a,d in pairs:
        row=[-1]*k;row[a]=0
        for col,x in zip([i for i in range(k) if i not in (a,d)],range(1,k-1)):row[col]=x
        rows.append(H);O.append(row)
    # No additional row contains x=0; all colors other than 0 occur as tails.
    for d in range(1,k):
        cols=[i for i in range(k) if i!=d]
        for rot in range(k-1):
            row=[-1]*k
            for i,a in enumerate(cols):row[a]=1+(i+rot)%(k-1)
            rows.append(set(range(1,k)));O.append(row)
    assert len(reachable(rows,O,0,n))==1
    before=chainlengths[L]
    s,d=check(k,rows,n,O)
    assert chainlengths[L]>before
    n_graphs+=1;n_rows+=len(rows);n_colors+=k;n_swaps+=s;n_defects+=d
    print(f'Explicit depth-{L} fixture: k={k}, {len(rows)} rows, {s} repair chains')
print(f'PASS {n_graphs} graphs, {n_rows} sinks, {n_colors} final strong colors, {n_swaps} strict reachability repair chains, {n_defects} initial reachability deficit, chain lengths {dict(sorted(chainlengths.items()))}')

# Full original directed graph checks (no reliance on anchor contraction in this check).
fullgraphs=fullrows=fullcolors=fullarcs=0
for k in range(2,13):
  for _ in range(32):
    n=rng.randrange(2,16);heads=[]
    for i in range(n):
      for j in range(k):
        heads.append({i}|set(rng.sample([x for x in range(n) if x!=i],rng.randrange(min(n,k-1)))))
    s,d,own=check(k,heads,n,return_own=True)
    # Seed complete K_{k,k}, each color covers all vertices by a perfect matching.
    L=k+n;R=k+len(heads);edges=[]
    for i in range(k):
      for j in range(k):edges.append((i,L+j,(i+j)%k))
    for i,(H,owners) in enumerate(zip(heads,own)):
      tails=iter(rng.sample(range(k),k-len(H)))
      for c,x in enumerate(owners):
        edges.append((k+x if x>=0 else next(tails),L+k+i,c))
    assert len(edges)==k*R
    for c in range(k):
      A=[[] for _ in range(L+R)];B=[[] for _ in range(L+R)]
      for u,v,color in edges:
        A[u].append(v);B[v].append(u)
        if color==c:A[v].append(u);B[u].append(v)
      for adj in (A,B):
        reached={0};todo=[0]
        while todo:
          for v in adj[todo.pop()]:
            if v not in reached:reached.add(v);todo.append(v)
        assert len(reached)==L+R
      fullcolors+=1;fullarcs+=len(edges)+R
    fullgraphs+=1;fullrows+=R
print(f'FULL ORIGINAL GRAPH PASS {fullgraphs} seed+attachments, {fullrows} sink rows, {fullcolors} strong colors, {fullarcs} forward/reverse augmented arcs')
