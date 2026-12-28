from itertools import combinations
from collections import Counter
# (sink, color) at each source; arcs individually labeled including parallels.
rows=[[(1,2),(3,1),(4,0),(4,2)],[(0,1),(3,2),(5,0),(5,1)],[(0,2),(1,0),(6,1),(6,2)],[(2,2),(3,0),(7,1),(7,0)],[(1,1),(2,0),(8,2),(8,0)],[(0,0),(2,1),(9,2),(9,1)],[(4,1),(5,2),(10,0),(11,0)],[(6,0),(7,2),(10,1),(11,1)],[(8,1),(9,0),(10,2),(11,2)]]
A=[(s,9+t,c) for s,row in enumerate(rows) for t,c in row]
assert len(A)==36 and len({(s,t) for s,t,c in A})==30
assert list(Counter(t for s,t,c in A).values())==[3]*12
nb=[set() for _ in range(12)]
for s,t,c in A: nb[t-9].add(s)
seen={0}
while True:
    ns=seen|{t for s,t,c in A if s in seen}|{s for s,t,c in A if t in seen}
    if ns==seen: break
    seen=ns
assert len(seen)==21
# Each ideal contains any source subset S and an arbitrary subset of sinks all of whose sources lie in S.
# Constraint |B∩U| >= 1+|U∩T|-|U∩S|; so for fixed S retain the strongest allowed inequality.
allB=list(combinations(range(9),3))
bsets=[set(b) for b in allB]; valid=set(allB); tau=100; n=0
for mask in range(512):
    S={s for s in range(9) if mask>>s&1}
    eligible=[t+9 for t in range(12) if nb[t]<=S]
    for tm in range(1<<len(eligible)):
        T={t for i,t in enumerate(eligible) if tm>>i&1}; U=S|T
        if not U or len(U)==21: continue
        cut=[c for s,t,c in A if s in S and t not in T]
        assert cut and set(cut)=={0,1,2}
        tau=min(tau,len(cut)); n+=1
        valid={b for b in valid if len(set(b)&S)>=1+len(T)-len(S)}
assert n==13551 and tau==3
bad=set(allB)-valid
assert bad=={(0,3,4),(1,3,5),(0,1,2),(2,4,5)}
assert all(b in valid for b in [(0,1,6),(2,3,7),(4,5,8)])
restricted={b for b in valid if max(b)<=6}
assert len(restricted)==31
dual={tuple(sorted(set(range(9))-set(b))) for b in valid}
contracted={tuple(x for x in b if x not in {7,8}) for b in dual if {7,8}<=set(b)}
assert contracted=={tuple(sorted(set(range(7))-set(b))) for b in restricted}
print(f'PASS: {n} proper ideals, min cut {tau}, {len(valid)} bases, {len(restricted)} and {len(contracted)} minor bases; all three colors hit every ideal.')
# Simultaneously split each of the six double-arc sinks.
# Keep original active source IDs; add two neutral degree-3 sources per split.
split=set(range(13,19)); A2=[]; nxt=21
for t in range(9,21):
    inc=[(s,c) for s,tt,c in A if tt==t]
    if t not in split:
        A2.extend((s,t,c) for s,c in inc); continue
    sinks=[t,nxt,nxt+1]; neutral=[nxt+2,nxt+3]; nxt+=4
    bycolor=dict((c,s) for s,c in inc)
    for i in range(3):
        A2.append((bycolor[i],sinks[i],i))
        for j,u in enumerate(neutral,1): A2.append((u,sinks[i],(i+j)%3))
assert nxt==45 and len(A2)==72 and len({(s,t) for s,t,c in A2})==72
sources=set(s for s,t,c in A2); sinks=set(t for s,t,c in A2)
assert len(sources)==21 and len(sinks)==24
assert all(sum(s==i for s,t,c in A2)==(4 if i<9 else 3) for i in sources)
assert all(sum(t==i for s,t,c in A2)==3 for i in sinks)
# Exact local maxima: for each selection of external incidences and neutral sources,
# enumerate every allowed subset of replacement sinks. Check excess is <= old excess,
# with strict inequalities for nonempty neutral selections without original sources.
cases=0
for tau in range(2,10):
    for ext in range(1<<tau):
        # all neutral sources have identical sink adjacency. Their cardinality suffices.
        for j in range(tau):
            eligible=ext if j==tau-1 else 0
            best=eligible.bit_count()-j
            assert best <= int(ext==(1<<tau)-1)
            if ext==0 and j>0: assert best<0
            if ext==(1<<tau)-1 and j<tau-1: assert best<1
            cases+=1
# Check compressed base inequalities of the 45-vertex construction independently.
# Every sink with both neutrals included contributes exactly when its external source included.
V=set(sources)|set(sinks)
assert len(V)==45
for mask in range(1,511):
    S={s for s in range(9) if mask>>s&1}
    old=sum(N<=S for N in nb)-len(S)
    new=sum(N<=S for t,N in enumerate(nb,9) if t not in split)-len(S)
    for t in split:
        count=sum(s in S for s,tt,c in A if tt==t)
        new+=max(0,count-2)
    assert old==new
    assert 4*len(S)-3*(new+len(S))>=3
for c in range(3):
    B=[(t,s) for s,t,k in A2]+[(s,t) for s,t,k in A2 if k==c]
    for rev in (False,True):
        seen={0}
        while True:
            ns=seen|{(s if rev else t) for s,t in B if (t if rev else s) in seen}
            if ns==seen: break
            seen=ns
        assert seen==V
print(f'PASS: simple graph {len(V)} vertices, {len(A2)} arcs; {cases} general local masks, 510 active shore maxima, all three strong auxiliary digraphs.')
def compressed_nonbases(ar):
    nbs=[0]*12
    for s,t,c in ar:nbs[t-9]|=1<<s
    bset=set(allB)
    for X in range(1,511):
        n=sum(m&X==m for m in nbs)
        assert 4*X.bit_count()-3*n>=3
        rhs=1+n-X.bit_count()
        bset={b for b in bset if sum((X>>s)&1 for s in b)>=rhs}
    for c in range(3):
        edges=[(t,s) for s,t,k in ar]+[(s,t) for s,t,k in ar if k==c]
        for rev in (False,True):
            seen={0}
            while True:
                ns=seen|{(s if rev else t) for s,t in edges if (t if rev else s) in seen}
                if ns==seen:break
                seen=ns
            assert len(seen)==21
    return set(allB)-bset
def switch(ar,i,j):
    ar=[list(e) for e in ar]
    assert ar[i][2]==ar[j][2]
    ar[i][1],ar[j][1]=ar[j][1],ar[i][1]
    return ar
A_two=switch(A,1,10)
A_uniform=switch(A_two,0,22)
assert compressed_nonbases(A_two)=={(0,1,2),(1,3,5)}
assert compressed_nonbases(A_uniform)==set()
Nbad={frozenset(x) for x in [(0,1,4,5),(0,2,4,6),(0,1,2,3),(0,3,5,6)]}
V8=set(range(8))
for i in range(8):
    ctr={x-{i} for x in Nbad if i in x}
    if i==0: assert len(ctr)==4 and all(len(x&y)==1 for x,y in combinations(ctr,2))
    elif i==7:assert not ctr
    else: assert len(ctr)==2 and len(set.intersection(*(set(x) for x in ctr)))==1
assert {frozenset(7-x for x in V8-y) for y in Nbad}==Nbad
print('PASS: two same-colour switches give two-line and uniform 1-base matroids; all eight contraction patterns and self-dual relabelling.')
