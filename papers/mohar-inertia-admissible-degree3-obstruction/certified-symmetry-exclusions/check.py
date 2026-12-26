"""Exact independent verifier. No optimization solver or floating arithmetic.
For each certified orbit class reconstruct full-cube Moebius constraints by
enumerating submasks, then validate a complete binary branch tree. Leaves
must be contradicted by sound integer interval propagation, never a solver flag.
"""
import json,itertools,gzip,sys
from collections import deque
from pathlib import Path
from exact_system import cases,system
def direct(q,s,sz,gens,pl,ph,ct,name):
    blocks=[];a=0
    for k in sz:blocks.append(((1<<k)-1)<<a);a+=k
    assert a==q
    def cls(x):
        k=tuple((x&m).bit_count() for m in blocks)
        visited={k};todo=[k]
        while todo:
            u=todo.pop()
            for g in gens or []:
                v=tuple(u[j] for j in g)
                if v not in visited:visited.add(v);todo.append(v)
        return min(visited)
    S=1<<q
    orb=[cls(i) for i in range(S)]
    targets={}
    for t in range(S):
        if t.bit_count()>s:targets.setdefault(orb[t],t)
    fixed={orb[S-1]}
    if pl or ph:
        fixed|={orb[v] for v in range(S) if (pl and v.bit_count()<=pl) or (ph and v.bit_count()>=q-ph)}
    keys=sorted(set(orb)-fixed);loc={k:i for i,k in enumerate(keys)}
    rows=[]
    for k,t in sorted(targets.items()):
        coeff=[0]*len(keys)
        v=t
        while True:
            j=loc.get(orb[v])
            if j is not None:coeff[j]+=(-1)**(t.bit_count()-v.bit_count())
            if not v:break
            v=(v-1)&t
        b=int(t==S-1)
        rows.append((coeff,b))
        if t==S-1 and ct is not None:rows.append(([-c for c in coeff],-ct))
    return rows,len(keys)
def check(case,filename):
    rows,n=direct(*case)
    # Direct coefficients independently checked with archived search-row formula.
    keys,original,g=system(*case)
    assert len(keys)==n and original==rows
    # Transform signed inequalities to weighted literals. lhs≥d.
    clauses=[];occ=[[] for _ in range(n)];remaining=[];d=[]
    for i,(a,b) in enumerate(rows):
        terms=[(abs(w),j,int(w>0)) for j,w in enumerate(a) if w]
        terms.sort(reverse=True)
        clauses.append(terms);remaining.append(sum(w for w,j,v in terms));d.append(b-sum(w for w in a if w<0))
        for w,j,v in terms:occ[j].append((i,w,v))
    assignment=[-1]*n;trail=[];prop_count=0
    def assign(j,v,Q):
        if assignment[j]>=0:return assignment[j]==v
        assignment[j]=v;trail.append(j)
        for i,w,x in occ[j]:
            if x!=v:remaining[i]-=w;Q.append(i)
        return True
    def undo(t):
        while len(trail)>t:
            j=trail.pop()
            for i,w,x in occ[j]:
                if assignment[j]!=x:remaining[i]+=w
            assignment[j]=-1
    def force(Q):
        nonlocal prop_count
        while Q:
            i=Q.popleft();sl=remaining[i]-d[i]
            if sl<0:return False
            for w,j,v in clauses[i]:
                if w<=sl:break
                if assignment[j]<0:
                    assert assign(j,v,Q);prop_count+=1
        return True
    op=gzip.open if str(filename).endswith('.gz') else open
    with op(filename,'rt') as f:
        branches=leaves=0
        def parse(valid):
            nonlocal branches,leaves
            ln=next(f).strip()
            if ln=='X':
                assert not valid,("invalid conflict leaf",case[-1],branches)
                leaves+=1;return
            assert valid,("unrecorded deterministic contradiction",case[-1],branches)
            j,first=map(int,ln.split());assert 0<=j<n and first in (0,1) and assignment[j]<0
            branches+=1;t=len(trail)
            for v in (first,1-first):
                Q=deque();assert assign(j,v,Q);parse(force(Q));undo(t)
        parse(force(deque(range(len(rows)))))
        assert f.read().strip()=='' and leaves==branches+1
    return n,len(rows),branches,leaves,prop_count
