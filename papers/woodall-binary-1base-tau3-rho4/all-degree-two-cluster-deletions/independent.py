"""Independent direct-shore and exact color-clause audit; no Kempe implementation."""
from itertools import combinations
from collections import Counter
from functools import lru_cache
import random
from verify_r412_delta2_complete import graphs # component census only, not proof or coloring
rng=random.Random(20141226)

def direct_cuts(ns,nt,A):
    # For each source shore, choose any subset of sinks whose full in-neighborhood lies there.
    N=[sum(1<<u for u in range(ns) if (u,v) in A) for v in range(nt)]
    D=set()
    for X in range(1<<ns):
        eligible=sum(1<<v for v,n in enumerate(N) if n&~X==0)
        Y=eligible
        while True:
            if (X or Y) and (X!=(1<<ns)-1 or Y!=(1<<nt)-1):
                D.add(frozenset(e for e in A if X>>e[0]&1 and not Y>>e[1]&1))
            if not Y:break
            Y=(Y-1)&eligible
    return D

def minimal(D):
    R=[]
    for C in sorted(D,key=len):
        if not any(B<=C for B in R):R.append(C)
    return set(R)

def reduced(p,q,H):
    P={(i,j) for i in range(p) for j in range(q)}-H
    stars={frozenset((i,j) for i,j in P if i==a) for a in range(p)}
    stars|={frozenset((i,j) for i,j in P if j==b) for b in range(q)}
    cuts=set()
    # direct definition by every pair of nonempty deleted rectangles, not maximal biclique routine
    for a in range(1,1<<p):
        for b in range(1,1<<q):
            if all((i,j) in H for i in range(p) if a>>i&1 for j in range(q) if b>>j&1):
                cuts.add(frozenset((i,j) for i,j in P if not a>>i&1 and not b>>j&1))
    return minimal(stars|cuts)

def solve(cuts,k):
    # Independent exact CSP: each cut must see every color.
    # Branch on smallest unmet (cut,color) constraint, enforce singleton.
    N=max((max(c,default=-1) for c in cuts),default=-1)+1
    vals=[-1]*N
    inc=[[] for _ in range(N)]
    for i,C in enumerate(cuts):
        for j in C: inc[j].append(i)
    nodes=0
    def rec():
        nonlocal nodes
        nodes+=1
        best=None
        for C in cuts:
            got={vals[i] for i in C if vals[i]>=0}
            un=[i for i in C if vals[i]<0]
            for z in range(k):
                if z not in got:
                    if not un:return False
                    if best is None or len(un)<len(best[0]): best=(un,z)
        if best is None:return True
        un,z=best
        for i in sorted(un,key=lambda j:-len(inc[j])):
            vals[i]=z
            if rec():return True
            vals[i]=-1
        return False
    assert rec()
    for C in cuts:assert set(range(k)) <= {vals[i] for i in C}
    return nodes

labelled=0
for p in range(1,5):
 for q in range(1,5):
  A={(i,j) for i in range(p) for j in range(q)}
  P=sorted(A)
  for m in range(1<<(p*q)):
   H={P[i] for i in range(p*q) if m>>i&1}
   if any(sum(x==i for x,y in H)>2 for i in range(p)) or any(sum(y==j for x,y in H)>2 for j in range(q)): continue
   assert minimal(direct_cuts(p,q,A-H))==reduced(p,q,H)
   labelled+=1
print('Labeled complement cut reduction against direct shores:',labelled,'PASS')

# Independently verify all actual directed cuts under weight packings. A single
# vertex split per side keeps complete shore enumeration tractable.
checks=Counter();total_nodes=0
for p in (3,4):
 for q in range(p,2*p+2):
  for H in graphs(p,q):
   if sum(all((i,j) not in H for j in range(q)) for i in range(p))>1:continue
   if sum(all((i,j) not in H for i in range(p)) for j in range(q))>1:continue
   checks['templates']+=1
   for mode in (0,1):
    S=list(range(p))+([rng.randrange(p)] if mode else [])
    T=list(range(q))+([rng.randrange(q)] if mode else [])
    A={(i,j) for i,a in enumerate(S) for j,b in enumerate(T) if (a,b) not in H}
    D=minimal(direct_cuts(len(S),len(T),A))
    for trial in range(3):
     w={e:rng.randrange(3) for e in A}
     tau=min(sum(w[e] for e in C) for C in D)
     if tau<2:continue
     E=[e for e in sorted(A) for _ in range(w[e])]
     clauses=[frozenset(i for i,e in enumerate(E) if e in C) for C in D]
     # Test at least equality for all cases, even if tau >3; k bounded by 2*small side.
     total_nodes+=solve(clauses,tau)
     checks['packings']+=1;checks['dijoins']+=tau
print('Complete direct-shore exact CSP:',dict(checks),'nodes',total_nodes,'PASS')
