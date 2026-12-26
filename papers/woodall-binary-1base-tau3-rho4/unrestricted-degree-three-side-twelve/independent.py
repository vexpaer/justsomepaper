"""Independent shore certificates for the supplied R416 fixtures.
Only fixture generation and claimed move implementation are imported.
Cut construction, all swap invariants, and result verification are independent.
"""
import itertools
from collections import Counter
import verify_r416_delta3_unrestricted_12 as m
counts=Counter()
def subsets(a):
 for j in range(1,len(a)+1):
  yield from itertools.combinations(a,j)
def cut_family(s):
 # Enumerate all nonempty deleted rectangles from every column's neighbors,
 # not just maximal bicliques. Every corresponding shore is directly checked.
 H=set((i,j) for i in range(s.p) for j in range(s.q))
 # Need unweighted deletion pattern: M covers every deleted edge.
 for i,j in itertools.product(range(s.p),range(s.q)):
  if not any(i in A and j in B for A,B in s.M):H.discard((i,j))
 N=[{i for i in range(s.p) if (i,j) in H} for j in range(s.q)]
 AA={frozenset(a) for n in N for a in subsets(sorted(n))}
 C={frozenset(i for i,(u,v) in enumerate(s.edges) if u==x) for x in range(s.n_s)}
 C|={frozenset(i for i,(u,v) in enumerate(s.edges) if v==y) for y in range(s.n_t)}
 for A in AA:
  for B0 in subsets([j for j in range(s.q) if A<=N[j]]):
   B=frozenset(B0)
   X={i for i,c in enumerate(s.s_cl) if c not in A}
   Y={i for i,c in enumerate(s.t_cl) if c in B}
   assert all(v not in Y or u in X for u,v in s.edges)
   C.add(frozenset(i for i,(u,v) in enumerate(s.edges) if u in X and v not in Y))
 return C
base=m.UnrestrictedDelta3Solver.solve
def repair(s,c):
 C=cut_family(s); counts['direct_shores']+=len(C)
 # Check every swap offered in the initial coloring, before choosing any.
 c=list(c); psi,bad,n=s.compute_psi(c)
 for j,red in bad:
  priority=len(s.M[j][0])!=2 or not any(k==red and len(s.M[i][0])!=2 for i,k in bad)
  for blue,k in enumerate(n[j]):
   if k<2 or blue==red:continue
   U=set();blockers=[]
   for e in s.cut_edges[j]:
    if c[e]!=blue:continue
    F=s.build_swap(c,j,red,blue,e)
    assert len(F)==len(set(F)) and not U.intersection(F)
    U.update(F)
    cp=c[:]
    for i in F:
     assert c[i] in (red,blue);cp[i]=red+blue-c[i]
    assert all(len({cp[i] for i in s.inc_s[u]})==s.tau for u in range(s.n_s))
    assert all(len({cp[i] for i in s.inc_t[v]})==s.tau for v in range(s.n_t))
    assert red in {cp[i] for i in s.cut_edges[j]} and blue in {cp[i] for i in s.cut_edges[j]}
    new={(i,col) for i,D in enumerate(s.cut_edges) for col in range(s.tau) if not any(cp[t]==col for t in D)}-set(bad)
    if priority:
     assert all(col!=red for i,col in new)
    B={i for i,col in new if col==blue};blockers.append(B)
    for x,y in itertools.combinations(B,2):
     assert s.M[x][0]&s.M[y][0] and s.M[x][1]&s.M[y][1]
    counts['candidate_swaps']+=1
   if all(blockers):
    for X,Y in itertools.combinations(blockers,2):
     assert X.isdisjoint(Y)
     for x,y in itertools.product(X,Y):
      A0,B0=s.M[j];A1,B1=s.M[x];A2,B2=s.M[y]
      assert A0&A1&A2 and B0&B1&B2
    if len(s.M[j][0]) in (1,3):assert all(len(B)==1 for B in blockers)
    else:assert any(len(B)==1 and len(s.M[next(iter(B))][0]) in (1,3) for B in blockers)
 f,steps,pivots=base(s,c)
 for d in C:
  assert {f[i] for i in d} == set(range(s.tau))
 counts['packings']+=1;counts['dijoins']+=s.tau;counts['steps']+=steps
 return f,steps,pivots
m.UnrestrictedDelta3Solver.solve=repair
for seed in (1026,416,20261226):
 m.SEED=seed;m.run_all()
print('INDEPENDENT PASS',dict(counts))

# Exhaustive labelled 4x4 graphs with degree at most three.
# Independent closure by row subsets, exact overlap clique search.
tested=0;maxcl=0
for n in range(1<<16):
 R=tuple(n>>(4*i)&15 for i in range(4))
 if 15 in R or any(all((r>>j)&1 for r in R) for j in range(4)):continue
 C=set()
 for A in range(1,16):
  B=15
  for i in range(4):
   if A>>i&1:B &= R[i]
  if not B:continue
  a=sum(1<<i for i,r in enumerate(R) if r&B==B)
  C.add((a,B))
 C=list(C);tested+=1
 def rec(chosen,rest):
  global maxcl
  maxcl=max(maxcl,len(chosen));assert len(chosen)<=4
  for k,(A,B) in enumerate(rest):
   rec(chosen+[(A,B)],[(a,b) for a,b in rest[k+1:] if A&a and B&b])
 rec([],C)
print('INDEPENDENT exhaustive Δ≤3 4x4:',tested,'graphs; max clique',maxcl,'PASS')
