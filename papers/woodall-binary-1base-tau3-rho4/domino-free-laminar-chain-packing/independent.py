"""Independent shore certificates for the supplied R414 fixtures.
Only fixture generation and claimed move implementation are imported.
Cut construction, all swap invariants, and result verification are independent.
"""
import itertools
from collections import Counter
import verify_r414_laminar_chain_packing as m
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
 E=(1<<len(s.edges))-1
 Sm=[sum(1<<i for i,(u,v) in enumerate(s.edges) if s.s_cl[u]==a) for a in range(s.p)]
 Tm=[sum(1<<i for i,(u,v) in enumerate(s.edges) if s.t_cl[v]==b) for b in range(s.q)]
 C={sum(1<<i for i,(u,v) in enumerate(s.edges) if u==x) for x in range(s.n_s)}
 C|={sum(1<<i for i,(u,v) in enumerate(s.edges) if v==y) for y in range(s.n_t)}
 for A in AA:
  AM=sum(Sm[i] for i in A)
  for B0 in subsets([j for j in range(s.q) if A<=N[j]]):
   BM=sum(Tm[j] for j in B0)
   assert not AM & BM
   C.add(E & ~(AM|BM))

 return C
base=m.UnimodalKempeSolver.repair
def repair(s,c):
 C=cut_family(s); counts['direct_shores']+=len(C)
 for i in range(len(s.M)):
  for j in range(len(s.M)):
   if s.M[i][0]<s.M[j][0]:assert s.rank[i]<s.rank[j]
 assert max(s.rank,default=0)<=4
 # Check every swap offered in the initial coloring, before choosing any.
 c=list(c); psi,bad,n=s.compute_psi(c)
 for j,red in bad:
  for blue,k in enumerate(n[j]):
   if k<2 or blue==red:continue
   U=set()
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
    # Every maximal cut newly lacking red would refute Lemma no-red.
    for D in s.cut_edges:
     assert red not in {c[i] for i in D} or red in {cp[i] for i in D}
    counts['candidate_swaps']+=1
 f,steps=base(s,c)
 cm=[sum(1<<i for i,c in enumerate(f) if c==k) for k in range(s.tau)]
 for d in C:
  assert all(d & z for z in cm)
 counts['packings']+=1;counts['dijoins']+=s.tau;counts['steps']+=steps
 return f,steps
m.UnimodalKempeSolver.repair=repair
for seed in (1026,413,20261226):
 m.SEED=seed;m.suite_3_end_to_end_packings();m.suite_4_adversarial_forced_bad()

print('INDEPENDENT PASS',dict(counts))

# Independently compare induced H7 detection and maximal-biclique chains
# exhaustively on labelled 4x4 matrices (all 65,536 graphs).
from itertools import combinations
T=list(combinations(range(4),3))
def induced_h7(R):
 for I in T:
  for J in T:
   Js=sum(1<<j for j in J)
   masks=[R[i]&Js for i in I]
   if sorted(x.bit_count() for x in masks)==[2,2,3] and len(set(masks))==3:return True
 return False
def incomparable(R):
 C=set()
 for mask in range(1,16):
  B=15
  for i,r in enumerate(R):
   if mask>>i&1:B &= r
  if not B:continue
  A=sum(1<<i for i,r in enumerate(R) if r&B==B)
  C.add((A,B))
 for (A,B),(a,b) in combinations(C,2):
  if A&a and B&b and (A&a)!=A and (A&a)!=a:return True
 return False
for n in range(1<<16):
 R=tuple(n>>(4*i)&15 for i in range(4))
 assert induced_h7(R)==incomparable(R),R
print('65,536 labelled 4x4 exact H7-chain equivalences PASS')
