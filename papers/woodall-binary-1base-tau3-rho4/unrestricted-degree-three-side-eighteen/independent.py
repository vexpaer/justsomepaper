"""Independent shore certificates for the supplied R413 fixtures.
Only fixture generation and claimed move implementation are imported.
Cut construction, all swap invariants, and result verification are independent.
"""
import itertools
from collections import Counter
import verify_r413_delta3_unrestricted as m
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
base=m.LatticeKempeSolver.repair
def repair(s,c):
 C=cut_family(s); counts['direct_shores']+=len(C)
 # Check every swap offered in the initial coloring, before choosing any.
 c=list(c); psi,bad,n=s.compute_psi3(c)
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
    counts['candidate_swaps']+=1
 f,steps,pivots=base(s,c)
 for d in C:
  assert {f[i] for i in d} == set(range(s.tau))
 counts['packings']+=1;counts['dijoins']+=s.tau;counts['steps']+=steps
 return f,steps,pivots
m.LatticeKempeSolver.repair=repair
for seed in (1026,413,20261226):
 m.SEED=seed;m.suite_3_end_to_end_packings();m.suite_4_adversarial_forced_bad()
m.suite_2_tau3_mvee_plateau_and_pivot();m.suite_5_blowup_mvee_pivots()
print('INDEPENDENT PASS',dict(counts))
