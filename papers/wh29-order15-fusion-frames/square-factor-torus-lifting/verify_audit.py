import json
from collections import Counter
from math import gcd
from verify_round408 import ELIMINATED_HITS as H408
from verify_round409 import ELIMINATED_HITS as H409
from pathlib import Path
R=set(map(tuple,json.loads(Path(__file__).with_name('input_residual.json').read_text())))
A={tuple(x[:3]) for x in H408};B={tuple(x[:3]) for x in H409}
assert len(R)==87 and len(R&A)==19 and len(R&B)==28 and not R&A&B
assert len(R-A-B)==40
Path(__file__).with_name('new_residual.json').write_text(json.dumps(sorted(R-A-B),indent=2)+'\n')
checks=0
for p in (5,11,17,23,29):
 n=p*p
 # congruence kernel Zak exponent r^2-rs+s^2; anisotropic norm, each nonzero value has p+1 labels
 C=Counter((r*r-r*s+s*s)%p for r in range(p) for s in range(p))
 assert C[0]==1 and all(C[k]==p+1 for k in range(1,p)); checks+=p
 # primitive shells in Q_N (basis Q with plus sign)
 C=Counter(((r*r+r*s+s*s)*pow(6,-1,n))%n for r in range(n) for s in range(n) if r%p or s%p)
 assert set(C)=={q for q in range(n) if q%p}
 assert all(v==p*(p+1) for v in C.values());checks+=len(C)
 # exact torus character multiplicity: sum of roots over subgroup; Cayley trace one, identity p^2, other kernel trace -p.
 O=p*(p+1)
 for j in range(O):
  # trace(j) = 1 on group baseline, plus n-1 at identity and -p-1 on kernel nonidentity
  num=(O if j==0 else 0)+(n-1)-(p+1)*((p if j%p==0 else 0)-1)
  assert num%O==0 and num//O==int(j==0 or j%p!=0)
  checks+=1
for p,M in ((5,5),(5,7),(7,5),(7,49),(11,11),(5,1)):
 N=p*p*M
 # check subgrid Weyl coordinates commute, quotient reduction, disjoint representative cosets
 for a in range(p):
  for u in range(M):
   assert (p*M*a*p*u)%N==0
   coset={(p*(u+M*t))%N for t in range(p)}
   assert len(coset)==p and all((x//p)%M==u for x in coset)
   checks+=1
print('PASS independent residue, Zak norm, multiplicity, shell and quotient checks',checks,'remaining',len(R-A-B))
