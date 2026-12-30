"""Independent finite verifier: no heuristic search and no floating point."""
import json
from pathlib import Path
N=0
def check(x):
 global N
 assert x;N+=1
def reached(n,arcs):
 adj=[[] for _ in range(n)]
 for u,v in arcs:adj[u].append(v)
 seen={0};q=[0]
 for u in q:
  for v in adj[u]:
   if v not in seen:seen.add(v);q.append(v)
 return len(seen)
cert=json.loads(Path(__file__).with_name('quotient-certificates.json').read_text())
for c in cert:
 n=c['n'];arcs=c['arcs'];packs=c['packs'];k=len(packs)
 indeg=[0]*n;outdeg=[0]*n
 for u,v in arcs:
  check(0<=u<n and 0<=v<n and u!=v)
  indeg[v]+=1;outdeg[u]+=1
 check(all((i==0) != (o==0) for i,o in zip(indeg,outdeg))) # bipartite directed
 check(min(i+o for i,o in zip(indeg,outdeg))==k) # singleton or complementary sink cut upper
 selected=set()
 for F in packs:
  check(F and len(F)==len(set(F)))
  for j in F:
   check(0<=j<len(arcs) and j not in selected); selected.add(j)
  both=arcs+[[arcs[j][1],arcs[j][0]] for j in F]
  check(reached(n,both)==n);check(reached(n,[(v,u) for u,v in both])==n)
 check(len(selected)==len(arcs))
 print(c['source'],n,len(arcs),'tau=nu=',k)
print('certificates',len(cert),'checks',N)
