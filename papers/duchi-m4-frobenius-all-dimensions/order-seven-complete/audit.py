"""Independent integer homomorphism-sum checks of all retained rank-three overlaps."""
from fractions import Fraction as F
from itertools import product,permutations,combinations
from pathlib import Path
import random
data=[list(map(int,l.split())) for l in Path('certs.txt').read_text().splitlines()]
sc,nr,nt=data[0];triples=data[1:1+nt];events=[(a,b) for a in range(7) for b in range(a+2,7)]
def edge_graph(e):
 groups=[{i} for i in range(7)]
 for j in e:
  a,b=events[j];i=next(i for i,g in enumerate(groups) if a in g);k=next(i for i,g in enumerate(groups) if b in g)
  if i!=k:groups[i]|=groups[k];groups.pop(k)
 lab=[next(j for j,g in enumerate(groups) if i in g) for i in range(7)]
 assert len(groups)==4 and all(a!=b for a,b in zip(lab,lab[1:]))
 counts={}
 for a,b in zip(lab,lab[1:]):
  ab=tuple(sorted((a,b)));counts[ab]=counts.get(ab,0)+1
 return min(tuple(counts.get(tuple(sorted((p[i],p[j]))),0) for i,j in combinations(range(4),2)) for p in permutations(range(4)))
graphs=[edge_graph(e) for e in triples];unique=sorted(set(graphs));coords=list(combinations(range(4),2));print('different exact quotient multigraphs:',len(unique))
def lower(g,mu):
 es={e:w for e,w in zip(coords,g) if w}
 V=set(range(4));k=0
 while len(V)>1:
  leaf=next((i for i in V if sum(i in e for e in es)==1),None)
  if leaf is None:break
  e=next(e for e in es if leaf in e);k+=es.pop(e)-1;V.remove(leaf)
 factor=F(1,11**k)
 if len(V)==1:return factor
 deg={i:sum(i in e for e in es) for i in V}
 if set(deg.values())=={2}:
  l=len(V);M=max(es.values())
  return factor*mu[l]**M/F(11**((l-1)*(M-1)))*F(5)**(l*M-sum(es.values()))
 assert sorted(deg.values())==[2,2,3,3]
 e=next(e for e in es if es[e]==2)
 return factor*(mu[3]**2/11 if all(deg[i]==3 for i in e) else mu[3]**3)
rng=random.Random(123)
pool=[(5,0,0),(0,5,0),(0,0,5),(3,4,0),(3,0,4),(0,3,4),(4,3,0),(4,0,3),(0,4,3),(3,-4,0),(3,0,-4)]
checks=0
for case in range(8):
 v=[rng.choice(pool) for _ in range(6)];v=v+[tuple(-x for x in row) for row in v];n=len(v)
 Q=[[0 if i==j else 25+sum(x*y for x,y in zip(v[i],v[j])) for j in range(n)] for i in range(n)]
 den=250;assert all(sum(row)==den for row in Q)
 P=[[int(i==j) for j in range(n)] for i in range(n)];mu={}
 for l in range(1,5):
  P=[[sum(P[i][k]*Q[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
  if l>=3:mu[l]=F(sum(P[i][i] for i in range(n)),n*den**l)
 for g in unique:
  es=[(i,j,w) for (i,j),w in zip(coords,g) if w];tot=0
  for indices in product(range(n),repeat=4):
   z=1
   for i,j,w in es:z*=Q[indices[i]][indices[j]]**w
   tot+=z
  stat=F(tot,n*den**6)
  assert stat>=lower(g,mu),(g,stat,lower(g,mu))
  checks+=1
print('Exact rank-three homomorphism lower-bound audit',checks,'integer sums, 8 rational frames.')
