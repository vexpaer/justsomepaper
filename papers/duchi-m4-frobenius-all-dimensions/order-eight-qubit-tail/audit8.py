"""Independent exact graph homomorphism audit (integer NumPy products, proved no overflow)."""
from fractions import Fraction as F
from itertools import permutations,combinations
from pathlib import Path
import numpy as np
data=[list(map(int,l.split())) for l in Path('certs8.txt').read_text().splitlines()]
nt=data[0][2];triples=data[1:1+nt];events=[(a,b) for a in range(8) for b in range(a+2,8)]
def graph(e):
 groups=[{i} for i in range(8)]
 for j in e:
  a,b=events[j];i=next(i for i,g in enumerate(groups) if a in g);k=next(i for i,g in enumerate(groups) if b in g)
  if i!=k:groups[i]|=groups[k];groups.pop(k)
 lab=[next(j for j,g in enumerate(groups) if i in g) for i in range(8)]
 assert len(groups)==5 and all(a!=b for a,b in zip(lab,lab[1:]))
 C={}
 for a,b in zip(lab,lab[1:]):
  ab=tuple(sorted((a,b)));C[ab]=C.get(ab,0)+1
 return min(tuple(C.get(tuple(sorted((p[i],p[j]))),0) for i,j in combinations(range(5),2)) for p in permutations(range(5)))
G=sorted(set(graph(e) for e in triples));coords=list(combinations(range(5),2))
def lower(g,mu,n,rm):
 es={e:w for e,w in zip(coords,g) if w};V=set(range(5));k=0
 while len(V)>1:
  leaf=next((i for i in V if sum(i in e for e in es)==1),None)
  if leaf is None:break
  e=next(e for e in es if leaf in e);k+=es.pop(e)-1;V.remove(leaf)
 fac=F(1,(n-1)**k);q=F(2,n-2)
 if len(V)==1:return fac
 deg={i:sum(i in e for e in es) for i in V};ds=sorted(deg.values())
 if set(ds)=={2}:
  l=len(V);M=max(es.values());return fac*mu[l]**M/F((n-1)**((l-1)*(M-1)))*q**(sum(es.values())-l*M)
 if len(V)==4:
  assert ds==[2,2,3,3]
  e=next((e for e in es if es[e]==2),None)
  return fac*(mu[3]**2 if e is None else mu[3]**2/(n-1) if all(deg[i]==3 for i in e) else mu[3]**3)
 if ds in ([2,2,2,2,4],[2,2,2,4,4],[2,2,3,3,4]):return fac*mu[3]**3
 assert ds==[2,2,2,3,3]
 p,t=[i for i in V if deg[i]==3];e=tuple(sorted((p,t)))
 if e not in es:return fac/F(n**3)
 k=next(i for i in V if i not in [p,t] and tuple(sorted((p,i))) in es and tuple(sorted((t,i))) in es)
 return fac*(rm**2*mu[4] if any(es[tuple(sorted((j,k)))]==2 for j in (p,t)) else rm*mu[4]**2)
samples=[
 [(5,0,0),(0,5,0),(0,0,5),(5,0,0)],
 [(3,4,0),(3,-4,0),(0,0,5),(5,0,0),(0,5,0)],
 [(3,0,4),(3,0,-4),(0,5,0),(0,5,0),(5,0,0),(0,0,5)]
]
checks=0
for v0 in samples:
 v=v0+[tuple(-x for x in r) for r in v0];n=len(v);den=(n-2)*25
 U=np.array(v,dtype=np.int64);M=U.T@U;assert not np.any(M-np.diag(np.diag(M)))
 lam=[F(int(z),25) for z in np.diag(M)]
 A=25+U@U.T;np.fill_diagonal(A,0);assert np.all(A.sum(axis=1)==den)
 P=np.eye(n,dtype=np.int64);mu={}
 for l in range(1,6):
  P=P@A
  if l>=3:mu[l]=F(int(np.trace(P)),n*den**l)
 rm=max(0,F(n-4-max(max(lam)-4,4-min(lam)),(n-2)**2))
 assert n**5*50**7<2**63
 ids=np.indices((n,)*5,dtype=np.int64).reshape(5,-1)
 for g in G:
  z=np.ones(ids.shape[1],dtype=np.int64)
  for (i,j),w in zip(coords,g):
   if w:z*=A[ids[i],ids[j]]**w
  stat=F(int(z.sum()),n*den**7)
  assert stat>=lower(g,mu,n,rm),(g,stat,lower(g,mu,n,rm))
  checks+=1
print('order-eight independent quotient sums:',len(G),'graphs x',len(samples),'exact frames =',checks)
