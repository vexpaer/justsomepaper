from verify import F,events,desc,quotient,moments,pair_bound,triple_bound
from itertools import combinations,permutations
from pathlib import Path
import numpy as np
data=[list(map(int,x.split())) for x in Path('certs.txt').read_text().splitlines()]
S,nr,no,nt=data[0];options=[tuple(x) for x in data[1:1+no]];triples=[tuple(x) for x in data[1+no:1+no+nt]]
coords=list(combinations(range(5),2))
def canonical(e):
 A=quotient(e)
 return min(tuple(A[p[i]][p[j]] for i,j in coords) for p in permutations(range(5)))
graphs={}
for e in triples:graphs.setdefault(canonical(e),e)
def prob_pair(i,j,P,den,n):
 a,b=events[i];x,y=events[j];s=sorted({a,b,x,y})
 if len(s)==3:l,g=s[1]-s[0],s[2]-s[1];k=0
 else:
  A,B,E,J=s
  if b<x or y<a:l,g=B-A,J-E;k=E-B
  elif (a,b)==(A,J) or (x,y)==(A,J):l,g=B-A+J-E,E-B;k=0
  else:
   c,d,e=B-A,E-B,J-E
   return F(int(np.sum(P[c]*P[d]*P[e])),n*den**(c+d+e))
 return F(int(np.diag(P[l])@P[k]@np.diag(P[g])),n*den**(l+k+g))
basis=[(3,0,0),(0,3,0),(0,0,3)];rot=[(1,2,2),(-2,2,-1),(2,1,-2)]
r2=[tuple(x[k] for k in (1,2,0)) for x in rot]
samples=[basis*3,basis+rot+r2,basis+rot+r2+[(x,-y,z) for x,y,z in rot]]
npairs=ntrip=0
for v in samples:
 U=np.array(v,dtype=np.int64);n=len(v);den=81*(n//3-1)
 assert np.all(U.T@U==3*n*np.eye(3,dtype=np.int64))
 A=(U@U.T)**2;np.fill_diagonal(A,0);assert np.all(A.sum(axis=1)==den)
 assert n*den**7<2**63
 P=[np.eye(n,dtype=np.int64)]
 for _ in range(7):P.append(P[-1]@A)
 q,vlo,amin=moments(n);mu={l:F(int(np.trace(P[l])),n*den**l) for l in range(2,8)}
 assert all(mu[l]>=vlo[l] for l in mu)
 vals={}
 for i,j,t,l,g in options:
  if (i,j) not in vals:vals[i,j]=prob_pair(i,j,P,den,n)
  p,c=pair_bound(t,l,g,q,vlo,amin);ub=sum(v*mu[k] for k,v in p.items())+c
  assert vals[i,j]<=ub,(n,i,j,t,l,g,vals[i,j],ub);npairs+=1
 ids=np.indices((n,)*5,dtype=np.int64).reshape(5,-1)
 for g,e in graphs.items():
  z=np.ones(ids.shape[1],dtype=np.int64)
  for (i,j),w in zip(coords,g):
   if w:z*=A[ids[i],ids[j]]**w
  prob=F(int(z.sum()),n*den**7);lo=triple_bound(n,q,mu,desc(e))
  assert prob>=lo,(n,g,prob,lo);ntrip+=1
 print('exact frame',n,'pairs',len(vals),'graph types',len(graphs))
print('independent pair bound checks',npairs,'triple graph homomorphism sums',ntrip)
