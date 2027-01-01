from itertools import product
import ast
from pathlib import Path
import json
for p,Fs in [(13,[(0,12,1,12),(3,3,10,6),(0,12,1,0)]),(19,[(0,18,1,18),(2,12,7,14),(0,18,1,0)])]:
 h=pow(2,-1,p); check=0
 for a,b,c,d in Fs:
  assert (a*d-b*c)%p==1
  ib=pow(b,-1,p)
  def u(x,y): return h*ib*(d*x*x-2*x*y+a*y*y)%p
  for m,n,x,y in product(range(p),repeat=4):
   mp=(a*m+b*n)%p; np=(c*m+d*n)%p
   assert (u(x,y+m)+h*m*n+n*y)%p==(u(x-mp,y)+h*mp*np+np*(x-mp))%p
   check+=1
 print(p,check,'exact entry-exponent identities PASS')
 # Direct finite field orbit partition and J involution
 Z=Fs[0]; T=Fs[1]; J=(0,1,1,0)
 def matmul(A,B):return ((A[0]*B[0]+A[1]*B[2])%p,(A[0]*B[1]+A[1]*B[3])%p,(A[2]*B[0]+A[3]*B[2])%p,(A[2]*B[1]+A[3]*B[3])%p)
 def mv(A,v):return ((A[0]*v[0]+A[1]*v[1])%p,(A[2]*v[0]+A[3]*v[1])%p)
 def mpow(A,k):
  ans=(1,0,0,1)
  for _ in range(k):ans=matmul(ans,A)
  return ans
 orbs=[];seen=set()
 for v in product(range(p),repeat=2):
  if v==(0,0) or v in seen:continue
  o={mv(mpow(Z,k),v) for k in range(3)};o|={((-i)%p,(-j)%p) for i,j in o}
  assert len(o)==6 and not seen.intersection(o)
  orbs.append(o);seen|=o
 inv={v:i for i,o in enumerate(orbs) for v in o}
 def action(A):
  ps=[]
  for o in orbs:
   tar={inv[mv(A,v)] for v in o}
   assert len(tar)==1
   ps.append(next(iter(tar)))
  assert sorted(ps)==list(range(len(orbs)))
  return ps
 if p==19:assert mpow(T,3)==tuple((-z)%p for z in Z)
 Tgen=action(T if p==13 else mpow(T,2));Jgen=action(J)
 used=set(); groups=[]
 for i in range(len(orbs)):
  if i in used:continue
  o={i};t=Tgen[i]
  while t!=i:o.add(t);t=Tgen[t]
  used|=o;groups.append(o)
 assert len(used)==len(orbs)
 if p==13:
  used=set(); nn=0
  for o in groups:
   if o&used:continue
   used|=o|{Jgen[x] for x in o}; nn+=1
  assert (len(orbs),nn)==(28,13); print('28 -> 13 D4 orbits PASS')
 else:
  idx={v:i for i,o in enumerate(groups) for v in o};jimg=[{idx[Jgen[v]] for v in o} for o in groups]; assert all(len(z)==1 for z in jimg)
  j=[next(iter(z)) for z in jimg]
  assert len(groups)==20 and all(len(o)==3 for o in groups) and sum(v==i for i,v in enumerate(j))==18
  print('60 -> 20 -> 19 orbits PASS; FT^3 = -FZ')
