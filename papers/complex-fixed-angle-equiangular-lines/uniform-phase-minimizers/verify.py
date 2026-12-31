#!/usr/bin/env python3
"""Exact rational identity checks (supporting audit, not the asymptotic proof)."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from collections import deque
rng=Random(613031)
counts=[0,0,0,0]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def verify(n):
 edges=list(combinations(range(n),2));N=len(edges)
 def D(x):
  y=[0]*n
  for (i,j),u in zip(edges,x):y[i]+=u;y[j]-=u
  return y
 def Dt(y):return [y[i]-y[j] for i,j in edges]
 def A(x):
  y=[0]*n
  for (i,j),u in zip(edges,x):y[i]+=u;y[j]+=u
  return y
 def M(x):
  y=A(x);return [2*u-Q(y[i]+y[j],n)for (i,j),u in zip(edges,x)]
 def h(f):return dot(f,M(f))
 def P(x):return [u-Q(v,n)for u,v in zip(x,Dt(D(x)))]
 def obj(r,c):return h([c*u*u-1 for u in r])
 rr=[rng.randrange(-9,10)for _ in edges];r=P(rr)
 if not dot(r,r):return
 c=Q(N,dot(r,r));assert not any(D(r));counts[0]+=1
 f=[c*u*u-1 for u in r];g=M(f);assert sum(f)==sum(g)==0;counts[0]+=2
 E=rng.randrange(N);u=[Q(int(i==E))for i in range(N)];q=P(u)
 assert q[E]==Q(n-2,n) and dot(q,q)==q[E] and not any(D(q));counts[0]+=3
 v=[-2*r[E]*z/q[E]for z in q];rp=[a+b for a,b in zip(r,v)]
 assert rp[E]==-r[E] and not any(D(rp)) and dot(rp,rp)==dot(r,r);counts[1]+=3
 assert sum(v[j]**2 for j in range(N)if j!=E)==8*r[E]**2/Q(n-2);counts[1]+=1
 df=[c*(a*a-b*b)for a,b in zip(rp,r)]
 assert df[E]==0 and sum(df)==0 and obj(rp,c)-obj(r,c)==2*dot(g,df)+h(df);counts[1]+=3
 assert 2*dot(g,df)==4*c*sum(g[j]*r[j]*v[j] for j in range(N)if j!=E)+2*c*sum(g[j]*v[j]**2 for j in range(N)if j!=E);counts[1]+=1
 # tangent projection, exactly accounting for normalization
 w=[qj-r[E]*rj/dot(r,r)for qj,rj in zip(q,r)]
 assert not any(D(w)) and dot(r,w)==0 and dot([a-b for a,b in zip(w,u)],[a-b for a,b in zip(w,u)])==Q(2,n)+r[E]**2/dot(r,r);counts[2]+=3
 # polynomial expansion certifies Hessian formula for arbitrary direction
 ff=[2*c*a*b for a,b in zip(r,w)];gg=[c*b*b for b in w]
 coeff=[h(f),2*dot(g,ff),2*dot(g,gg)+h(ff),2*dot(M(ff),gg),h(gg)]
 for t in [-2,-1,1,2]:
  assert obj([a+t*b for a,b in zip(r,w)],c)==sum(z*t**i for i,z in enumerate(coeff));counts[2]+=1
 assert 2*coeff[2]==4*c*sum(g[j]*w[j]**2 for j in range(N))+8*c*c*h([r[j]*w[j]for j in range(N)]);counts[2]+=1
 # M inverse identity on mean-zero space
 ag=A(g);assert sum(ag)==0
 assert [g[j]/2+Q(ag[a]+ag[b],2*(n+2))for j,(a,b)in enumerate(edges)]==f;counts[2]+=1
def diam(n):
 # cyclic-delete near balanced tournament, plus random flips which still meet min-degree threshold
 m=n+1;g=[set() for _ in range(n)]
 for i,j in combinations(range(n),2):
  if (j-i)%m<=n//2:g[i].add(j)
  else:g[j].add(i)
 for _ in range(rng.randrange(0,n//3+1)):
  i,j=rng.sample(range(n),2)
  if j in g[i]:g[i].remove(j);g[j].add(i)
  else:g[j].remove(i);g[i].add(j)
 deg=min(min(len(a),n-1-len(a))for a in g)
 if 5*deg<=2*n-1:return
 for i in range(n):
  reach={i}
  for _ in range(3):reach|=set().union(*(g[j]for j in reach))
  assert len(reach)==n;counts[3]+=1
for n in range(4,23,2):
 for _ in range(45):verify(n)
for n in range(10,103,2):
 for _ in range(50):diam(n)
print('PASS exact projection, reflection, Hessian, and diameter identities:',*counts,'total',sum(counts))
