#!/usr/bin/env python3
"""Exact supporting identities for the path-reflection and quadratic-profile expansion."""
from fractions import Fraction as Q
from itertools import combinations
from random import Random
rng=Random(20261231)
counts=[0,0,0]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def solve(A,b):
 A=[list(row)+[z]for row,z in zip(A,b)];n=len(b)
 for k in range(n):
  j=next(i for i in range(k,n)if A[i][k]);A[k],A[j]=A[j],A[k]
  v=A[k][k];A[k]=[x/v for x in A[k]]
  for j in range(n):
   if j==k:continue
   v=A[j][k]
   if v:A[j]=[x-v*y for x,y in zip(A[j],A[k])]
 return [row[-1]for row in A]
def obj(f,M):return dot(f,M(f))
def setup(n):
 edges=list(combinations(range(n),2));N=len(edges)
 def D(x):
  y=[Q(0)]*n
  for (i,j),u in zip(edges,x):y[i]+=u;y[j]-=u
  return y
 def Dt(y):return [y[i]-y[j]for i,j in edges]
 def A(x):
  y=[Q(0)]*n
  for (i,j),u in zip(edges,x):y[i]+=u;y[j]+=u
  return y
 def M(x):
  a=A(x);return [2*z-(a[i]+a[j])/n for z,(i,j)in zip(x,edges)]
 def P(x):return [u-v/n for u,v in zip(x,Dt(D(x)))]
 def Pe(x):
  avg=sum(x)/N;return [z-avg for z in x]
 def Minv(y):
  assert sum(y)==0
  a=A(y);assert sum(a)==0
  return [z/2+(a[i]+a[j])/(2*(n+2))for z,(i,j)in zip(y,edges)]
 return edges,N,D,Dt,A,M,P,Pe,Minv
def refl(n):
 edges,N,D,Dt,A,M,P,Pe,Minv=setup(n)
 r=P([Q(rng.randrange(-12,13))for _ in edges])
 if dot(r,r)==0:return
 c=Q(N)/dot(r,r);f=[c*x*x-1 for x in r];g=M(f)
 # random simple path, any orientation. Exact projection reflection on its coordinate span.
 path=rng.sample(range(n),rng.randrange(2,5))
 ids=[edges.index(tuple(sorted((u,v))))for u,v in zip(path,path[1:])]
 basis=[P([Q(int(j==i))for j in range(N)])for i in ids]
 K=[[p[i]for p in basis]for i in ids]
 y=solve(K,[r[i]for i in ids])
 z=[-2*sum(p[j]*a for p,a in zip(basis,y))for j in range(N)]
 rp=[x+y for x,y in zip(r,z)];assert not any(D(rp)) and dot(rp,rp)==dot(r,r);counts[0]+=2
 assert all(rp[i]==-r[i] for i in ids);counts[0]+=len(ids)
 s=[Q(0)]*N
 for i,a in zip(ids,y):s[i]=a
 eta=D(s);zz=Dt(eta)
 assert all(z[j]==2*zz[j]/n for j in range(N)if j not in ids);counts[0]+=N-len(ids)
 assert sum(z[j]**2 for j in range(N)if j not in ids)==4*(n*dot(eta,eta)-sum(zz[j]**2 for j in ids))/(n*n);counts[0]+=1
 df=[c*(a*a-b*b)for a,b in zip(rp,r)]
 assert sum(df)==0 and all(df[i]==0 for i in ids);counts[0]+=1+len(ids)
 h=lambda v:obj(v,M)
 full=h([a+b for a,b in zip(f,df)])-h(f)
 assert full==2*dot(g,df)+h(df);counts[0]+=1
 assert 2*dot(g,df)==4*c*sum(g[j]*r[j]*z[j]for j in range(N)if j not in ids)+2*c*sum(g[j]*z[j]**2 for j in range(N)if j not in ids);counts[0]+=1
def lin(n):
 edges,N,D,Dt,A,M,P,Pe,Minv=setup(n)
 # cyclic-delete near-regular signs and random reversal permutation
 perm=rng.sample(range(n),n);s=[Q(1 if 0<(perm[j]-perm[i])%(n+1)<=n//2 else -1)for i,j in edges]
 d=D(s);assert all(abs(a)==1 for a in d);counts[1]+=n
 def Ds(x):return D([a*b for a,b in zip(s,x)])
 def Ct(v):return Pe([a*b for a,b in zip(s,Dt(v))])
 def C(x):return Ds(Pe(x))
 cols=[C(Minv(Ct([Q(int(j==i))for j in range(n)])))for i in range(n)]
 G=[[cols[j][i]+Q(1,n)for j in range(n)]for i in range(n)]
 lam=solve(G,d);assert sum(lam)==0;counts[1]+=1
 y=[-a for a in Minv(Ct(lam))]
 assert sum(y)==0 and Ds(y)==[-a for a in d];counts[1]+=1+n
 assert obj(y,M)==dot(d,lam);counts[1]+=1
 # Use arbitrary w in ker Ds, including nonzero mean, exact cross term formula.
 w=[a*b for a,b in zip(s,P([Q(rng.randrange(-3,4),n*n)for _ in edges]))]
 assert Ds(w)==[Q(0)]*n;counts[1]+=n
 assert dot(M(y),w)==sum(w)/N*dot(d,lam);counts[1]+=1
 e=[a+b for a,b in zip(y,w)]
 assert obj(e,M)==obj(y,M)+2*sum(w)/N*dot(d,lam)+obj(w,M);counts[1]+=1
 # Exact quartic decomposition (no normalized sphere needed for this identity).
 e2=[x*x for x in e];f=[2*x+z for x,z in zip(e,e2)]
 assert obj(f,M)==4*obj(e,M)+4*dot(M(e),e2)+obj(e2,M);counts[2]+=1
 # M^{-1} identity on mean-zero.
 assert Minv(M(y))==y;counts[2]+=N
for n in range(4,25,2):
 for _ in range(35):refl(n)
for n in range(4,17,2):
 for _ in range(5):lin(n)
print('PASS path reflections, divergence profiles and quartic identities',*counts,'total',sum(counts))
