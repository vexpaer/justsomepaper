from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import permutations,product
from math import comb,prod
from adaptive_center import calc,forest_bound
def bern_bound(P,degs):
 vari=len(degs)
 ans=[]
 for K in product(*(range(d+1)for d in degs)):
  ans.append(sum(w*prod(F(comb(k,i),comb(d,i)) for k,i,d in zip(K,I,degs)) for I,w in P.items()if all(k>=i for k,i in zip(K,I))))
 return max(ans),min(ans)
def spectral(N,m,delta,L=None,covcap=False):
 lo=max(F(0),m-delta);hi=min(F(N),m+delta)
 assert 3*lo<=N<=3*hi
 # intersect high eigenvalue interval with valid spectral cap
 lower=max(F(N,3),L or F(N,3))
 assert lower<=hi
 Fmin=lower**2+(N-lower)**2/2
 # convex max of square or cube on bounded simplex via greedy allocation 
 R=N-3*lo; lam=[]
 for j in range(3):
  v=min(R,hi-lo);lam.append(lo+v);R-=v
 Fmax=sum(t*t for t in lam)
 if covcap:
  assert m==F(N,3)
  Fmax=min(Fmax,F(N*N,3)+F(3,2)*delta**2)
 return lo,hi,Fmin,Fmax,lam
def uncolored(N,m,delta,A,L=None,covcap=False):
 d=F(N,2)-1;q=(N-m)/4;beta=m/2-1;r0=F(N,3)-1;r=q+beta+delta/4
 lo,hi,Fmin,Fmax,lam=spectral(N,m,delta,L,covcap)
 T=d**3-(N-4)+F(3*N,2)-3+min(max((hi/8-F(3,4))*Fmax,(hi/8-F(3,4))*Fmin),sum(t**3 for t in lam)/8-3*Fmin/4)
 u=Counter()
 for k,w in A.items():
  n,E=k
  if not any(t for _,_,t in E):u[n,tuple(sorted(Counter((a,b)for a,b,t in E).values()))]+=w
 P={(i-3,):u[2,(i,)]for i in range(3,8)}
 c,_=bern_bound(P,(4,))
 assert c<0
 o=u[0,()]+c*(N*(F(N,4)-1)+Fmin/4)**2/(N*d)
 g=u[3,(3,3)];b=-u[3,(3,4)];assert b>0 and g>=0
 a=min(F(1),2*g/(3*b))
 o+=N*r*r*(g*a*a-b*a*a*a)
 P=Counter()
 for (n,shape),w in u.items():
  if n!=3 or len(shape)!=3:continue
  for key in permutations(shape):P[tuple(i-1 for i in key)]+=w/6
 tr,_=bern_bound(P,(3,3,3));assert tr>=0 and T>=0
 # fourth core: spectral trace C^4, every mirrored extra factor <=1
 T4=d**4+(N-4)+sum((t/2-1)**4 for t in lam)
 o+=tr*T+N*(15*r*r*d+5*r**3)+11*min(N*r*d*d,T4)
 return o,c,tr
