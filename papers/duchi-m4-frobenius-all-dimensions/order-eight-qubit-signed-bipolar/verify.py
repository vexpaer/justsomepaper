from fractions import Fraction as F
from itertools import product
from math import prod
from grouped_bounds import calc,groups,grouped_bound
from reduce_full import key
from collections import Counter

COV=[(12,F(9,5)),(13,F(29,10)),(14,F(4)),(15,F(5)),(16,F(6))]
# Each list covers [0,first] and then successive closed upper shells.
SHELLS={
 13:list(map(F,['6.4','6.6','6.65','6.7','6.75'])),
 14:list(map(F,['8.4','8.5','8.7','8.75'])),
 15:list(map(F,['10','10.1','10.3','10.35','10.4'])),
 16:list(map(F,['11.4','11.6','11.8','11.85','11.9','11.95'])),
}
HIGH={13:F(117,20),14:F(158,25),15:F(34,5),16:F(727,100)}
def fall(n,k):
 assert k>=0
 return prod(range(n-k+1,n+1)) if n>=k else 0
def target(n):return F(fall(n,8),128)
def check_groups(A,G):
 back=Counter()
 for (v,ep,supp),P in G.items():
  for ex,w in P.items():
   E=ep+tuple((a,b,0)for (a,b),m in zip(supp,ex)for _ in range(m))
   back[key(v,E)]+=w
 assert {k:w for k,w in back.items() if w}=={k:w for k,w in A.items()if any(t for _,_,t in k[1])}
def one(n,m,delta,cov=False,L=None):
 A=calc(n,m);G=groups(A);assert len(A)==106 and len(G)==62
 check_groups(A,G);b,o,e,_,_=grouped_bound(n,m,delta,A,G,L=L,covcap=cov)
 assert b==o+e and b<target(n)
 return b
def high_bound(n,a,Z):
 b=n-a
 assert 0<a<n and min(a,b)>=Z
 W=(a*b-Z*Z)/2
 assert W>=0
 S=F(0)
 for word in product(range(2),repeat=8):
  A=word.count(0);B=8-A
  if A>a or B>b:continue
  best=F(fall(a,A)*fall(b,B))
  # Greedy maximum matching in cross-edge subgraph of path.
  last=-2;k=0
  for j in range(7):
   if word[j]!=word[j+1] and j>last+1:k+=1;last=j
  for h in range(1,k+1):
   best=min(best,min(fall(a,h)*(W/a)**h,fall(b,h)*(W/b)**h)*fall(a-h,A-h)*fall(b-h,B-h))
  S+=best
 return S
def high_threshold(Z):
 f=Z.numerator//Z.denominator
 return 2*f+2*(Z-f)**2
if __name__=='__main__':
 for n,delta in COV:
  b=one(n,F(n,3),delta,cov=True)
  print('COV',n,F(n*n,3)+F(3,2)*delta**2,'upper',b,'target',target(n))
 for n,ends in SHELLS.items():
  prev=None
  for cap in ends:
   b=one(n,cap/2,cap/2,L=prev)
   print('SHELL',n,prev,cap,'upper',b,'target',target(n))
   prev=cap
 for n,Z in HIGH.items():
  a=[a for a in range(1,n)if min(a,n-a)>=Z]
  assert a
  b=max(high_bound(n,a0,Z)for a0 in a)
  assert b<target(n)
  print('HIGH',n,high_threshold(Z),'upper',b,'target',target(n))
