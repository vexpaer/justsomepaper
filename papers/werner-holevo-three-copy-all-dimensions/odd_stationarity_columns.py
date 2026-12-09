"""Conditional three-bundle stationarity inequalities; exact orbit contractions."""
from fractions import Fraction as Q
from collections import Counter
from math import factorial,prod
from types import SimpleNamespace
from polyblocks_fast import P,A,B,IX,mul,index,cyc
from verify_fast_odd import weighted_match
C=mul(B,mul(A,B))
def columns(n,y=Q(0)):
 assert n%2
 m=n//2;p,q=y.numerator,y.denominator;t=p+2*q
 c=[t**cyc(g)*p**(3-cyc(g)) for g in P]
 s=lambda g,k:c[IX[mul(g,k)]]
 f=[v-s(g,A) for g,v in zip(P,c)]
 h=[v-s(g,A)-s(g,C)+s(g,mul(A,C)) for g,v in zip(P,c)]
 a=Q(2**(n-1)*q**m,t**m)
 u=Q(2**(n+1)*q**(m+1),t**(m+1))
 key,hist,tags,orb=index(n,False)
 lo=[Q(0)]*len(tags);hi=lo.copy()
 for word in hist:
  k=factorial(n)//prod(factorial(s) for s in Counter(word).values())
  j=orb[sum(key[i] for i in word)]
  x=prod(f[i] for i in word); z=prod(h[i] for i in word);w=prod(c[i] for i in word)
  lo[j]+=k*(z-a*x)
  hi[j]+=k*((a+u)*x-a*u*w-z)
 return lo,hi
if __name__=='__main__':
 for n in (3,5,11,13,15,17):
  tags=index(n,False)[2]
  for y in [Q(0),Q(1,4),Q(2,3)]:
   if n>=15 and y==Q(2,3):continue
   cs=columns(n,y);w=weighted_match(SimpleNamespace(n=n,labels=tags),y)
   assert all(sum(a*b for a,b in zip(c,w,strict=True))==0 for c in cs),(n,y)
   print(n,y,[sum(x!=0 for x in c) for c in cs],flush=True)
