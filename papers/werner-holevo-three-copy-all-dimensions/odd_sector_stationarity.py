"""Exact swap-sector stationarity inequalities at an odd extremizing plane."""
from fractions import Fraction as Q
from collections import Counter
from math import factorial,prod
from types import SimpleNamespace
from polyblocks_fast import P,A,B,IX,mul,index,cyc
from verify_fast_odd import weighted_match
C=mul(B,mul(A,B))
def product_coeff(word,u):
 a=[1]
 for i in word:
  b,c=u[i]
  if not any((b,c)):return [0]*(len(word)+1)
  q=[0]*(len(a)+1)
  for j,v in enumerate(a):q[j]+=b*v;q[j+1]+=c*v
  a=q
 return a
def sector_columns(n,y=Q(0),verify=False):
 assert n%2
 m=n//2;p,q=y.numerator,y.denominator;t=p+2*q
 c=[t**cyc(g)*p**(3-cyc(g)) for g in P]
 a=Q(2**(n-1)*q**m,t**m)
 key,hist,tags,orb=index(n,False)
 results={}
 for nm,D in [('AC',C),('BC',B)]:
  u=[];v=[]
  for g in P:
   E=c[IX[g]];S=c[IX[mul(g,D)]]
   W=c[IX[mul(g,A)]]
   T=c[IX[mul(mul(g,A),D)]]
   u.append((E+S,E-S))
   v.append((E-W+S-T,E-W-S+T))
  U=[[0]*len(tags)for _ in range(n+1)]
  V=[[0]*len(tags)for _ in range(n+1)]
  for word in hist:
   nj=orb[sum(key[i]for i in word)]
   k=factorial(n)//prod(factorial(z)for z in Counter(word).values())
   for j,z in enumerate(product_coeff(word,u)):U[j][nj]+=k*z
   for j,z in enumerate(product_coeff(word,v)):V[j][nj]+=k*z
  results[nm]=U,V
 x,y0=results['AC'];p0,q0=results['BC']
 cols={}
 for j in range(n+1):
  cols[f'ac-{j}']=[u-a*v for u,v in zip(y0[j],x[j])]
 for j in range(0,n+1,2):
  cols[f'bc-{j}']=[u-a*v for u,v in zip(q0[j],p0[j])]
  z=[u-2*v for u,v in zip(q0[j],y0[j])]
  cols[f'even-{j}']=z;cols[f'even-neg-{j}']=[-x for x in z]
 if verify:
  w=weighted_match(SimpleNamespace(n=n,labels=tags),y)
  for nm,h in cols.items():
   assert not sum(a*b for a,b in zip(w,h,strict=True)),(n,y,nm)
 return cols
if __name__=='__main__':
 import sys
 for n in map(int,sys.argv[1:]):
  for y in (Q(0),Q(1,4),Q(2,3)):
   if n>13 and y>Q(1,4):continue
   c=sector_columns(n,y,True)
   print(n,y,len(c),'rays, all paired benchmark equalities exact',flush=True)
