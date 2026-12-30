#!/usr/bin/env python3
"""Independent exact checks of CRT binary parity code identities and census."""
from math import prod
from random import Random
checks=0
def ck(x):
 global checks
 assert x
 checks+=1
def parity(x): return x.bit_count()&1
# Hyperplane incidence: punctured affine hyperplane counts, for every v/u.
for r in range(2,10):
 q=1<<r
 for v in range(1,q):
  xs=[x for x in range(1,q) if parity(x&v)]
  ys=[x for x in range(1,q) if not parity(x&v)]
  ck(len(xs)==q//2 and len(ys)==q//2-1)
  for u in range(q):
   n=sum(parity(x&u) for x in xs)
   m=sum(parity(x&u) for x in ys)
   ck(n==(0 if u==0 else q//2 if u==v else q//4))
   ck(m==(0 if u in (0,v) else q//4))
# Product identity exact for codes with independent CRT factors and repeats.
rng=Random(413)
primes=[3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59]
for r in range(2,7):
 q=1<<r
 for _ in range(40):
  us=[rng.randrange(q) for p in primes]
  P=[p**rng.randrange(1,3) for p in primes]
  D=[prod(p for p,u in zip(P,us) if u==v) for v in range(q)]
  A=prod(P);Act=A//D[0]
  M=[prod(p for p,u in zip(P,us) if parity(x&u)) for x in range(q)]
  for v in range(1,q):
   ck(prod(M[x] for x in range(1,q) if parity(x&v))==(Act*D[v])**(q//4))
   ck(prod(M[x] for x in range(1,q) if not parity(x&v))==(Act//D[v])**(q//4))
# Strict product obstruction with distinct odd integers >= m-1.
for m in range(4,4002,2):
 A=m*m-1
 for r in range(3,9):
  n=(1<<r)//2
  ck(prod(m-1+2*i for i in range(n))>A**(n//2))
  ck(A*A==((m-1)*(m+1))**2)
  ck(prod(m-1+2*i for i in range(3))==A*(m+3))
# Exact factorization of twin dimensions via m-1,m+1.
limit=100000
spf=list(range(limit+2))
for p in range(2,limit+2):
 if spf[p]==p:
  for j in range(p*p,limit+2,p):
   if spf[j]==j: spf[j]=p
def powers(n):
 out=[]
 while n>1:
  p=spf[n];u=1
  while n%p==0:n//=p;u*=p
  out.append(u)
 return out
cnt=0;c7=0;surv=0;maxk=0;examples=[]
for m in range(4,limit+1,2):
 A=m*m-1;fac=powers(m-1)+powers(m+1)
 ck(prod(fac)==A)
 k=len(fac);maxk=max(maxk,k);cnt+=1
 if k<7:continue
 c7+=1
 if max(fac)**2*(m+3)<=A:
  surv+=1
  if len(examples)<8:examples.append((m,fac))
print('checks',checks)
print('twins',cnt,'k>=7',c7,'rank3 necessary survivors',surv,'maximum k',maxk,'first survivors',examples)
# Independent complete enumeration of rank-three type assignments for k=7 or 8,
# reduced modulo GL(3,2) by sending the first two distinct types to 1,2 and
# first subsequent type outside their span to 4. Exactly 30 permutations.
from itertools import permutations, combinations
assign=[]
for pp in permutations(range(3,8)):
 seq=(1,2)+pp
 if next(u for u in seq[2:] if u not in (1,2,3))==4:
  assign.append(seq)
ck(len(assign)==30)
def feasible3(fac,m):
 # 7 required nonempty classes, at most one extra factor in one class or inactive.
 configs=[fac] if len(fac)==7 else []
 if len(fac)==8:
  configs += [fac[:i]+fac[i+1:] for i in range(8)]
  configs += [[fac[i]*fac[j]]+[p for k,p in enumerate(fac) if k not in (i,j)] for i,j in combinations(range(8),2)]
 for groups in configs:
  # Full class bound with inactive product.
  A=m*m-1; inactive=A//prod(groups)
  if any((inactive*p)**2*(m+3)>A for p in groups):continue
  for zz in assign:
   weights=[prod(p for p,u in zip(groups,zz) if parity(x&u)) for x in range(1,8)]
   ck(len(set(weights))==7)
   if min(weights)>=m-1:return groups,zz,weights
 return None
surv2=[];hist={}
for m in range(4,limit+1,2):
 A=m*m-1;fac=powers(m-1)+powers(m+1)
 if len(fac)<7 or max(fac)**2*(m+3)>A:continue
 ck(len(fac)<=8)
 z=feasible3(fac,m)
 if z:surv2.append((m,fac,z));hist[len(fac)]=hist.get(len(fac),0)+1
print('full assignment check count',checks)
print('full rank3 necessary survivors',len(surv2),hist,'first',surv2[:3])
