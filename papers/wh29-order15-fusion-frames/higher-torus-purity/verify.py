from fractions import Fraction as F
from math import isqrt

def prime(n):
 return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def cases(p,a,l,b,s):
 P,B,N=p**a,l**b,p**s
 eps=1 if B%N==1 else -1
 assert B%N==eps%N
 m=(B-eps)//N;m0=m+eps
 for typ in ('parabolic','split','nonsplit'):
  if typ=='parabolic': sz=(p,)+(2*p,)*((p-1)//2)+(0,)*((p-1)//2)
  elif typ=='split': sz=(2*p-1,)+(p-1,)*(p-1)
  else: sz=(1,)+(p+1,)*(p-1)
  for spike in range(-1,p):
   d=[min(x*p**(a-2),m0 if i==spike else m) for i,x in enumerate(sz)]
   yield typ,spike,sz,d
def cert(p,a,l,b,s,sz,d):
 P,B=p**a,l**b
 Q=F(P+B,P*B+1); R=F(P*B+p*p,p*p*(P*B+1))
 if sum(d)==0 or Q*sum(d)<1:return ('rank',0)
 inds=[i for i in range(p) if d[i]]
 if sum(sz[i] for i in inds)*R<1:return ('cells',0)
 # convex combinations, exact rational; no numerical inference
 for t in range(1,100):
  n=F(t,100); weights=[n/F(d[i])+(1-n)/F(sz[i]) for i in inds]
  if 1/sum(1/w for w in weights)>n*Q+(1-n)*R:return ('mixed',t)
 return ('open',0)
if __name__=='__main__':
 for p in (3,5,7,11,13):
  L=[];l=3
  while len(L)<3:
   if l!=p and prime(l) and (l*l-1)%(p*p)==0:L.append(l)
   l+=2
  for l in L:
   s=0;t=l*l-1
   while t%p==0:s+=1;t//=p
   for a in (2,3):
    cc=[(typ,z,cert(p,a,l,1,s,sz,d)) for typ,z,sz,d in cases(p,a,l,1,s)]
    print(p,a,l,s,'excluded',sum(x[2][0]!='open' for x in cc),'/',len(cc),'mixed',[(x[0],x[1],x[2][1]) for x in cc if x[2][0]=='mixed'],'open',[(x[0],x[1]) for x in cc if x[2][0]=='open'])

 from collections import Counter
 total=Counter()
 for p in (3,5,7,11,13):
  nonsquare=next(g for g in range(1,p) if pow(g,(p-1)//2,p)==p-1)
  for typ,fn,expected in (
   ('parabolic',lambda x,y:x*x,sorted((p,)+(2*p,)*((p-1)//2)+(0,)*((p-1)//2))),
   ('split',lambda x,y:x*y,sorted((2*p-1,)+(p-1,)*(p-1))),
   ('nonsplit',lambda x,y:x*x-nonsquare*y*y,sorted((1,)+(p+1,)*(p-1)))):
   actual=[0]*p
   for x in range(p):
    for y in range(p):actual[fn(x,y)%p]+=1
   assert sorted(actual)==expected
   print('direct phase fibres',p,typ,'PASS')
  L=[];l=3
  while len(L)<3:
   if l!=p and prime(l) and (l*l-1)%(p*p)==0:L.append(l)
   l+=2
  for l in L:
   s=0;v=l*l-1
   while v%p==0:s+=1;v//=p
   for a in (2,3):
    for _,_,sz,d in cases(p,a,l,1,s):total[cert(p,a,l,1,s,sz,d)[0]]+=1
 assert total==Counter(rank=756,mixed=2,open=34)
 print('TOTAL',sorted(total.items()),sum(total.values()))
 for p,a,l,t,expected in [(3,2,17,20,F(1,5610)),(7,2,293,3,F(9763,601360900))]:
  P,B,N=p**a,l,p*p
  sz=(2*p-1,)+(p-1,)*(p-1)
  eps=1 if B%N==1 else -1
  dd=((B-eps)//N,)*p;n=F(t,100)
  lhs=1/sum(1/(n/F(d)+(1-n)/F(r)) for r,d in zip(sz,dd))
  rhs=n*F(P+B,P*B+1)+(1-n)*F(P*B+p*p,p*p*(P*B+1))
  assert lhs-rhs==expected>0
  print('endpoint certificate',P*B,lhs-rhs)
 print('ALL EXACT CHECKS PASSED')
