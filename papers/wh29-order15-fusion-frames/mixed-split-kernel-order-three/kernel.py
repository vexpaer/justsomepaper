from math import gcd, isqrt
from functools import reduce,lru_cache
from collections import Counter
@lru_cache(None)
def factor(n):
 out=[];p=2
 while p*p<=n:
  if n%p==0:
   P=1
   while n%p==0:n//=p;P*=p
   out.append((p,P))
  p=3 if p==2 else p+2
 if n>1:out.append((n,n))
 return tuple(out)
def val(n,p):
 e=0
 while n%p==0:e+=1;n//=p
 return e
def order(p,P):return P*(P//p)**2*(p*p-1) # p^(3e-2)*(p²−1)
def eig_bound(X,rp,q):
 if q not in rp:return (X+q-1)//q
 P=rp[q]
 return (X+isqrt((q-1)**2*P*P//q))//q
counts=Counter();dims={k:set() for k in ['old','new','gcd','q3only','q5or7','proper']};extra=[];checks=0; primes=Counter();maxN=(0,None)
for m in range(4,20001,2):
 d=m*m-1;f=factor(m-1)+factor(m+1)
 for mask in range(1,(1<<len(f))-1):
  X=1;xf={}
  for i,(p,P) in enumerate(f):
   if mask>>i&1:X*=P;xf[p]=P
  if not m+3<=X<3*(m-1):continue
  Y=d//X; assert X*Y==d
  R=(m*m+X+Y-1)//(X+Y)
  cond=all((((X+s)//2)+((X+s)//2)%2)*(X+Y)<2*m*m for s in [-1,1])
  if not cond:continue
  counts['ker2']+=1
  assert 3*(X//3)**2<m*m+3 and len(xf)>=2
  old=(X+2)*(X+Y)<3*m*m and all(X*(X//P+p-1)*(X+Y)<p*(X//P)*m*m for p,P in xf.items())
  new=R>(X+2)//3 and all(p*R>X and p*(p*R-X)**2>(p-1)**2*P*P for p,P in xf.items())
  assert not old or new
  G=reduce(gcd,(order(p,P) for p,P in xf.items()))
  N=2
  allowed=[]
  for q,Q in factor(G):
   if q==2:continue
   if R>eig_bound(X,xf,q):continue
   primes[q]+=1;allowed.append(q)
   # cyclic Sylow and injectivity each prime-power factor. For q equal to underlying local prime bound by maximal q-power order, <=P (unipotent lift); use gcd only, safe.
   N*=Q
   checks+=1
  assert G%N==0 and (not new or N==2)
  assert not any(q!=3 for q in allowed)
  if 3 in xf:
   P=xf[3]; assert X//P>=5
   assert 4*(5*X+24*P)<45*X  # order nine, 1/sqrt(3) < 3/5
   assert 4*(5*X+15+6*P)<30*X # order six
  else:
   assert 4*(X+8)<9*X and 4*(X+5)<6*X
  assert (N==2)==(R>eig_bound(X,xf,3))
  checks+=4
  if N>maxN[0]:maxN=(N,(m,X,Y,xf,allowed))
  for k,yes in [('old',old),('new',new),('gcd',N==2),('q3only',allowed==[3]),('q5or7',any(q!=3 for q in allowed))]:
   if yes:counts[k]+=1;dims[k].add(m)
  if N==2 and not old:extra.append((m,X,Y,R,G))
  checks+=5
print('counts',dict(counts),'dims',{k:len(v) for k,v in dims.items()},'new over old',len(dims['gcd']-dims['old']))
assert counts['ker2']==4819 and counts['gcd']==2589 and len(dims['gcd'])==1977 and counts['q3only']==2230 and counts['old']==2584
print('allowed prime counts',primes,'max N',maxN,'first new',extra[:8], 'checks',checks)
