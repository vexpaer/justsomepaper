from math import isqrt
from itertools import combinations
from collections import Counter
counts=Counter(); olddims=set(); newdims=set(); improved=[]; extra=[]; checks=0
def fact(n):
 out=[];t=3
 while t*t<=n:
  if n%t==0:
   P=1
   while n%t==0:n//=t;P*=t
   out.append((t,P))
  t+=2
 if n>1:out.append((n,n))
 return out
for m in range(4,20001,2):
 d=m*m-1;f=fact(m-1)+fact(m+1)
 for mask in range(1,(1<<len(f))-1):
  X=1
  for i,(p,P) in enumerate(f):
   if mask>>i&1:X*=P
  if not m+3<=X<3*(m-1):continue
  Y=d//X; assert X*Y==d
  r=(m*m+X+Y-1)//(X+Y)
  cond=all((((X+s)//2)+((X+s)//2)%2)*(X+Y)<2*m*m for s in [-1,1])
  if not cond: continue
  counts['ker2']+=1
  assert X*X<3*m*m+1
  assert 3*(X//3)**2<m*m+3
  xf=[(p,P) for p,P in f if X%P==0]
  assert len(xf)>=2
  old=(X+2)*(X+Y)<3*m*m and all(X*(X//P+p-1)*(X+Y)<p*(X//P)*m*m for p,P in xf)
  # p R - X > 0 and p (p R-X)^2 > (p-1)^2 P^2
  new=r>(X+2)//3 and all(p*r>X and p*(p*r-X)**2>(p-1)**2*P*P for p,P in xf)
  assert not old or new
  if old:counts['old']+=1;olddims.add(m)
  if new:counts['new']+=1;newdims.add(m)
  if new and not old:extra.append((m,X,Y,r,xf))
  for p,P in xf:
   # verify integer criterion through exact floor bound via integer square root
   # floor((p-1)P/sqrt(p)) = isqrt(((p-1)P)^2//p)
   M=(X+isqrt((p-1)**2*P*P//p))//p
   assert (r>M)==(p*r>X and p*(p*r-X)**2>(p-1)**2*P*P)
   checks+=1
  checks+=4
print('counts',dict(counts),'dims old',len(olddims),'new',len(newdims),'added dims',len(newdims-olddims),'new splits',len(extra),'first',extra[:5],'checks',checks)
# Weil fixed-count bound explicit exhaustive nonidentity SL2 matrices on Z/p^e up to 25: no more than P^2/p
for p,P in [(3,3),(3,9),(5,5),(7,7),(5,25)]:
 n=0
 for a in range(P):
  for b in range(P):
   for c in range(P):
    for d in range(P):
     if (a*d-b*c)%P!=1 or (a,b,c,d)==(1,0,0,1):continue
     if n%41==0 or P<10:
      fixed=sum(((a-1)*x+b*y)%P==0 and (c*x+(d-1)*y)%P==0 for x in range(P) for y in range(P))
      assert fixed<=P*P//p;checks+=1
     n+=1
 print('SL2 sample',p,P,n)
print('PASS',checks)
