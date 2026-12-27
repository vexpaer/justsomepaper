from itertools import product
from random import Random
from fractions import Fraction as Q
from collections import Counter
from math import comb
rng=Random(7263)
def dot(a,b,d):return sum(x*y for x,y in zip(a,b,strict=True))%d
def mul(A,v,d):return tuple(dot(row,v,d) for row in A)
def rank(A,d):
 A=[list(x) for x in A]
 r=0
 if not A:return 0
 for col in range(len(A[0])):
  j=next((j for j in range(r,len(A)) if A[j][col]%d),None)
  if j is None:continue
  A[r],A[j]=A[j],A[r]
  c=pow(A[r][col],-1,d);A[r]=[c*x%d for x in A[r]]
  for j in range(r+1,len(A)):
   c=A[j][col];A[j]=[(a-c*b)%d for a,b in zip(A[j],A[r],strict=True)]
  r+=1
  if r==len(A):break
 return r
def value(count,d):
 assert all(count[p]==count[1] for p in range(1,d)), count
 return count[0]-count[1]
def audit(U,B,d,lam,zero_diagonal=True):
 n,r=len(U),len(B)
 assert rank(U,d)==rank(B,d)==r
 A=[mul(U,mul(B,x,d),d) for x in U]
 if zero_diagonal:assert all(A[i][i]==0 for i in range(n))
 coeff=Counter()
 for x in product(range(d),repeat=n):
  h=sum(bool(a or b) for a,b in zip(x,mul(A,x,d),strict=True))
  coeff[dot(lam,x,d)]+=(-1)**h*(d-1)**(n-h)
 raw=Q(value(coeff,d),d**n)
 coeff=Counter();mm=Counter();nn=Counter()
 pts=list(product(range(d),repeat=r))
 ep=[tuple(i for i,x in enumerate(mul(U,p,d)) if (lam[i]+x)%d) for p in pts]
 for q in pts:
  z=tuple(i for i,x in enumerate(mul(U,mul(B,q,d),d)) if not x)
  mm[z]+=1
  for p,e in zip(pts,ep,strict=True):
   if z==e:coeff[-dot(p,q,d)%d]+=(-1)**(n-len(z));nn[z]+=1
 assert Q(value(coeff,d),d**r)==raw>=0
 assert len(mm)<=1+sum(comb(n,k) for k in range(r))
 val=Q(0)
 for Z in mm:
  W=[i for i in range(n) if i not in Z]
  a=rank([U[i] for i in Z],d);b=rank([U[i] for i in W],d)
  assert nn[Z]<=d**(2*r-a-b) and a+b>=r
  if Z!=tuple(range(n)) and b<r:val+=Q(d**r,d**(a+b))
 assert raw<=min(Q(2*(d-1),d)**r,len(mm),2-Q(1,d**r)+val)
 if r==2 and zero_diagonal:
  nd=len({tuple(x*pow(next(x for x in v if x),-1,d)%d for x in v) for v in U if any(v)})
  if nd==2:assert raw<=(2-Q(1,d))**2
  else:assert raw<=2-Q(1,d**2)
 return raw
def run():
 count=0
 for d in (2,3,5,7):
  for r in (2,3,4):
   if r==3 and d==2:continue
   if r==4 and d>=7:continue
   if r==2:B=[[0,1],[1,0]]
   if r==3:B=[[0,1,0],[1,0,0],[0,0,1]]
   if r==4:B=[[0,1,0,0],[1,0,0,0],[0,0,0,1],[0,0,1,0]]
   iso=[u for u in product(range(d),repeat=r) if not dot(u,mul(B,u,d),d)]
   for i in range(18 if r==2 else 10):
    while True:
     n=r+rng.randrange(3)
     U=[rng.choice(iso) for _ in range(n)]
     if rank(U,d)==r:break
    for lam in (tuple([0]*n),tuple(rng.randrange(d) for _ in range(n))):
     audit(U,B,d,lam);count+=1
 for d in (2,3,5,7):
  for a,b in ((2,2),(2,4),(4,2)):
   if d>=5 and a+b>4:continue
   U=[(1,0)]*a+[(0,1)]*b
   assert audit(U,[(1,0),(0,1)],d,(0,)*(a+b),False)==Q(2*(d-1),d)**2
   count+=1
  for a in (2,3,4,5):
   for b in range(d):
    if d==7 and a>4:continue
    raw=audit([(1,)]*a,[(1,)],d,(b,)*a,False)
    if b==0:assert raw in (0,Q(2*(d-1),d)) and bool(raw)==(a%2==0)
    count+=1
 print(count,'exact prime-field raw vs charge Fourier eigenvalues and bounds')
if __name__=='__main__':run()

def extension_audit():
 from functools import lru_cache
 from operator import xor
 count=0
 for d,poly in ((4,0b111),(8,0b1011)):
  @lru_cache(None)
  def times(a,b):
   out=0
   while b:
    if b&1:out^=a
    a<<=1
    if a&d:a^=poly
    b>>=1
   return out
  def plus(xs):
   v=0
   for x in xs:v^=x
   return v
  def prod(a,b):return plus(times(x,y) for x,y in zip(a,b,strict=True))
  def mv(A,b):return tuple(prod(x,b) for x in A)
  def trace(a):
   s=0
   for i in range(d.bit_length()-1):s^=a;a=times(a,a)
   assert s in (0,1)
   return s
  for U,B in (
    ([(1,0),(0,1),(1,1),(1,2)],[(0,1),(1,0)]),
    ([(1,0),(2,0),(0,1),(0,1)],[(1,0),(0,2)]),
    ([(1,0),(2,0),(0,1),(1,1)],[(1,2),(2,0)]),
    ([(1,0),(0,0),(0,1),(1,3)],[(1,0),(0,1)])
  ):
   A=[mv(U,mv(B,x)) for x in U]; n=len(U);r=2
   pts=list(product(range(d),repeat=r))
   for lam in ((0,0,0,0),(0,1,0,0),(0,1,2,3),(3,0,0,0)):
    s=0
    for x in product(range(d),repeat=n):
     h=sum(bool(a or b) for a,b in zip(x,mv(A,x),strict=True))
     s+=(-1)**(h+trace(prod(lam,x)))*(d-1)**(n-h)
    val=Q(s,d**n)
    s=0
    for q in pts:
     z=mv(U,mv(B,q))
     for p in pts:
      b=mv(U,p)
      if all(bool(a)!=bool(xor(x,y)) for a,x,y in zip(z,b,lam,strict=True)):
       s+=(-1)**(sum(map(bool,z))+trace(prod(p,q)))
    assert val==Q(s,d**r)>=0
    assert val<=Q(2*(d-1),d)**r
    if U==[(1,0),(2,0),(0,1),(0,1)]:assert (val==Q(2*(d-1),d)**r)==(lam==(0,0,0,0))
    count+=1
 print(count,'exact GF(4)/GF(8) trace-character checks')
if __name__=='__main__':extension_audit()
