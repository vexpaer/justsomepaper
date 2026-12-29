from fractions import Fraction as F
from itertools import combinations,product
from random import Random
def moments(S,a,d,k):
 rows=[sum(i//d==x for i in S) for x in range(a)]
 cols=[sum(i%d==y for i in S) for y in range(d)]
 return F(sum(x*x for x in cols),a*k),F(sum(x*x for x in rows),d*k)
def balanced(k,d):
 m,s=divmod(k,d); return d*m*m+(2*m+1)*s,m*d*d+s*s
checks=0
# Algebraic rectangle guarantee, all dimensions up to 24 and all integer ranks.
for a in range(2,25):
 for d in range(2,25):
  for k in range(1,a*d+1):
   for dim in (a,d):
    m,s=divmod(k,dim);C,R=balanced(k,dim)
    assert k**3-C*R==m*s*(dim-s)*((m-1)*dim+2*s)>=0
    checks+=1
# Exhaustive small binary diagrams: Ferrers row alignment and both balancing operations.
for a,d in [(2,2),(2,3),(2,4),(2,5),(2,6),(3,3),(3,4),(4,4)]:
 N=a*d
 for k in range(1,N+1):
  Cmin,Rmax=balanced(k,d);Rmin,Cmax=balanced(k,a)
  for S in combinations(range(N),k):
   q,p=moments(S,a,d,k)
   rows=sorted([sum(i//d==x for i in S) for x in range(a)],reverse=True)
   ferrers=tuple(i*d+j for i,r in enumerate(rows) for j in range(r))
   qq,pp=moments(ferrers,a,d,k);assert qq>=q and pp==p
   cols=[sum(i%d==j for i in S) for j in range(d)]
   cursor=0;T=[]
   for j,c in enumerate(cols):
    T.extend(((cursor+i)%a)*d+j for i in range(c));cursor+=c
   assert len(set(T))==k
   q2,p2=moments(T,a,d,k);assert q2==q and p2==F(Rmin,d*k)
   cursor=0;T=[]
   for i,r in enumerate(rows):
    T.extend(i*d+(cursor+j)%d for j in range(r));cursor+=r
   assert len(set(T))==k
   q2,p2=moments(T,a,d,k);assert q2==F(Cmin,a*k) and p2==p
   checks+=3
# Exact qubit--qudit chord and simplified intervals, sampling full product slice.
for d in range(2,81):
 for k in range(1,2*d+1):
  lo,hi=max(0,k-d),k//2
  ql,qh=F(1,2)+F(lo,k),F(1,2)+F(hi,k)
  f=lambda t:F((k-t)**2+t*t,d*k)
  chord=lambda q:f(lo) if lo==hi else f(lo)+(f(hi)-f(lo))*(q-ql)/(qh-ql)
  for t in range(lo,hi+1):
   q=F(1,2)+F(t,k)
   assert f(hi)<=f(t)<=chord(q)
   checks+=1
  for i in range(101):
   q=F(i,100)
   if not q:continue
   p=F(k,2*d)/q
   if p>1:continue
   ok=ql<=q<=qh and p<=chord(q)
   if ok:assert p>=f(hi)
   if k<=d:assert ok==(F(1,2)<=q<=(F(1) if k%2==0 else F(k,k+1)))
   checks+=1
print('EXACT CHECKS PASSED:',checks)
