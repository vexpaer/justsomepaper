from collections import defaultdict
from itertools import product
from fractions import Fraction as F
def add(*xs):
 d=defaultdict(F)
 for x in xs:
  for w,v in x.items(): d[w]+=v
 return {w:v for w,v in d.items() if v}
def neg(x):return {k:-v for k,v in x.items()}
def scale(x,c):return {k:v*c for k,v in x.items()}
def mul(x,y):
 d=defaultdict(F)
 for a,u in x.items():
  for b,v in y.items():d[a+b]+=u*v
 return {w:v for w,v in d.items() if v}
def pw(x,n):
 d={():F(1)}
 for _ in range(n):d=mul(d,x)
 return d
def cyc(x):
 d=defaultdict(F)
 for w,v in x.items():
  z=min(w[i:]+w[:i] for i in range(len(w))) if w else ()
  d[z]+=v
 return {w:v for w,v in d.items() if v}
def adj(x):return {w[::-1]:v for w,v in x.items()}
a,b,c=[{(i,):F(1)} for i in range(3)]
d=neg(add(a,b));s=add(a,b,c);p=add(pw(a,2),pw(b,2))
def heron(a,b,c):
 xs=[a,b,c]
 return add(*(mul(pw(x,2),pw(y,2)) for i,x in enumerate(xs) for j,y in enumerate(xs) if i!=j),*(neg(pw(x,4)) for x in xs))
qraw=add(scale(add(mul(p,c),mul(d,p)),2),neg(add(*(mul(pw(d,j),pw(c,3-j)) for j in range(4)))))
q=scale(add(qraw,adj(qraw)),F(1,2))
cm=add(mul(a,b),neg(mul(b,a)));c2=mul(adj(cm),cm)
check=cyc(add(heron(a,b,c),neg(mul(s,q)),neg(c2)))
assert not check,check
print('exact cyclic quartic factorization: zero; quotient terms:',len(q),'cyclic classes checked:',len(set(cyc(heron(a,b,c)))|set(cyc(mul(s,q)))|set(cyc(c2))))
kappa=F(39,98)*295*43*50; mu=F(1)
def ev(p,xyz):
 z=F(0)
 for w,v in p.items():
  for j in w:v*=xyz[j]
  z+=v
 return z
X=(0,34,69,60,55,30);Y=(0,-34,-68,-59,-50,-25);Z=(34,0,-1,-5,-10,-30)
w1=add(scale(s,mu),scale(q,-kappa))
n=0; ok=0
for xyz in product(X,Y,Z):
 ss=sum(xyz);h=ev(heron(a,b,c),xyz); ww=ev(w1,xyz)
 assert kappa*h+ww*ss==mu*ss**2
 if ss==0:
  assert h==0;ok+=1
 n+=1
print('scalar interpolation first jet checks:',n,'allowed:',ok)
# independent exact incidence rank and zero-sum matching cycle
def rank(A):
 A=[list(map(F,r)) for r in A]; p=0
 for j in range(len(A[0])):
  k=next((k for k in range(p,len(A)) if A[k][j]),None)
  if k is None:continue
  A[p],A[k]=A[k],A[p]; v=A[p][j]; A[p]=[x/v for x in A[p]]
  for k in range(p+1,len(A)):
   v=A[k][j]
   if v:A[k]=[x-v*y for x,y in zip(A[k],A[p])]
  p+=1
  if p==len(A):break
 return p
rows=[]
for i,j,k in product(range(6),repeat=3):
 if X[i]+Y[j]+Z[k]==0:
  rows.append([int(l in (i,6+j,12+k)) for l in range(18)])
assert rank(rows)==12
print('incidence rank:',rank(rows))
# verify generic prescribed k cycle rank and all allowed combinatorics
for k in range(2,26):
 m=3*k;P=100*k;alpha=[1,P,P**2]; beta=[P**3,P**4,1+P+P**2-P**3-P**4]
 aa=[alpha[i//k] for i in range(m)];bb=[beta[i//k] for i in range(m)]
 yy=[0]
 for i in range(m-1):yy.append(yy[-1]+bb[i]-aa[i])
 xx=[a-y for a,y in zip(aa,yy)];zz=[-x for x in alpha+beta]
 # repeated label but one correction per distinct value; also X/Y distinct within each list
 assert len(set(xx))==len(set(yy))==m
 A=[]
 for i,j in product(range(m),repeat=2):
  if -(xx[i]+yy[j]) in zz:
   kk=zz.index(-(xx[i]+yy[j]))
   assert j==i or j==(i+1)%m
   A.append([int(l in (i,m+j,2*m+kk)) for l in range(2*m+6)])
 assert len(A)==2*m and rank(A)==2*m
print('generic cycle rank checked k=2..25')
