from math import gcd,isqrt
from functools import lru_cache
from fractions import Fraction as F
from itertools import product
B=10**15
# pi bounds (Machin arctan alternating)
def at(q,n):return sum((F((-1)**j,(2*j+1)*q**(2*j+1)) for j in range(n)),F(0))
PL=3141592653589793; PU=PL+1
assert F(PL,B)<16*at(5,30)-4*at(239,31)<16*at(5,31)-4*at(239,30)<F(PU,B)
def ceil(n,d):return -(-n//d)
# all trig output interval in units 1/B. Reduce angle to [0,pi/2].
@lru_cache(None)
def cosrat(j,m):
 j%=m
 if 2*j>m:j=m-j
 s=1
 if 4*j>m:j,m,s=m-2*j,2*m,-1
 l=(2*PL*j)//m;u=ceil(2*PU*j,m)
 lo=hi=B; tl=tu=B
 for i in range(1,13):
  d=B*B*(2*i-1)*(2*i)
  tl=tl*l*l//d;tu=ceil(tu*u*u,d)
  if i%2:lo-=tu;hi-=tl
  else:lo+=tl;hi+=tu
 # remainder following even partial has size <= next term
 lo-=ceil(tu*u*u,B*B*25*26)
 return (lo,hi) if s==1 else (-hi,-lo)
def cos(j,m,n=1):return cosrat(n*j,m)
def sin(j,m,n=1):return cosrat(m-4*n*j,4*m)
def f(j,m,k):
 # numerator times 100; all interval endpoints exact
 if k==0: terms=[(100,cos(j,m,3)),(31,cos(j,m,9)),(15,cos(j,m,15)),(-24,cos(j,m,6)),(9,cos(j,m))]; c=-31*B
 else: terms=[(100,cosrat(9*j- m,3*m)),(26,cos(j,m,9)),(-2,cos(j,m,15)),(-2,cos(j,m,6)),(-2,cos(j,m)),(8,sin(j,m,15)),(-8,sin(j,m,6)),(8,sin(j,m))];c=13*B
 lo=c+sum(a*(l if a>=0 else u) for a,(l,u) in terms);hi=c+sum(a*(u if a>=0 else l) for a,(l,u) in terms)
 return 0 if lo<=0<=hi else min(abs(lo),abs(hi)),max(abs(lo),abs(hi))
@lru_cache(None)
def grid(M,k):
 l=u=0
 for j in range(M):
  a,b=f(j,M,k);l+=a;u+=b
 return F(l,100*B),F(u,100*B)
for k in (0,1):
 lo,hi=grid(100000,k)
 # Lipschitz 10 => error <= 5 pi / M
 bound=hi/100000+F(5*PU,B*100000)
 print("mean",k,float(lo/100000),float(bound),"threshold",float(1/bound**2),flush=True)
 assert bound<F(595,1000)
 # more precise threshold beyond 2.83?
 assert bound*bound*F(283,100)<1
@lru_cache(None)
def factors(n):
 out={};p=2
 while p*p<=n:
  while n%p==0:out[p]=out.get(p,0)+1;n//=p
  p+=1
 if n>1:out[n]=out.get(n,0)+1
 return out
def chi(n):return 1 if n%3==1 else -1
def divs(n):
 d=[1]
 for p,e in factors(n).items():d=[v*p**j for v in d for j in range(e+1)]
 return sorted(d)
def coeff(A,b):
 c=F(A*chi(b))
 for p in factors(A//b):c*=1-F(chi(p),p)
 assert c.denominator==1
 return int(c)
@lru_cache(None)
def total(A,k):
 lo=hi=F(0)
 for b in divs(A):
  c=coeff(A,b);l,u=grid(A//b,k)
  lo+=c*(l if c>=0 else u);hi+=c*(u if c>=0 else l)
 return lo,hi
def cert(A,Q):
 for k in (0,1):
  _,u=total(A,k)
  z=F(1) if k==0 else F(17,100)
  delta= -chi(A) if k==0 else F(17,100)*chi(A)
  if (u-z)**2>=(A*Q+1)*(A+delta)**2:return False
 return True
# census safe strict reduction range A<4Q-5 and A<=10Q/3
eligible=certs=0;new=[];under=0
for A in range(5,818,2):
 if min(factors(A))<5:continue
 for Q in range(7,A,2):
  if A*Q>200000 or A>=4*Q-5 or 3*A>10*Q:continue
  fq=factors(Q)
  if len(fq)!=1 or next(iter(fq))<=max(factors(A)):continue
  eligible+=1
  if cert(A,Q):
   certs+=1
   if F(A,Q)>F(2623433,1000000):new.append((A*Q,A,Q))
print("eligible",eligible,"certs",certs,"beyond C6",len(new),"smallest",sorted(new)[:5],"max ratio",max(new,key=lambda x:F(x[1],x[2])),flush=True)
# direct quadratic histogram and product completion including singular u=5 mod 7
checks=0
for A in (5,7,11,13,25,35,49,55):
 inv6=pow(6,-1,A);inv2=pow(2,-1,A);inv3=pow(3,-1,A)
 def q(x,y):return -inv6*(x*x-x*y+y*y)%A
 hist=[0]*A
 for x,y in product(range(A),repeat=2):hist[q(x,y)]+=1
 assert hist==[sum(coeff(A,b) for b in divs(A) if t%b==0) for t in range(A)]
 for u,v in ((1,5),(1,inv3),(1,-2),(5,2),(-1,-5),(2,7)):
  if gcd(u+v,A)>1:continue
  wfac=pow(u+v,-1,A)
  for x,y in product(range(A),repeat=2):
   # S = (1,-2;2,-1)/3, b0 = (uI -3S)w/(u+v)
   bx=((u-1)*x+2*y)*wfac;by=(-2*x+(u+1)*y)*wfac
   for tx,ty in ((0,0),(1,0),(0,1),(x,y)):
    j=tx+bx;k=ty+by
    lhs=u*q(x-j,y-k)+v*q(j,k)+inv2*(y*j-x*k)
    rhs=(u+v)*q(tx,ty)+(u*v-3)*wfac*q(x,y)
    assert (lhs-rhs)%A==0,(A,u,v,x,y,j,k)
    checks+=1
print("exact histograms 8; completion checks",checks,"PASS")
