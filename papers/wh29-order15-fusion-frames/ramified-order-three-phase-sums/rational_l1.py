"""Exact rational certificate for three extra C3 exclusions (no numerical transcendental calls)."""
from fractions import Fraction as F
from math import factorial
from round400_verify_round400 import factorize
def atan_bounds(q,n=44):
 p=F(1,q)
 a=sum((-1)**k*p**(2*k+1)/F(2*k+1) for k in range(n))
 b=a+(-1)**n*p**(2*n+1)/F(2*n+1)
 return min(a,b),max(a,b)
a,b=atan_bounds(5);c,d=atan_bounds(239)
pi_l,pi_u=16*a-4*d,16*b-4*c
assert 3<pi_l<pi_u<4
def trig(lo,hi,offset,n=24):
 low=high=F(0)
 for k in range(n):
  j=2*k+offset
  v=lo**j/factorial(j);w=hi**j/factorial(j)
  if k%2:low-=w;high-=v
  else:low+=v;high+=w
 rem=hi**(2*n+offset)/factorial(2*n+offset)
 if n%2:low-=rem
 else:high+=rem
 return low,high
def sample(N,r):
 l,u=trig(pi_l/(2*N),pi_u/(2*N),1)
 assert 0<l<=u
 a,b=trig(pi_l/(3*N),pi_u/(3*N),0) if r else (F(1),F(1))
 assert 0<a<=b
 return a/u,b/l
def coeff(X,d,fac):
 c=F(X)
 for p,e in fac.items():
  v=0;n=d
  while n%p==0:v+=1;n//=p
  chi=1 if p%3==1 else -1
  c*=chi**v
  if v<e:c*=1-F(chi,p)
 assert c.denominator==1
 return c.numerator
def upper(X,r):
 fac=factorize(X);ds=[1]
 for p,e in fac.items():ds=[x*p**k for x in ds for k in range(e+1)]
 z=F(0)
 for d in ds:
  c=coeff(X,d,fac);lo,hi=sample(X//d,r)
  z+=c*(hi if c>=0 else lo)
 return z
for m,X in [(428,671),(890,1397),(1352,2123)]:
 Y=(m*m-1)//X
 assert X*Y==m*m-1 and __import__('math').gcd(X,Y)==1
 assert m+3<=X<3*(m-1) and all(((X+s)//2+(X+s)//2%2)*(X+Y)<2*m*m for s in [-1,1])
 s=1 if X%3==1 else -1
 for r in (0,1):
  M=(X+(2*s if r==0 else -s))//3
  gap=m*(X-M)-F(2,3)*(upper(X,r)-F(2 if r==0 else 1,2))
  assert gap>0
  print(m,X,r,'rigorous lower gap >',gap.numerator//gap.denominator)
print('PASS six exact rational phase branches')
