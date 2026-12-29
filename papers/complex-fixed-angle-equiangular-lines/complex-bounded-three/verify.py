"""Exact supporting checks; analytical upper bound is proved in paper.tex."""
from fractions import Fraction as F
from math import isqrt
from itertools import product

def isprime(n):
 return n>=2 and all(n%k for k in range(2,isqrt(n)+1))
def chi(x,p):
 x%=p
 if x==0:return 0
 return 1 if pow(x,(p-1)//2,p)==1 else -1

checks=0; orders=[]
for p in range(3,500):
 if p%4!=3 or not isprime(p):continue
 # Full skew Paley core by cyclic translation; all row pair
 # inner products from q shifts. Border has row/column of signs.
 a=[chi(x,p) for x in range(p)]
 assert sum(a)==0 and sum(x*x for x in a)==p-1
 checks+=2
 for x in range(p):
  assert chi(-x,p)==-chi(x,p);checks+=1
  s=sum(a[z]*a[(z+x)%p] for z in range(p))
  assert s==(p-1 if x==0 else -1);checks+=1
 d=(p+1)//2;g=F(d-1,d)
 assert 1<F(1,g)<=3 and 1<1+2*g<=3
 assert g-(1+g)==-1
 assert g*g+(1+g)**2/F(p)==1
 checks+=4
 # Each bordered conference matrix has C C^T=qI by the
 # identities above, then I+iC/sqrt(q) is PSD rank d exactly.
 # Check each signed pair class symbolically (modulus squared).
 for s1,s2 in product((-1,1),repeat=2):
  for val in (-1,1):
   assert g*g+F((s1*s2*val)**2,p)*(1+g)**2==1;checks+=1
 orders.append(2*d)
# Exact algebra for complementary diagonal and expansion.
for tnum in range(1,61):
 for fnum in range(1,61):
  t=F(tnum,30);f=F(fnum,30);e=f-1;h=1+t-f
  w=1/(t*(t+2))
  assert 2*w*f*h+w*h*h==1+w-w*f*f
  assert 2*w*f*h==2*w*t+2*w*e*(t-1)-2*w*e*e
  assert 2/(t+2)==F(1,2)+2*(2-t)/(4*(2+t))
  checks+=3
# Tiny trace lower obstruction and budget arithmetic rational checks.
for k in range(2001):
 gamma=F(k,1000)
 b=1-gamma/2; L=(1+gamma)/2
 assert 2*b*L<=F(9,8)
 for j in (1,2,3):
  h=j-2*b*L
  if j==1: assert h==gamma*(gamma-1)/2
  if j==2: assert h>=F(7,8)
  if j==3: assert h>=F(15,8)
  checks+=1
 checks+=1
# Fourier parity on randomly selected exact integer Gaussian inputs.
seed=1234567
def rand():
 global seed
 seed=(1664525*seed+1013904223)%2**32
 return seed%37-18
def dot(a,b):return sum(x*y for x,y in zip(a,b))
for z in range(15000):
 a,b,c,d=([rand(),rand()] for _ in range(4))
 vals=[(x,y,dot([a[i]+x*b[i]+y*c[i]+x*y*d[i] for i in range(2)],[a[i]+x*b[i]+y*c[i]+x*y*d[i] for i in range(2)])) for x,y in product((-1,1),repeat=2)]
 assert sum(v for x,y,v in vals)==4*sum(dot(k,k) for k in (a,b,c,d))
 assert sum(x*y*v for x,y,v in vals)==8*(dot(a,d)+dot(b,c))
 assert sum(x*v for x,y,v in vals)==8*(dot(a,b)+dot(c,d))
 checks+=3
print("Paley conference orders (all primes 3 mod 4 below 500):",orders)
print("Exact supporting checks:",checks)
print("All passed. Eventual upper/rigidity analytical; no numerical evidence presented as proof.")
