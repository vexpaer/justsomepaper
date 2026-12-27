from fractions import Fraction as Q
from math import comb
from itertools import product
from functools import lru_cache
from collections import defaultdict
def append(a,bit):
 w=len(a)
 if bit==1:return a+(0,)
 return tuple((w+1-j)*x+w*comb(w,j) for j,x in enumerate(a,1))
def mon(a,k):return prod(x**e for x,e in zip(a,k))
from math import prod
def exponents(w,K):
 for k in product(range(K+1),repeat=w):
  if sum(k)<=K:yield k
N=24
@lru_cache(None)
def moments(w,k):
 # generating-series coefficients of the formula in the paper, not last-bit recurrence
 if w==1:return tuple(Q(z**k[0]) for z in range(N+1))
 a=tuple(w+1-j for j in range(1,w))
 c=tuple(Q(w*comb(w,j),w-j) for j in range(1,w))
 v=[Q(0)]*(N+1)
 for e in product(*(range(x+1) for x in k[:-1])):
  factor=w**k[-1]*prod(comb(x,y)*(-z)**(x-y) for x,y,z in zip(k[:-1],e,c))
  if not factor:continue
  lam=prod(x**y for x,y in zip(a,e))
  h=[Q(0)]*(N+1)
  for b in product(*(range(x+1) for x in e)):
   mult=prod(comb(x,y)*z**(x-y) for x,y,z in zip(e,b,c))
   for r,t in enumerate(moments(w-1,b)):h[r]+=mult*t
  for z in range(N+1):
   zfac=Q(z**k[-1]*lam**z)*factor
   for r in range(N+1-z):v[r+z]+=h[r]*zfac
 return tuple(v)
# Separate dynamic last-bit recurrence in unshifted moment basis.
@lru_cache(None)
def recurrence(w,k,z):
 if z==0:return int(not any(k))
 if w==1:return z**k[0]
 out=0 if k[-1] else recurrence(w-1,k[:-1],z)
 for e in product(*(range(x+1) for x in k)):
  mult=prod(comb(x,y)*(w+1-j)**y*(w*comb(w,j))**(x-y) for j,(x,y) in enumerate(zip(k,e),1))
  out+=mult*recurrence(w,e,z-1)
 return out
checks=0
for w in range(1,6):
 for k in exponents(w,4):
  for z,v in enumerate(moments(w,k)):
   assert v.denominator==1 and v==recurrence(w,k,z),(w,k,z)
   checks+=1
print("exact mixed moment coefficients against independent unshifted recurrence:",checks)
# Enumerate every positive binary word up to 15 bits, and compare moment sums.
sums=defaultdict(int);words=0;inequalities=0
for n in range(1,1<<15):
 bits=bin(n)[2:];a=();runs=[]
 for b in bits:
  a=append(a,int(b))
  if b=='1':runs.append(0)
  else:runs[-1]+=1
 w=len(a);z=sum(runs);words+=1
 for j,x in enumerate(a,1):
  P=prod((u+1-j)**runs[u-1] for u in range(j,w+1))
  C=sum(s*comb(s,j) for s in range(j,w+1))
  assert P<=1+x<=P*(1+C*z)
  inequalities+=1
 if w<=5:
  for k in exponents(w,3):sums[w,z,k]+=mon(a,k)
for (w,z,k),v in sums.items():assert moments(w,k)[z]==v
print("complete binary words:",words,"log-product inequalities:",inequalities,"enumerated mixed moment sums:",len(sums))
print("PASS")
@lru_cache(None)
def stir(k,h):
 if k==0:return int(h==0)
 if h<1 or h>k:return 0
 return h*stir(k-1,h)+stir(k-1,h-1)
from math import factorial
def T(k,x):
 return sum(Q(stir(k,h)*factorial(h))*x**h/(1-x)**(h+1) for h in range(k+1))
@lru_cache(None)
def F(w,k,t):
 if w==1:return T(k[0],t)
 a=tuple(w+1-j for j in range(1,w))
 c=tuple(Q(w*comb(w,j),w-j) for j in range(1,w))
 ans=Q(0)
 for e in product(*(range(x+1) for x in k[:-1])):
  factor=w**k[-1]*prod(comb(x,y)*(-z)**(x-y) for x,y,z in zip(k[:-1],e,c))
  if not factor:continue
  lam=prod(x**y for x,y in zip(a,e))
  ans+=factor*H(w,e,t)*T(k[-1],lam*t)
 return ans
def H(w,e,t):
 c=tuple(Q(w*comb(w,j),w-j) for j in range(1,w))
 return sum(prod(comb(x,y)*z**(x-y) for x,y,z in zip(e,b,c))*F(w-1,b,t) for b in product(*(range(x+1) for x in e)))
assert H(2,(2,),Q(1,4))==Q(692,27)
assert 2*H(2,(1,),Q(1,2))==20
# Independently compare exact leading constants with large-Z coefficients from recurrence.
for w,k in [(2,(2,0)),(2,(1,1)),(3,(1,0,0)),(3,(0,2,0)),(3,(1,1,0)),(4,(1,0,1,0))]:
 lam=prod((w+1-j)**k[j-1] for j in range(1,w))
 h=w**k[-1]*H(w,k[:-1],Q(1,lam))
 z=24;v=Q(recurrence(w,k,z),lam**z*z**k[-1])
 assert h>0 and abs(v-h)<h*Q(1,5),(w,k,h,v)
print("exact dominant constants: 692/27, 20; six limiting coefficient checks PASS.")

