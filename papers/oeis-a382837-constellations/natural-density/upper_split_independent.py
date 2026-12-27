"""Certified conditional prime-tail upper density bound for A382837.
Run with python upper_split_independent.py 250. Integer probability mass scales are outward enclosures.
"""
from fractions import Fraction as F
from math import lcm,prod,isqrt,comb,gcd,factorial
from itertools import product
from functools import lru_cache
import sys
B=58;H=int(sys.argv[1]) if len(sys.argv)>1 else 250
R=100000;K=16;L=lcm(*range(1,B+1));D=lcm(*range(1,H+2));C=10**36;Q=10**18
ceil=lambda a,b:(a+b-1)//b
sieve=bytearray(b'\1')*(R+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(R)+1):
 if sieve[p]:sieve[p*p:R+1:p]=b'\0'*((R-p*p)//p+1)
ps=[p for p in range(2,R+1) if sieve[p]];small=[p for p in ps if p<=B]
ms=[None]+[F(sum(ceil(C,p**(j+1)) for p in ps if p>B)+ceil(C,j*R**j),C) for j in range(1,K+1)]
bell=[F(1)]
for k in range(1,K+1):bell.append(sum(comb(k-1,j-1)*ms[j]*bell[k-j] for j in range(1,k+1)))
mom=[(k,bell[k].numerator,bell[k].denominator) for k in (1,2,3,4,6,8,12,16)]
@lru_cache(None)
def prob(S,a,b):
 den=a*D;num=den-S*b
 if num<=0:return Q
 return min([Q]+[ceil(m*Q*den**k,n*num**k) for k,m,n in mom])
# Finite-prime distribution split by the presence of a prime in (B,H].
G=10000;P=2000
# Exact polynomial coefficients over common denominator; no intermediate rounding.
d0=[1];d1=[0];arm0=F(1);denom=1
for p in ps:
 if not B<p<=P:continue
 j=ceil(G,p); n0=[0]*(len(d0)+j);n1=n0.copy();denom*=p
 for i in range(len(d0)):
  n0[i]+=(p-1)*d0[i];n1[i]+=(p-1)*d1[i]
  if p<=H:n1[i+j]+=d0[i]+d1[i]
  else:n0[i+j]+=d0[i];n1[i+j]+=d1[i]
 if p<=H:arm0*=F(p-1,p)
 d0,d1=n0,n1
assert sum(d0)+sum(d1)==denom and F(sum(d0),denom)==arm0
arms=[ceil(Q*arm0.numerator,arm0.denominator),ceil(Q*(arm0.denominator-arm0.numerator),arm0.denominator)]
# Round each exact marginal bin upward only once.
d0=[ceil(v*Q,denom) for v in d0];d1=[ceil(v*Q,denom) for v in d1]
ms2=[None]+[F(sum(ceil(C,p**(j+1)) for p in ps if p>P)+ceil(C,j*R**j),C) for j in range(1,K+1)]
bell2=[F(1)]
for k in range(1,K+1):bell2.append(sum(comb(k-1,j-1)*ms2[j]*bell2[k-j] for j in range(1,k+1)))
mom2=[(k,bell2[k].numerator,bell2[k].denominator) for k in (1,2,3,4,6,8,12,16)]
res=[Q]+[min([Q]+[ceil(m*Q*G**k,n*j**k) for k,m,n in mom2]) for j in range(1,251)]
def arm_table(d,arm):
 assert sum(d)>=arm-1
 sf=[0]*(len(d)+1)
 for i in range(len(d)-1,-1,-1):sf[i]=sf[i+1]+d[i]
 def tail(k):
  if k<0:return arm
  return min(arm,sf[min(k+1,len(d))])
 return [min([arm]+[tail(k-j)+ceil(arm*res[j],Q) for j in range(1,min(k,250)+1)]) for k in range(G+1)]
qt0,qt1=arm_table(d0,arms[0]),arm_table(d1,arms[1])
def quant(S,a,b,arm):
 den=a*D;num=den-S*b
 if num<=0:return arms[arm]
 return (qt0,qt1)[arm][min(G,G*num//den)]
print('quantized split',len(d0),arms,sum(d0)+sum(d1)-Q,flush=True)
cands=[(d,gcd(d,L),D//d,all(d%p for p in ps if B<p<=H and p<=d)) for d in range(B+1,H+1)]
sm=[(d,D//d) for d in range(2,B+1)]
term=D//(H+1)
def max_upper(g,S,odd,no_prime=False):
 # Independent forward recursion, impossible parity represented by None.
 e,o=(None,S) if odd else (S,None)
 def mx(x,y):
  if x is None:return y
  if y is None:return x
  return max(x,y)
 for d,gd,t,smooth in cands:
  if g%gd or (no_prime and not smooth):continue
  ne=None if o is None else o-t
  no=None if e is None else e+t
  if g%d==0:e,o=ne,no
  else:e,o=mx(e,ne),mx(o,no)
 return mx(None if e is None else e+term,o)
def rec(i,g,w,a,b,smallest):
 if i==len(small):
  S=0;sign=1
  for d,t in sm:
   if g%d==0:S+=sign*t;sign=-sign
  U=S+(D//(B+1) if sign==1 else 0)
  lower=S-(D//(B+1) if sign==-1 else 0)
  if smallest:U=min(U,D//smallest)
  po=prob(U,a,b)
  if lower*b>D*a:
   return w*po,w*po,w,1,0
  U2=min(U,max_upper(g,S,sign<0))
  U0=min(U2,max_upper(g,S,sign<0,True))
  pn=min(prob(U2,a,b),quant(U0,a,b,0)+quant(U2,a,b,1))
  assert pn<=po
  return w*po,w*pn,w,1,int(pn<po)
 p=small[i];e=0;t=L
 while t%p==0:e+=1;t//=p
 out=[0]*5
 for k in range(e+1):
  q=p**(e-k);wi=q if k==e else q-q//p
  vals=rec(i+1,g*p**k,w*wi,a*(p-1) if k else a,b*p if k else b,smallest or (p if k else 0))
  for n,v in enumerate(vals):out[n]+=v
 return out
W,V,T,N,J=rec(0,1,1,1,1,0)
assert T==L and N==884736 and W==47768828882353730859903733099906018393856
if H==250: assert V==44974287374515822650345726657774244386896
print('H',H,'old',float(F(W,Q*L)),'new',float(F(V,Q*L)),'weighted',V,'improved classes',J,'fraction',F(V,Q*L),flush=True)
