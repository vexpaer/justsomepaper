from fractions import Fraction as F
from math import lcm,prod,isqrt,comb
B=58;R=100000;K=16
L=lcm(*range(1,B+1));D=lcm(*range(1,B+2));C=10**36;Q=10**18
ceil=lambda a,b:(a+b-1)//b
sieve=bytearray(b'\1')*(R+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(R)+1):
 if sieve[p]:sieve[p*p:R+1:p]=b'\0'*((R-p*p)//p+1)
ps=[p for p in range(2,R+1) if sieve[p]];small=[p for p in ps if p<=B]
ms=[None]+[F(sum(ceil(C,p**(j+1)) for p in ps if p>B)+ceil(C,j*R**j),C) for j in range(1,K+1)]
bell=[F(1)]
for k in range(1,K+1):bell.append(sum(comb(k-1,j-1)*ms[j]*bell[k-j] for j in range(1,k+1)))
from functools import lru_cache
ks=[1,2,3,4,6,8,12,16]
@lru_cache(None)
def prob(S,a,b):
 # t=a/b, U=S/D. delta = (a*D-S*b)/(a*D).
 den=a*D;num=den-S*b
 if num<=0:return Q
 best=Q
 for k in ks:
  m=bell[k];up=ceil(m.numerator*Q*den**k,m.denominator*num**k)
  best=min(best,up)
 return best
def rec(i,g,w,a,b,smallest):
 if i==len(small):
  divs=[v for v in range(2,B+1) if g%v==0]
  S=sum(D//x-D//y for x,y in zip(divs[::2],divs[1::2]))
  if len(divs)%2: S+=D//divs[-1]
  else:S+=D//(B+1)
  if smallest:S=min(S,D//smallest)
  return w*prob(S,a,b),w,1
 p=small[i];e=0;t=L
 while t%p==0:e+=1;t//=p
 W=T=N=0
 for k in range(e+1):
  q=p**(e-k)
  wi=q if k==e else q-q//p
  x,y,z=rec(i+1,g*p**k,w*wi,a*(p-1) if k else a,b*p if k else b,smallest or (p if k else 0))
  W+=x;T+=y;N+=z
 return W,T,N
W,T,N=rec(0,1,1,1,1,0)
assert T==L and N==884736
print("full density upper",F(W,Q*L),float(F(W,Q*L)),W,prob.cache_info(),flush=True)

