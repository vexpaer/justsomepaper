# independent direct enumerator for full-density moment upper
from fractions import Fraction as F
from math import lcm,prod,isqrt,factorial
from itertools import product
B=58;R=100000;K=16;D=lcm(*range(1,B+2));L=lcm(*range(1,B+1))
C=10**36;Q=10**18
ceil=lambda a,b:(a+b-1)//b
sieve=bytearray(b'\1')*(R+1);sieve[:2]=b'\0\0'
for p in range(2,isqrt(R)+1):
 if sieve[p]:sieve[p*p:R+1:p]=b'\0'*((R-p*p)//p+1)
ps=[p for p in range(2,R+1) if sieve[p]];small=[p for p in ps if p<=B]
ms=[None]+[F(sum(ceil(C,p**(j+1)) for p in ps if p>B)+ceil(C,j*R**j),C) for j in range(1,K+1)]
series=[F(1)]+[F(0)]*K
for j in range(1,K+1):
 new=[F(0)]*(K+1);q=ms[j]/factorial(j)
 for i in range(K+1):
  for e in range((K-i)//j+1):new[i+j*e]+=series[i]*q**e/factorial(e)
 series=new
ks=[1,2,3,4,6,8,12,16]
mom=[(k,(series[k]*factorial(k)).numerator,(series[k]*factorial(k)).denominator) for k in ks]
opts=[]
for p in small:
 pp=[1]
 while L%(pp[-1]*p)==0:pp.append(pp[-1]*p)
 opts.append([(g,(L//g)%p==0,p) for g in pp])
W=T=N=0
for z in product(*opts):
 g=prod(x[0] for x in z);support=[p for v,_,p in z if v!=1];q=L//g
 w=q
 for _,flag,p in z:
  if flag:w=w//p*(p-1)
 S=sum((-1)**i*(D//d) for i,d in enumerate(d for d in range(2,B+1) if g%d==0))
 parity=sum(g%d==0 for d in range(2,B+1))%2
 if parity==0:S+=D//(B+1)
 if support:S=min(S,D//support[0])
 numerator=prod(p-1 for p in support)*D;denominator=numerator-S*prod(support)
 P=Q
 if denominator>0:
  for k,a,b in mom:P=min(P,ceil(a*Q*numerator**k,b*denominator**k))
 T+=w;W+=w*P;N+=1
assert (W,T,N)==(47768828882353730859903733099906018393856,L,884736)
print("independent exact moment upper weighted sum",W,F(W,Q*L))

