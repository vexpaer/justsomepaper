from itertools import combinations
from math import gcd
n=0
def ck(z):
 global n
 assert z;n+=1
def v2(t):return (t&-t).bit_length()-1
# prime-based valuation versus prime-power overcount
for p in [3,5,7,11,13,17,19,23,31,127,257,65537]:
 for e in range(1,31):
  ck(v2(p**(2*e)-1)==v2(p*p-1)+v2(e))
# classify sign subgroups of three compressed positions S,T,N
M=3;N=4;G=7
for mask in range(256):
 Z={i for i in range(8) if mask>>i&1}
 if 0 not in Z or M not in Z or any(x^y not in Z for x in Z for y in Z):continue
 if 1 in Z or 2 in Z:continue
 if G not in Z:
  ck(not (N in Z))
  for i,j in combinations(range(3),2):ck(all(x==0 or x&(1<<i|1<<j) for x in Z))
 else:
  ck(Z=={0,M,N,G})
  for i in (0,1):ck(all(x==0 or x&(1<<i|4) for x in Z))
# Direct arithmetic criterion for all odd q in wide range, no primality/prime power assumption needed in inequalities.
for q in range(11,50001,2):
 if q%3==0:continue
 ck(5+(3*q+2)//5 <= 3+q) # floor-bound; exact cross multiplication below
 ck(25+3*q+2<=5*(3+q))
 if q>=23:
  ck(3*(3+q)>3*q+1)
  ck(25+3*q-2+5<=5*(q-3))
  ck(q+1>=q-3)
# Explicit mixed-lift sign-sum bounds, both cases.
for U in range(3,50,2):
 for V in range(U+2,80,2):
  if gcd(U,V)!=1:continue
  for m in (U*V-1,U*V+1):
   bound=U+V-(m<U*V)
   for B in (U,V):
    for d in range(bound+1,bound+6):
     ck(all(abs(s*B*d-m)>B*B-1 for s in (-1,1)))
print('PASS',n,'exact integer assertions')
