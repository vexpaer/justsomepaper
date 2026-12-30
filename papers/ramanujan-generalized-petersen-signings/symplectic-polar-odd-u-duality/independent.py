from fractions import Fraction as F
from math import isqrt
n=0
def check(v):
 global n
 assert v;n+=1
for u in range(5,1002,2):
 r=(u-1)//2;A=r*(u-1);C=(u-3)*(u-1)
 check(A<=C and (u==5 or A<C))
 q=(A+2)**2
 check(2*(u-1)<=A)
 check(F(A+1,(A+2)**5)<F(A+4,(A+2)**2))
 for k in range(1,u-1):
  check(min(u-2,2*u-3-2*k)==(u-2 if k<=r else 2*u-3-2*k))
 # At threshold, sqrt q exact. Direct+dual upper bound full norm.
 # Avoid huge powers beyond needed for audit.
 if u<=101:
  B=A*q**(u-2)+(u-1)*sum(q**(2*j+1) for j in range(r-1))+2
  Fmax=1+F(B*(A+3)+A+5,q**(u-1))
  check(Fmax<2)
# exact rational small-u relaxed threshold square-root upper bounds
u=5
for q,phi,psi in [(67,F(33,4),F(41,5)+2),(81,F(10),F(9))]:
 B=8*q**3+4*q+2
 check(phi**2>=q+1 if q%4==3 else (phi-1)**2>=q)
 check((psi-2)**2>=q if q%4==3 else psi**2>=q)
 check(1+(B*phi+psi+1)/q**4<2)
check(F(1)+F(4,9)*F(199,100)+F(1,9**8)<2)
print('PASS',n,'exact rational/integer assertions')
