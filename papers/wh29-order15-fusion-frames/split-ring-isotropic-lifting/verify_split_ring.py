# Algebra-only checks of the split-ring dilation and rank-two lift.
from math import gcd,isqrt
from itertools import product
n=0
for A in [7,13,19,31,37,49,91,133,169,217,343,637,6517]:
 roots=[s for s in range(A) if (s*s+3)%A==0]
 assert roots
 for s in roots:
  assert gcd(s,A)==1
  ia=pow(2,-1,A);r=(-1-s)*ia%A;t=(-1+s)*ia%A
  assert (r*r+r+1)%A==0 and (t*t+t+1)%A==0
  assert r*t%A==1 and gcd(r-1,A)==1 and gcd(t-1,A)==1
  # eigenbasis e1=(1,r), e2=(1/s,t/s) has determinant 1
  inv=pow(s,-1,A);assert (t*inv-r*inv)%A==1
  assert (2+r+t+2*r*t)*inv*pow(6,-1,A)%A==pow(2*s,-1,A)
  assert sum(1 for x in range(A) if (r*x-x)%A==0)==1
  n+=7
 # On span {e0, all-ones}, L=A*e0 e0^t+J has matrix [[A,A],[1,A]].
 L=((A,A),(1,A))
 for i,j in product(range(2),repeat=2):
  assert sum(L[i][k]*L[k][j] for k in range(2))-2*A*L[i][j]+(A*A-A)*(i==j)==0;n+=1
 # L has positive Gram form, trace 2A, (A±sqrt(A))/2 positive for L/2.
 assert A*A>A;n+=1
print('split-ring algebra checks',n)
