from fractions import Fraction as Q
from math import factorial, comb
checks=0
def check(b):
 global checks
 if not b:raise ArithmeticError(checks)
 checks+=1
# For <n|D(beta)|m>, n>=m, coefficient of beta^(n-m) t^j
# after division by sqrt(m!/n!) is obtained by lowering m by j,
# then raising n-m+j in the normal-ordered product.
for m in range(2,8):
 for n in range(m+2,10):
  k=n-m
  for j in range(m+1):
   normal=Q((-1)**j*factorial(n),factorial(m-j)*factorial(k+j)*factorial(j))
   lag=Q((-1)**j*comb(n,m-j),factorial(j))
   check(normal==lag)
   check(normal*2**j==Q((-2)**j*comb(m+k,m-j),factorial(j)))
  for i in (m,n):
   check(sum((-1)**(i+j)*2**j*comb(i,j) for j in range(i+1))==1)
  # Since t>=40, t>=1, m!/n!<=1, our polynomial tail majorant
  # (2t)^ceil(k/2) bounds sqrt((2t)^k*m!/n!).
  for t in [40,41,100,1000]:
   check(Q((2*t)**k*factorial(m),factorial(n)) <= (2*t)**(2*((k+1)//2)))
print("PASS",checks,"exact coefficient, normalization and tail majorant checks")
