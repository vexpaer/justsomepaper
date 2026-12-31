from math import gcd,isqrt
from fractions import Fraction as F
from pathlib import Path
import ast
import sympy as s
from round403_original_verify import jacobi_m3
# Independent exact cyclotomic reductions of all nondegenerate Q phases for small odd moduli.
x=s.symbols('x');checks=0
for X in range(5,85,2):
 if X%3==0:continue
 cycl=s.Poly(s.cyclotomic_poly(X,x),x)
 for k in range(1,17):
  counts=[0]*X
  for u in range(X):
   for v in range(X):counts[k*(u*u+u*v+v*v)%X]+=1
  g=gcd(k,X);counts[0]-=X*g*jacobi_m3(X//g)
  assert s.Poly.from_list(counts[::-1],x).rem(cycl).is_zero
  checks+=1
# Independent census from divisors of each m-1 and m+1, coprime filter.
C=[(100000,-1,[61987,-17956,50845,5345,1550,-2552,-287,1266,502,-561,-475,176,341,2,-191,-44,81])]+[ast.literal_eval(Path(f'coeff{n}.txt').read_text()) for n in (24,32,48,64)]
N=E=U=0;K=[0]*5
for m in range(4,20001,2):
 d=m*m-1
 for a in s.divisors(m-1):
  if gcd(a,(m-1)//a)!=1:continue
  for b in s.divisors(m+1):
   if gcd(b,(m+1)//b)!=1:continue
   X=a*b
   if not m+3<=X<3*(m-1):continue
   Y=d//X
   if any(((X+j+2)//4)*2*(X+Y)>=2*m*m for j in [-1,1]): # D+delta=2ceil(D/2)
    continue
   N+=1
   if X%3==0 or (m*m+X+Y-1)//(X+Y)>(X+2)//3:continue
   E+=1;ok=False
   for j,(L,_,c) in enumerate(C):
    right=c[0]*X*X-L
    for i,z in enumerate(c[1:],1):
     g=gcd(i,X);right+=z*X*g*jacobi_m3(X//g)
    if L*m*(X-jacobi_m3(X))>right:K[j]+=1;ok=True
   U+=ok
assert (N,E,U,K)==(4819,1644,708,[704,705,707,708,708]),(N,E,U,K)
print("PASS exact cyclotomic sums",checks,"independent divisor census",N,E,U,K)
