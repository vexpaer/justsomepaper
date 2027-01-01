from itertools import product
from math import factorial
for p in (7,13,31):
 h=pow(2,-1,p)
 for a,b,x,y in product(range(p),repeat=4):
  c,d=-b,a-b
  left=h*x*x+x*(y+a)+h*a*b+b*y
  right=h*c*d+d*(x-c)+h*(x-c)**2+(x-c)*y
  assert (left-right)%p==0
 chi=lambda z: 1 if pow(z%p,(p-1)//2,p)==1 else -1
 # Gauss sums classified by p mod 4; phase i (p=7,31) or -1 (p=13)
 phase=1 if p%4==3 else 2 # i^phase
 g=1 if p%4==3 else 0
 assert (3*phase+g+(0 if chi(h)==1 else 2))%4==0
 assert (phase+g+(0 if chi(h+1)==1 else 2))%4==0
 print(p,p**4,"exact covariance exponents; cube/trace phase guards passed")
assert 2**70*10**40 < factorial(70)
assert 2**71*10**40 < factorial(71)
print("954483 exponent identities; phase and Taylor-tail guards passed")
