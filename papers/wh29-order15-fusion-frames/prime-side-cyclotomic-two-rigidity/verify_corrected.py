# Matrix-element calculation for D^dagger and the Fourier phase.
from itertools import product
count=0
for p in [3,5,7,11,13,17,19,23]:
 inv2=pow(2,-1,p);inv4=pow(4,-1,p)
 for a,b,k in product(range(p),repeat=3):
  lhs=k*(k-a)-b*k+inv2*a*b
  rhs=(k-inv2*(a+b))**2-inv4*(a*a+b*b)
  assert (lhs-rhs)%p==0
  assert (inv2*a*b-a*b+inv2*a*b)%p==0
  count+=1
print(f'Corrected direct character exponent: {count} triples PASS')
