"""Exact rational checks of the arbitrary-pivot reduction.
The R289 local Fourier certificate is separately replayed at its published commit.
The checks here do not replace the analytic uniform convexity and group arguments."""
from fractions import Fraction as F
from itertools import product
import math
count=0
for D0,ratio in [(10**8,F(569,200)),(10**12,F(59,20))]:
 # d=DL and L>=D/ratio imply d>=D0^2/ratio.
 dinv=ratio/F(D0**2)
 assert 3*(1+4*dinv)<5;count+=1
 assert (1+F(4,D0))*(1+ratio)<5;count+=1
 assert 2*(1+4*dinv)<3;count+=1
 assert (1+F(10,D0))*(1+ratio/25)<3;count+=1
 assert ratio<F(28,3);count+=1
 for p in (5,7,11,13,17,19,23,29,31,37,41,53,97):
  assert 4*(F(2*p,3)-1)>ratio
  assert F(1,p)*(1+F(p-1,2*p-1))<F(3,2*p)
  count+=2
 # Test actual integer pivots that need not be largest prime.
 for p in (5,7,11,13,17,19,23,31,47):
  for q in (5,7,11,13,17,29,31,47,59,71,83):
   if p==q:continue
   for a,b in product(range(1,14),range(1,14)):
    L=p**a;D=q**b
    if D<D0 or F(D,L)>ratio:continue
    d=D*L
    assert 3*(1+F(4,d))<5 and (1+F(4,D))*(1+F(D,L))<5
    assert 2*(1+F(4,d))<3 and (1+F(10,D))*(1+F(D,25*L))<3
    count+=4
# Concrete non-vacuity witnesses of arbitrary-pivot ratio outside Ma's window.
found=[]
for a in range(1,1000):
 D=377**a
 # integer comparison, approximate initial power only
 e=int(math.log(377,7)*a)
 for e in [e-1,e,e+1]:
  L=7**e
  if D>=10**12 and F(12,5)<F(D,L)<=F(569,200):
   assert F(13**a*L,29**a)>F(59,20)
   assert math.gcd(D,L)==1
   found.append((a,e));count+=2
assert found
print('Arbitrary-pivot exact checks:',count)
print('Nonvacuity pairs (a,e) in 1<=a<1000:',len(found),'first:',found[:5])
