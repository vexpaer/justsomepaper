from fractions import Fraction as F
from itertools import product
# For aligned skew plane + axis, cross squared is the smaller determinant product.
# Positive diagonal entries and nonnegative determinants are exact PSD tests for 2x2 blocks.
checks=0
V=[F(i,31) for i in range(31)]
for a,b in product(V,V):
 s2=1-a*b-abs(a-b)
 x=(1+a)*(1-b);y=(1-a)*(1+b)
 assert 0<s2<=x and s2<=y
 assert s2==min(x,y)
 D=[x-s2,y-s2]
 assert min(D)==0 and max(D)==2*abs(a-b)
 # axis rank one, circular plane ranks one or two
 rank=1+sum(1+(v>0) for v in D)
 assert rank==(3 if a==b else 4)
 checks+=5
print('exact aligned plane determinant and rank checks',checks,'PASS')
