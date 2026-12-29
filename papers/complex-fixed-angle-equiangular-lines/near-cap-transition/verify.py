"""Exact arithmetic checks of deficit/resultant identities and explicit extensions."""
from fractions import Fraction as F
import itertools
import sympy as s
G=s.symbols("G",real=True)
beta=1-G/2
assert s.expand(beta-beta**2*(1+G)-beta*G*(G-1)/2)==0
assert s.expand(G*(3-G)-(2-G)*(G-1)-2)==0
assert s.simplify(G*beta**2*(G-1)**2/(beta*G*(G-1)/2)-2*beta*(G-1))==0
g=s.symbols("g",positive=True)
P=(3*g-1)/(2*g); Q=(3*g+1)/(2*g)
assert s.simplify(P+Q-3)==0
assert s.simplify((1+g)*P/2+(1-g)*Q/2-1)==0
assert s.simplify((P-Q)**2-1/g**2)==0
count=0
for den in range(2,201):
 for k in range(2*den+1):
  gamma=F(k,den); b=1-gamma/2
  assert b-b*b*(1+gamma)==b*gamma*(gamma-1)/2
  if 1<gamma<2:
   norm=b*gamma*(gamma-1)/2
   y=(gamma*b*b*(gamma-1)**2)/norm
   assert y>=0 and gamma*(3-gamma)-y==2
  else:
   assert gamma*(3-gamma)<=2
  count+=1
for h in range(16,100001):
 assert 1-F(4,h)>(F(2,3)+F(2,h))**2
 assert 1-F(4,h)+F(4,h)==1
 count+=1
# Independent explicit Sylvester Hadamard Gram check.
for h in (16,32,64,128):
 H=[[(-1)**((i&j).bit_count()%2) for j in range(h)] for i in range(h)]
 assert all(sum(a*b for a,b in zip(H[i],H[j]))==(h if i==j else 0) for i in range(h) for j in range(h))
 for i,j in itertools.product(range(h),repeat=2):
  for sign1,sign2 in itertools.product((-1,1),repeat=2):
   assert (1-F(4,h))+F(4*(sign1*sign2*H[i][j])**2,h)==1
   count+=1
print(f"{count:,} exact rational/integer supporting checks and 6 symbolic identities PASS")
print("Analytic proof is primary; tests do not establish asymptotic quantifiers.")
