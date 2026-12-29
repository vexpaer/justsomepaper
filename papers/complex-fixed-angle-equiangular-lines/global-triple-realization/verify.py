"""Exact rational/symbolic local calculations for global triple realization.
Numerical finite Gram checks are in numerical.py and are supportive only."""
from fractions import Fraction as Q
import sympy as sy
from math import gcd
count=0
z,s,t=sy.symbols('z s t',real=True)
X=sy.Matrix([[-z,-s],[1,0],[-z,s]])
J=sy.Matrix([[0,1],[-1,0]])
R=X*X.T;K=X*J*X.T
def rem(p): return sy.rem(sy.expand(p),s*s-(1-z*z),s).expand()
c=sy.Matrix([2*z*z-1,1,2*z*z-1]);d=sy.Matrix([2*z*s,0,-2*z*s])
for i in range(3):
 for j in range(3):
  assert rem(R[i,j]**2+K[i,j]**2-1)==0;count+=1
  assert rem(2*R[i,j]*K[i,j]-(c*d.T-d*c.T)[i,j])==0;count+=1
assert sy.simplify(c-2*(1-z)*X[:,0]-(2*z-1)*sy.ones(3,1))==sy.zeros(3,1)
assert sy.simplify(d+2*z*X[:,1])==sy.zeros(3,1);count+=2
# Generic rotation/cross identity in whitened rank two.
u=sy.symbols('u',real=True);I=sy.eye(2)
M=I+sy.I*u*J;N=(I+J)/sy.sqrt(2)
assert sy.simplify((1-u*u)*N*(I-sy.I*u*J).inv()*N.T-M)==sy.zeros(2);count+=4
T=2+4*z*z/(1+2*z);kappa=z*(1-2*z*z)/(1+z*(1-2*z*z))
assert sy.factor((1-kappa)*T-2/((1-z)*(1+2*z)))==0;count+=1
# Check local moduli directly for both planar pair types.
for den in range(1,151):
 for num in range(den+1):
  if gcd(num,den)!=1 or 2*num*num>den*den:continue
  x=Q(num,den);tt=2+4*x*x/(1+2*x);kk=x*(1-2*x*x)/(1+x*(1-2*x*x));rr=1-kk
  assert Q(0)<=kk<Q(1);count+=1
  for cosine in [-x,2*x*x-1]:
   assert 2*tt*cosine+tt*tt*(cosine**2+kk*(1-cosine**2))==0;count+=1
  assert rr*tt==2/((1-x)*(1+2*x));count+=1
  lhs=rr*x*x*tt*tt*(1-x)**2+x*x*tt*(2*x-1)**2
  exact=2*x*x*tt*(1-x)/(1+2*x)+x*x*tt*(2*x-1)**2
  assert lhs==exact and lhs<1;count+=2
  if x<=Q(1,2):
   assert lhs<=Q(5,8)+Q(5,128)<1;count+=1
  else:
   # 7sqrt(2)/2 -4 < 1 since sqrt(2)<10/7; use a rational upper bound for the radical.
   assert lhs<Q(19,20);count+=1
for den in range(1,151):
 for num in range(den+1,4*den):
  if gcd(num,den)!=1:continue
  tt=Q(num,den);kk=(4-tt)/(3*tt);rr=1-kk
  assert 0<kk<1 and rr*tt*tt/16==tt*(tt-1)/12<1;count+=2
  assert -tt+tt*tt*(Q(1,4)+kk*Q(3,4))==0;count+=1
# Upper radical inequalities exactly by squaring positive rationals.
assert Q(7,2)**2*2<25 # 7 sqrt(2)/2 < 5
assert Q(7,2)**2*2<Q(99,20)**2 # sharper 7sqrt(2)/2 -4 < 19/20
count+=2
print('Exact rational and symbolic checks:',count)
print('All local modulus, rotation, square balancing, and positivity inequality checks passed.')
