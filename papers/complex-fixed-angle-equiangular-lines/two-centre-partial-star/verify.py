"""Exact symbolic and rational checks for the sharp partial-star extension theorem."""
from fractions import Fraction as F
import itertools, sympy as S
h,x,e,u=S.symbols('h x e u',positive=True)
g2=1-4/h;s2=4/h;p=1-2*x/h;z2=2-x+2*x/h
zreal2=(1-g2*p-s2*z2)**2/(4*g2*s2*p)
zimg2=h*(2-x)*(4*h+x-18)/(4*(h-2*x)*(h-4))
assert S.factor(zreal2+zimg2-z2)==0
# Exact antipode squared defect, including the full factor y².
defect=-4*(2-x-zimg2)+4*(2-x-zimg2)**2+4*zreal2*zimg2
slope=S.factor(S.limit(defect.subs(h,1/e)/e,e,0))
assert S.factor(slope-4*(1-x/2)*(18*(x/2)**2-3*x/2+1))==0
assert S.factor(18*u*u-3*u+1-(18*(u-F(1,12))**2+F(7,8)))==0
# At the pure missing-axis antipode the centre is precisely the second star.
assert S.factor(zreal2.subs(x,2)-s2)==0
assert S.factor(zimg2.subs(x,2))==0
# Exact h-parameter identities and first-order remainder numerators on rational grid.
checks=5
for H in (32,64,128,256,512,1024,4096,16384):
 for a in range(401):
  X=F(a,200)
  G=1-F(4,H);T=F(4,H);A=1-F(2,H)*X;Z=2-X+F(2,H)*X
  C=1-G*A-T*Z
  R2=C*C/(4*G*T*A)
  I2=F(H,4)*(2-X)*(4*H+X-18)/((H-2*X)*(H-4))
  assert R2+I2==Z and R2>=0 and I2>=0
  assert G*A+T*Z+C==1
  v=2-X-I2
  D=-4*v+4*v*v+4*R2*I2
  # Compare the exact antipode defect to the stated leading term, with conservative O(ε² y²).
  U=X/2;P=4*(1-U)*(18*U*U-3*U+1)/H
  assert abs(D-P)<=F(2000,H*H)*(2-X)
  checks+=4
 # extra vector: |b*x|²=g²+2s²-4/h=1
 assert 1-F(4,H)+F(8,H)-F(4,H)==1
 checks+=1
# Sylvester Hadamard flat construction: entries ±1 and every pair of columns orthogonal.
M=[[1]]
for _ in range(8):
 M=[row+row for row in M]+[row+[-v for v in row] for row in M]
 n=len(M)
 for i,j in itertools.combinations(range(n),2):
  assert sum(row[i]*row[j] for row in M)==0
  checks+=1
# Weighted real centroid error algebra: |yi yj| sum bound by y² via Cauchy,
# and sign matched difference/centroid decomposition on rational test vectors.
for a,b in itertools.product(range(-25,26),repeat=2):
 Y=F(a,25);Z=F(b,25)
 assert (Y+Z)**2/2+(Y-Z)**2/2==Y*Y+Z*Z
 assert 2*abs(Y*Z)<=Y*Y+Z*Z
 checks+=2
print('EXACT CHECKS PASSED:',checks)
print('Leading antipode defect:',slope)
