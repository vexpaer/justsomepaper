"""Exact Gaussian-integer phase-average and rational piecewise stability replay."""
from fractions import Fraction as F
from itertools import product, combinations
from random import Random
import sympy as sp

# Python arbitrary-precision arithmetic on Gaussian integer pairs.
def add(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def conj(x):return x[0],-x[1]
def gram(X,side):
 if side==1:X=list(map(list,zip(*[[conj(z) for z in row] for row in X])))
 return [[gsum(mul(u,conj(v)) for u,v in zip(a,b)) for b in X] for a in X]
def gsum(vals):
 r=(0,0)
 for v in vals:r=add(r,v)
 return r
def overlap(A,B):
 v=gsum(mul(A[i][j],B[j][i]) for i in range(len(A)) for j in range(len(A)))
 assert v[1]==0
 return v[0]
def pur(X):
 G=gram(X,0);return overlap(G,G)
rng=Random(20261226)
roots=[(1,0),(0,1),(-1,0),(0,-1)]
total=0;cases=0
for r in [1,2,3,4,5]:
 for trial in range(10):
  m,n=(2,3) if trial%2==0 else (3,2)
  X=[[[ (rng.randrange(-2,3),rng.randrange(-2,3)) for j in range(n)] for i in range(m)] for k in range(r)]
  a=[rng.randrange(1,4) for k in range(r)];L=[v*v for v in a]
  G=[gram(x,0) for x in X];H=[gram(x,1) for x in X]
  D=sum(L[k]**2*overlap(G[k],G[k]) for k in range(r))
  cross=2*sum(L[i]*L[j]*(overlap(G[i],G[j])+overlap(H[i],H[j])) for i,j in combinations(range(r),2))
  S=0
  for zz in product(roots,repeat=r):
   Z=[[gsum(mul((a[k],0),mul(zz[k],X[k][i][j])) for k in range(r)) for j in range(n)] for i in range(m)]
   S+=pur(Z);total+=1
  assert S==(D+cross)*4**r
  def mix(mats):
   return [[gsum(mul((L[k],0),mats[k][i][j]) for k in range(r)) for j in range(len(mats[0]))] for i in range(len(mats[0]))]
  assert overlap(mix(G),mix(G))+overlap(mix(H),mix(H))==2*D+cross
  cases+=1
print(f"Collective phase: {cases} Gaussian integer matrix families, {total} exact phase assignments PASS")

def constants(d,k):
 R=F(10*(d-2)*(d-3),d*(d+1));T=F(5*(d-3),d+1)
 A=F(k-1,2);B=F(k-1,6*k)*T;split=F(3*k,T)
 # each pair is intercept and slope of the three lower bounds for R delta / p0
 lines=[ [((R+5)/2,(R-T)/2-(R-F(5,2))*B),((R+2)/2,R/2-T/4-(R-1)*B),(0,R/2-F(3,2)*R*B)],
         [((R+5)/2-(R-F(5,2))*A,(R-T)/2),((R+2)/2-(R-1)*A,R/2-T/4),(-F(3,2)*R*A,R/2)] ]
 output=[]
 for l,lo,hi in zip(lines,[F(0),split],[split,None]):
  zs=[lo]+([hi] if hi is not None else [])
  for (a,b),(c,e) in combinations(l,2):
   if b!=e:
    z=(c-a)/(b-e)
    if z>=lo and (hi is None or z<=hi):zs.append(z)
  for z in zs:
   den=max(a+b*z for a,b in l);assert den>0
   output.append((R*(3+2*z)/den,z))
  if hi is None:output.append((2*R/max(b for a,b in l),None))
 return max(output,key=lambda u:u[0]),len(output)
for d,v in [(6,F(264,29)),(7,F(145,14)),(8,F(266,23))]:
 got,n=constants(d,5);assert got[0]==v
 print(f"d={d}: exact C={got[0]}, breakpoint z={got[1]}, {n} checks PASS")
# symbolic endpoint and overlap controls, no reliance on bounded dimension scans.
d=sp.symbols('d');R=10*(d-2)*(d-3)/(d*(d+1));T=5*(d-3)/(d+1)
assert sp.simplify(sp.Rational(198,37)-(4+3*T/(R+2))-5*(d-8)*(3*d-25)/(148*(d*d-4*d+5)))==0
assert sp.simplify(2-R/2+3*T/4-3*(d*d+21*d-40)/(4*d*(d+1)))==0
for k,target,expected in [(2,sp.Rational(8),16*(11*d-19)/((d+1)*(9*d-16))),
 (3,sp.Rational(44,3),8*(107*d-203)/(3*(3*d*d+11*d-32))),
 (4,sp.Rational(104,3),16*(381*d-749)/(3*(3*d*d+51*d-112)))]:
 z=3*k/T;den=(R+5)/2+(R-T)*z/2-(R-sp.Rational(5,2))*sp.Rational(k-1,2)
 assert sp.simplify(target-R*(3+2*z)/den-expected)==0
assert sp.simplify(sp.Rational(3,4)*(d-2)*(10/R-1)-9*(d-1)/(2*(d-3)))==0
print("Six symbolic rational identities for dimension-uniform proofs PASS")
for d in [6,7,8,9,10,11,20,50,100,200,1000,10000]:
 for k,bound in [(1,F(198,37)),(2,F(8)),(3,F(44,3)),(4,F(104,3))]:
  assert constants(d,k)[0][0]<=bound
print("48 independent rational dimension/rank control points PASS")
