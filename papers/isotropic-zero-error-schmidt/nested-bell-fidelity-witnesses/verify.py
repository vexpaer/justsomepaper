"""Independent exact arithmetic checks of the nested Bell witness and diagonal extremizers.
No numerical eigensolver, floating thresholds, or Lean claim.
"""
from fractions import Fraction as F
from random import Random

def parameters(a,d,k,u,v):
    l,r=divmod(k,a); delta=F(r,a)
    if r==0:return u+v*F(l,d),None,None
    if l==0:return delta*(u+v/F(d)),None,None
    A=u+v*F(l,d); D=delta*(u+v/F(d)); C2=(v/F(d))**2*l*delta
    return A,D,C2

def le_top(z,params):
    A,D,C2=params
    if D is None:return z<=A
    # characteristic of a real symmetric two-by-two matrix; if left of midpoint automatic
    return 2*z<=A+D or (2*z-A-D)**2<=(A-D)**2+4*C2

checks=0
# Each t yields an exact exposed point without irrational arithmetic:
# y/x=sqrt(l*delta)*t and x²+y²=1.
for a in range(2,13):
 for d in range(2,13):
  for k in range(a,a*d):
   l,r=divmod(k,a)
   if not r:continue
   delta=F(r,a)
   for n in range(1,10):
    t=F(1,l*n);den=1+l*delta*t*t;xx=1/den;yy=l*delta*t*t/den;cross=2*l*delta*t/den
    q=xx+delta*yy;b=(l*xx+delta*yy+cross)/d;p=(l*xx+yy+cross)/d
    q0=F(l+delta**2,l+delta)
    u=(delta-l+1/t-l*delta*t)/(1-delta);v=F(d)
    A,D,C2=parameters(a,d,k,u,v); z=u*q+v*b
    assert q0<=q<1 and u>=0 and p==b+(1-q)/d and d*b>q and b>q*p
    assert z>=A and z>=D and (z-A)*(z-D)==C2
    assert b<=F(k,a*d) and ((n==1)==(b==F(k,a*d)))
    checks+=1
# Test arbitrary complex Gaussian integer rank-factor matrices via exact integer real/imag products.
def cmul(x,y):return x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def cadd(xs):return tuple(map(sum,zip(*xs)))
def norm(x):return x[0]**2+x[1]**2
rng=Random(122913)
for case in range(1800):
 a=rng.randrange(2,7);d=rng.randrange(2,7);N=a*d;k=rng.randrange(1,N+1)
 U=[[(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(k)] for _ in range(N)]
 V=[[(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(N)] for _ in range(k)]
 X=[[cadd([cmul(U[i][l],V[l][j]) for l in range(k)]) for j in range(N)] for i in range(N)]
 S=sum(norm(x) for row in X for x in row)
 if S==0:continue
 q=F(sum(norm(cadd([X[i*d+j][i*d+l] for i in range(a)])) for j in range(d) for l in range(d)),a*S)
 b=F(norm(cadd([X[i][i] for i in range(N)])),a*d*S)
 for _ in range(3):
  u=F(rng.randrange(0,25),rng.randrange(1,10));v=F(rng.randrange(0,25),rng.randrange(1,10))
  assert le_top(u*q+v*b,parameters(a,d,k,u,v)),(a,d,k,u,v,q,b)
  checks+=1
# Box inequalities and exact rational witness
A,D,C2=parameters(2,8,5,F(75),F(56))
assert A==89 and D==41 and C2==49 and (90-A)*(90-D)==C2
lower=75*F(98,100)+56*F(98,100)*F(67,100)**3
upper=F(993,1000)*F(68,100)**3
assert lower==F(9000587344,100000000)>90
assert upper==F(312230976,10**9)<F(5,16)
assert F(68,100)<F(7202937,10**7)
checks+=4
print("EXACT CHECKS PASSED:",checks)
print("Box lower witness:",lower,"joint upper:",upper)
