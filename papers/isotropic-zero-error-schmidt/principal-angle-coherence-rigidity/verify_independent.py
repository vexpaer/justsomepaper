from fractions import Fraction as F
from itertools import product
import random, sympy as s
from math import comb
random.seed(2508)
I=s.eye(2);X=s.Matrix([[0,1],[1,0]]);Y=s.Matrix([[0,-s.I],[s.I,0]]);Z=s.diag(1,-1)
pauli=[I,X,Y,Z]
ops=[s.kronecker_product(*[pauli[k] for k in z]) for z in product(range(4),repeat=3)]
weights=[sum(k>0 for k in z) for z in product(range(4),repeat=3)]
J=s.kronecker_product(Y,Y,Y)
def tr(M):return s.trace(M)
def sq(x):return s.expand(x*s.conjugate(x))
def sectors(M):
 c=[tr(A*M) for A in ops]
 return [s.expand(sum(sq(c[i]) for i,j in enumerate(weights) if j==k)) for k in range(4)]
def Ufun():
 U=s.eye(8)
 for _ in range(5):
  i,j=random.sample(range(8),2);a,b=random.choice([(s.Rational(3,5),s.Rational(4,5)),(s.Rational(5,13),s.Rational(12,13)),(s.Rational(4,5),s.I*s.Rational(3,5))])
  r=s.eye(8);r[i,i]=r[j,j]=a;r[i,j]=b;r[j,i]=-s.conjugate(b);U=U*r
 return U
checks=0
def ck(p):
 global checks
 assert p
 checks+=1
def K(j,l):return sum((-1)**i*3**(j-i)*(comb(l,i) if i<=l else 0)*(comb(3-l,j-i) if j-i<=3-l else 0) for i in range(j+1))
for m in range(65):
 A=Ufun();u=A[:,0]
 v=A[:,1] if m%2==0 else Ufun()[:,0]
 R=u*u.conjugate().T;S=v*v.conjugate().T;B=u*v.conjugate().T
 O=s.expand(tr(R*S));T=s.expand(tr(R*J*S.conjugate()*J))
 sp=sectors(R+S);sm=sectors(R-S);sb=sectors(B);sr=sectors(R);ss=sectors(S)
 C=[(sp[j]-sm[j])/4 for j in range(4)]
 ck(sr[2]==ss[2]==3);ck(sr[1]+sr[3]==ss[1]+ss[3]==4)
 ck(C[2]==4*(O+T)-1);ck(C[3]==4*(O-T)-C[1]);ck(O>=0 and O<=1 and T>=0)
 for j in range(4):ck(sb[j]==sum(K(j,l)*C[l] for l in range(4))/8)
 dif=-(100*(4+sm[1])-131*(sm[3]+sp[2])-514*sp[3])+400*sb[0]-524*sb[2]-2056*sb[3]
 ck(s.simplify(dif+745*sm[1]+2980*(1-O)+4032*T)==0)
 ck(dif<=0)
 if m%2==0:ck(O==0 and dif<=-2980)
# Exact proof z domination for rest fractions: for rho<=1/41, q= (2980-14-9920 rho)/16448,
# q satisfies q^2-(3rho/4)q-rho>0, monotonic use endpoint.
r=F(1,41);q=(2980-14-9920*r)/16448
ck(q>0);ck(q*q-F(3,4)*r*q-r>0)
# compare all r<=1/41 with root upper via monotone coefficients and q lower
for k in range(10000):
 x=F(k,410000)
 ck(q*q-F(3,4)*x*q-x>0)
 ck(2980-9920*x-16448*q>=14)
# Test exact trace-cancellation bound for scalar rational weighted examples;
# 3+2+1 weights with phases all real; max coefficient squared vs sum rest.
for a in range(1,20):
 for b in range(0,a+1):
  c=a-b
  ck(a*a<=2*(b*b+c*c))
# Bell target previous witnesses with rational interval
lo=F(74767439,10**8);hi=F(74767440,10**8)
ck(16*lo**4<5<16*hi**4)
A1lo=320*lo**3*(1-hi); A3hi=320*hi*(1-lo)**3;A4hi=80*(1-lo)**4
psi=100*A1lo-131*A3hi-514*A4hi
U=F(1988779,745);V=F(758752,221)
ck(psi>U+F(9,196)*(V-U))
ck(psi>U+F(3,16)*(2700-U)+F(1,26)*(V-U))
print('exact assertions',checks,'Bell lower',float(psi))
