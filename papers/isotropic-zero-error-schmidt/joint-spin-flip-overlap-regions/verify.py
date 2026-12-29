"""Exact overlap constructions, principal block spectra and three witness bounds."""
from fractions import Fraction as F
from random import Random
import sympy as sp
checks=0
def chk(x):
 global checks
 assert bool(x)
 checks+=1
rng=Random(20261230)
def legs(i):
 t=F(i,29)
 return (1-t*t)/(1+t*t),2*t/(1+t*t)
def M(v):return sp.Matrix([sp.Rational(x) for x in v])
def proj(v):return v*v.T
# Rational exact constructions for arbitrary target probabilities from dense Pythagorean choices.
for i in range(0,30,2):
 for j in range(0,30,2):
  A,A2=legs(i);B,B2=legs(j);rho=A*B+A2*B2;delta=A*B2-A2*B
  q=M([A,A2]);q2=M([B,B2]);w=M([1,0]);z=q-q2
  T=sp.eye(2) if z==sp.zeros(2,1) else sp.eye(2)-2*z*z.T/(z.T*z)[0]
  chk(T*T.T==sp.eye(2));chk(T*q==q2)
  chk((proj(w)*proj(q)).trace()==A*A);chk((proj(w)*proj(q2)).trace()==B*B)
  # Kramers pair block; first pair q1,Tq2 and second q2,Tq1.
  T=sp.Matrix([[0,-1,0,0],[1,0,0,0],[0,0,0,-1],[0,0,1,0]])
  a=-delta
  q1=M([1,0,0,0]);q2=M([0,rho,a,0]);aux=M([0,a,-rho,0])
  p1=M([A,0,0,-A2]);p2=A*q2+A2*aux
  Q=proj(q1)+proj(q2);P=proj(p1)+proj(p2);Qt=T*Q*T.T
  chk(T*T==-sp.eye(4));chk(Q*Q==Q);chk(P*P==P)
  chk((P*Q).trace()==2*A*A);chk((P*Qt).trace()==2*B*B)
  chk((proj(p1)*Q).trace()==A*A);chk((proj(p1)*Qt).trace()==B*B)
  # test exact principal block eigen polynomial at rational directions
  if (i+j)%9==0:
   c,d=rng.randint(-8,8),rng.randint(-8,8);H=c*(Q+Qt)+d*(Q-Qt);z=sp.symbols('z')
   poly=((z-c)**2-c*c*rho*rho-d*d*(1-rho*rho))**2
   chk(sp.expand(poly-H.charpoly(z).as_expr())==0)
print("canonical overlap checks",checks,flush=True)
# Rational direct Pauli identities verified by arbitrary rational projectors on 2,3 qubits:
I=sp.eye(2);X=sp.Matrix([[0,1],[1,0]]);Y=sp.Matrix([[0,-sp.I],[sp.I,0]]);Z=sp.diag(1,-1);pauli=[I,X,Y,Z]
from itertools import product
def kron(xs):return sp.kronecker_product(*xs)
def randomP(D,r):
 P=sp.diag(*([1]*r+[0]*(D-r)))
 for _ in range(6):
  i,j=rng.sample(range(D),2);a,b=legs(rng.randrange(1,29));u=rng.choice([1,sp.I,-1,-sp.I])
  U=sp.eye(D);U[i,i]=U[j,j]=sp.Rational(a);U[i,j]=sp.Rational(b)*u;U[j,i]=-sp.Rational(b)*sp.conjugate(u)
  P=(U*P*U.H).applyfunc(sp.expand)
 return P
for n in (2,3):
 D=2**n;T=kron([sp.I*Y]*n);ops=[(sum(i!=0 for i in word),kron([pauli[i] for i in word])) for word in product(range(4),repeat=n)]
 for j in range(8):
  r=rng.randrange(1,D);s=rng.randrange(1,D);P=randomP(D,r);Q=randomP(D,s)
  Pt=T*P.conjugate()*T.H;Qt=T*Q.conjugate()*T.H
  def tp(A,B):return sp.expand(sum(A[i,j]*B[j,i]for i in range(D)for j in range(D) if A[i,j]!=0 and B[j,i]!=0))
  uv=tp(P,Q);vv=tp(P,Qt)
  xs=[sum(tp(P,W)*tp(Q,W) for k,W in ops if k==a) for a in range(1,n+1)]
  E=sum(xs[a-1] for a in range(2,n+1,2));O=sum(xs[a-1] for a in range(1,n+1,2))
  chk(sp.simplify(E-D*(uv+vv)/2+r*s)==0)
  chk(sp.simplify(O-D*(uv-vv)/2)==0)
  c,d=rng.randint(-8,8),rng.randint(-8,8)
  chk(sp.simplify(c*E+d*O-(D*tp(P,c*(Q+Qt)+d*(Q-Qt))/2-c*r*s))==0)
print("Pauli identities checked",checks,flush=True)
# exact polygon combinatorics, including affine complements and Minkowski truncated square.
for D in (4,8,16,32):
 for r in range(D//2+1):
  for s in range(r,D//2+1):
   for i in range(2*r+1):
    for j in range(2*r+1):
     u,v=F(i,2),F(j,2)
     if D in (8,32) and r==s and r%2:
      a=max(F(0),u-(r-1));b=max(F(0),v-(r-1))
      if u+v<=2*r-1:chk(a+b<=1 and 0<=u-a<=r-1 and 0<=v-b<=r-1)
# Witness conditions, target interval and improved bounds.
def bound(a,b,c):
 K=F(4*c*(a+b),a+b+c)
 chk(0<a<=b and a+b<=c<=3*(a+b))
 chk(K<=4*(a+b)*(2-F(b,a)))
 chk(8*(a+b)-4*F(b*b-a*a,a)>=0)
 chk(8*(a+b)-2*K-8*F(b*b-a*a,a)>=0)
 return max(37*a-3*b-K,36*a-4*b-c)
lo,hi=F(74767439,10**8),F(74767440,10**8)
chk((2*lo)**4<5<(2*hi)**4)
def target(a,b,c):
 return a*320*lo**3*(1-hi)-b*320*hi*(1-lo)**3-c*80*(1-lo)**4
U=bound(20,24,107);chk(U==F(82036,151));chk(target(20,24,107)>548)
chk(F(548-U,720-U)==F(178,6671));chk((548-U)/(16*127)==F(89,38354));chk((548-U)/(16*107)==F(89,32314))
U=bound(20,26,105);chk(U==F(80642,151));chk(target(20,26,105)>F(540975,1000));chk((F(540975,1000)-U)/(720-U)>F(1,27))
U=bound(30,40,140);chk(U==F(2410,3));chk(target(30,40,140)>F(813294,1000))
chk((F(813294,1000)-U)/2720>F(1,274));chk((F(813294,1000)-U)/2240>F(1,225))
print('PASS',checks,'exact rational/Gaussian/symbolic assertions')
