"""Exact supporting checks for the weighted realization and k=4 phase extremes."""
from fractions import Fraction as F
from itertools import combinations, product, permutations
import sympy as s
checks=0
def check(v):
 global checks
 assert v
 checks+=1
# Paw determinant certificates in Q[t]/(t^3-2t^2-12t+8).
t=s.symbols("t");f=t**3-2*t**2-12*t+8
J=s.Matrix([[0,1,1,1],[1,0,1,0],[1,1,0,0],[1,0,0,0]])
A=t*s.eye(4)-2*J;check(s.expand(A.det()-(t+2)*f)==0)
lo=s.Rational(434017,100000);hi=s.Rational(434018,100000)
check(f.subs(t,lo)<0<f.subs(t,hi));check(lo>4 and hi<5)
v=s.Matrix([0,-1,2,-1]);w=A*v;den=(v.T*w)[0];check(den==6*t+8)
C=A-2*w*w.T/den;check(s.simplify(C-C.T)==s.zeros(4))
D=C.multiply_elementwise(C)/2
P=s.Matrix([[1,0,0],[0,1,0],[0,0,1],[-1,-1,-1]])
pairs=[
 [(-8*t**2+192*t+496,18*t**2+48*t+32),(11808*t**2+23424*t-42624,648*t**2+1872*t-608),(10528*t**2+20864*t-31360,324*t**2+936*t-304)],
 [(t*t+2*t,2),(1264*t*t+3024*t-2080,18*t*t+48*t+32),(207360*t*t+485120*t-379904,648*t*t+1872*t-608),(6240256*t*t+14606336*t-11497472,2592*t*t+7488*t-2432)]]
for M,ps in zip([P.T*(A-D)*P,A+D],pairs):
 for k,(num,de) in enumerate(ps,1):
  num0,den0=s.fraction(s.factor(M[:k,:k].det()))
  check(s.rem(num0*de-den0*num,f,t)==0)
  for p in (num,de):
   coeff=s.Poly(p,t)
   bound=sum(c*(4 if c>=0 else 5)**i[0] for i,c in coeff.terms())
   check(bound>0)
# Reflection identity for any symmetric A, using its generalized inverse on range:
# C=A(I-2 v v^T A/(v^TAv)) and the right factor squares to identity.
T=s.eye(4)-2*v*w.T/den
check((T*T-s.eye(4)).applyfunc(s.factor)==s.zeros(4))
check((A*T-C).applyfunc(s.factor)==s.zeros(4))
# Diamond: use squared column coordinates, prove exact D0 and signs.
f2=t*t-2*t-16;b=4/t;hc=(t-1)*b*b/(1+b*b);lc=(t-1)/(1+b*b)
H=s.Matrix([(t+2)/2,(t+2)/2,0,0]);L=s.Matrix([0,0,t/2,t/2]);G=s.Matrix([hc,hc,lc,lc])
D0=H*G.T+G*H.T+L*L.T
def modzero(z,f):
 n,d=s.fraction(s.cancel(z));return s.rem(n,f,t)==0
ideal=s.Matrix([[t+6,t+6,t+4,t+4],[t+6,t+6,t+4,t+4],[t+4,t+4,t/2+4,t/2+4],[t+4,t+4,t/2+4,t/2+4]])
for i,j in product(range(4),repeat=2):check(modzero(D0[i,j]-ideal[i,j],f2))
check(s.expand((2*t+4)*(3*t/2+4)-t*t)==2*t*t+14*t+16)
# Exact symbolic tetrahedral Hodge identities with sum-one normalization deferred.
x,y,z=s.symbols("x y z");u=[x,y,z,-x-y-z];S2=sum(v*v for v in u);S4=sum(v**4 for v in u)
def parity(i):
 return (-1)**sum(i[a]>i[b] for a,b in combinations(range(len(i)),2))
B=s.zeros(4)
for i,j in combinations(range(4),2):
 l,m=[k for k in range(4) if k not in (i,j)]
 B[i,j]=parity([i,j,l,m])*(u[m]-u[l]);B[j,i]=-B[i,j]
check(B*s.ones(4,1)==s.zeros(4,1))
check(s.expand(sum(v*v for v in B)-8*S2)==0)
check(s.expand(sum(v**4 for v in B)-8*S4-6*S2*S2)==0)
for i in range(4):check(s.expand(sum(B[i,j]**2 for j in range(4))-3*S2+4*u[i]**2)==0)
check(s.expand(sum((sum(B[i,j]**2 for j in range(4))-2*S2)**2 for i in range(4))-16*S4+4*S2*S2)==0)
for m in (1,2,3):
 val=F((4-m)**2,16*m)+F(m*m,16*(4-m))
 check(val==(F(1,4) if m==2 else F(7,12)))
check(F(1,8)*F(1,4)+F(7,32)==F(1,4));check(F(1,8)*F(7,12)+F(7,32)==F(7,24))
# Exact 4-cycle and triangle branch expansions.
e=s.symbols("e");a=((6-e)-12/(6-e))/2
check(s.series(6*(1-(a-1)**2),e,0,3).removeO()==8*e-s.Rational(7,3)*e**2)
check(s.expand(8*(1-(1-e/2)**2))==8*e-2*e**2)
# Rational Hodge grid identities and fourth-sum extrema.
for x,y,z in product(range(-8,9),repeat=3):
 u=[x,y,z,-x-y-z];S2=sum(v*v for v in u);S4=sum(v**4 for v in u)
 if not S2:continue
 check(F(1,4)*S2*S2<=S4<=F(7,12)*S2*S2)
 b=[sum((u[l]-u[m])**2 for l,m in combinations([q for q in range(4) if q!=i],2)) for i in range(4)]
 check(sum(b)==8*S2)
 check(sum((v-2*S2)**2 for v in b)==16*S4-4*S2*S2)
 check(sum((u[l]-u[m])**4 for l,m in permutations(range(4),2))==8*S4+6*S2*S2)
# Weighted-square cancellation over rational factors; p normalized unnecessary.
# X chosen weighted-orthogonal, with three columns from disjoint weighted oscillations.
p=[F(1),F(1),F(2),F(2)];X=[[F(1),0,F(2)],[-F(1),0,F(2)],[0,F(1),-F(1)],[0,-F(1),-F(1)]]
for i,j in combinations(range(3),2):check(sum(p[u]*X[u][i]*X[u][j] for u in range(4))==0)
for perm in permutations(range(3)):
 Y=[[row[i] for i in perm] for row in X]
 D0=[[sum(X[u][i]**2*Y[v][i]**2 for i in range(3)) for v in range(4)] for u in range(4)]
 for signs in product([-1,1],repeat=3):
  vals=[[sum(signs[i]*X[u][i]*Y[v][i] for i in range(3))**2 for v in range(4)] for u in range(4)]
  for j in range(4):
   check(sum(p[u]*(vals[u][j]-D0[u][j]) for u in range(4))==0)
   check(sum(p[u]*(vals[j][u]-D0[j][u]) for u in range(4))==0)
# GF(16) Walsh orthogonality, independent scalars 1,2,4,8 and even products.
def mul(a,b):
 v=0
 while b:
  if b&1:v^=a
  b>>=1;a<<=1
  if a&16:a^=19
 return v
def trace(a):
 v=a
 for _ in range(3):a=mul(a,a);v^=a
 check(v in (0,1));return v
for i in range(1,16):
 W=[[(-1)**trace(mul(i,mul(a,b))) for b in range(16)] for a in range(16)]
 for a,b in product(range(16),repeat=2):check(sum(W[a][j]*W[b][j] for j in range(16))==16*(a==b))
for seq in product([1,2,4,8],repeat=4):
 i=0
 for x in seq:i^=x
 check((i==0)==all(seq.count(q)%2==0 for q in (1,2,4,8)))
print("PASS",checks,"exact symbolic/rational/finite-field assertions")
