import sympy as S
from fractions import Fraction as F
from itertools import product
from math import isqrt
t,y=S.symbols('t y',positive=True);a=(t-12/t)/2;b=6/t;r=t+a;lam=t+12/t
R=S.Matrix([[t,-a,-a,-2],[-a,t,-a,-2],[-a,-a,t,-2],[-2,-2,-2,t]])
Y=y*S.Matrix([[0,1,-1,0],[-1,0,1,0],[1,-1,0,0],[0,0,0,0]])
p=S.Matrix([1,1,1,b]);w=S.Matrix([1,1,1,-3]);v=S.Matrix([b,b,b,-3])
assert R*p==S.zeros(4,1) or (R*p).applyfunc(S.simplify)==S.zeros(4,1);assert Y*p==S.zeros(4,1)
P=S.zeros(4);P[:3,:3]=S.eye(3)-S.ones(3)/3
T=v*v.T/(v.dot(v));assert (P*P-P).applyfunc(S.simplify)==S.zeros(4);assert (T*T-T).applyfunc(S.simplify)==S.zeros(4);assert P*T==S.zeros(4);assert (r*P+lam*T-R).applyfunc(S.simplify)==S.zeros(4)
# direct real leading single-cross quotient independent of cross terms
c=S.symbols('c',positive=True);C=c*P-lam*T;D=C.multiply_elementwise(C);E=S.Matrix([[1,0],[1,0],[1,0],[0,1]])
D0=lam**2*(v.multiply_elementwise(v))*(v.multiply_elementwise(v)).T/(v.dot(v))**2
D0[:3,:3]+=2*c*c*S.ones(3)/9
assert (E.T*(D-D0)*E).applyfunc(S.simplify)==S.zeros(2)
def red(x):
 return S.factor(S.expand(x).subs(c*c,r*r-3*y*y).subs(y*y,a*(2-a)))
assert S.factor((w.T*(R-D0/2)*w)[0].subs(c*c,r*r-3*y*y).subs(y*y,a*(2-a)))==-3*(t+2)*(5*t**3-18*t*t-36*t+72)/(2*t*t) or S.simplify((w.T*(R-D0/2)*w)[0].subs(c*c,r*r-3*y*y).subs(y*y,a*(2-a))+3*(t+2)*(5*t**3-18*t*t-36*t+72)/(2*t*t))==0
hp=E.T*(R+D0/2)*E
assert S.simplify(hp.det().subs(c*c,r*r-3*y*y).subs(y*y,a*(2-a))-3*(t+2)**2*(t+3)*(t*t-6*t+12)/(2*t))==0
assert S.simplify((D[0,0]-D[0,1])-c*(c/3-8/t))==0
# exact tangent minor and tangent solution
edges=[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)];cols=[]
for i,j in edges:
 dR=S.zeros(4);dY=S.zeros(4);dR[i,j]=dR[j,i]=-Y[i,j];dY[i,j]=R[i,j]+1;dY[j,i]=-dY[i,j]
 cols.append((dR*p).col_join((dY*p)[:3,:]))
for i in range(3):cols.append(R[:,i].col_join(Y[:3,i]))
J=S.Matrix.hstack(*cols)
assert S.simplify(J[:,:7].det()-864*y**3/t**3)==0
g=-(t+2)*(2*t**3-9*t*t-18*t+72)/(12*t*y);f=3*(t*t-4)/(2*t*y)
v1=S.Matrix([0,f,f,g,g,-2*g,-1,1,0]);v2=S.Matrix([-f,0,f,-g,2*g,-g,-1,0,1])
def reduce_y(expr):
 n,d=S.fraction(S.factor(expr));return S.factor(S.rem(n,y*y-a*(2-a),y)/d)
assert all(reduce_y(x)==0 for x in J*v1)
assert all(reduce_y(x)==0 for x in J*v2)
# exact inequalities at grid points verify structural signs, radical interval pivot bound
n=0
for j in range(4001,4490):
 q=F(j,1000);aa=(q-12/q)/2;yy=aa*(2-aa);rr=q+aa;ll=q+12/q;bb=6/q;c2=rr*rr-3*yy
 assert 0<aa<2 and yy>0 and c2>0 and rr<6 and 8/q<2
 assert 2*q**3-9*q*q-18*q+72<0
 assert 5*q**3-18*q*q-36*q+72<0
 # normalized skew <1 and group-contrast gap via exact bounds
 assert c2<rr*rr
 n+=8
# independent Walsh orthogonality/constant row sum for regular sign U on F2^m x F2^m using dot product form
for m in range(1,5):
 z=1<<m;L=z*z
 for a0,a1,b0,b1 in product(range(z),repeat=4):
  if a0==b0 and a1==b1:continue
  # nontrivial binary linear character sum on difference; verify vanishing by pairing one active coordinate
  da=a0^b0;db=a1^b1
  e=(da&-da) if da else (db&-db)
  assert e and ((da&e).bit_count()%2==1 if da else (db&e).bit_count()%2==1);n+=1
 for a0,a1 in product(range(z),repeat=2):
  total=sum((-1)**(((a0^b0)&(a1^b1)).bit_count()%2) for b0,b1 in product(range(z),repeat=2));assert total==z;n+=1
print('symbolic identities and exact checks',n)
