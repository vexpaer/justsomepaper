from fractions import Fraction as F
from dataclasses import dataclass
import numpy as np
from itertools import product
@dataclass(frozen=True)
class Q:
 a:F=F(0);b:F=F(0)
 def __add__(x,y):
  if not isinstance(y,Q):y=Q(F(y))
  return Q(x.a+y.a,x.b+y.b)
 __radd__=__add__
 def __neg__(x):return Q(-x.a,-x.b)
 def __sub__(x,y):return x+-y if isinstance(y,Q) else x+Q(-F(y))
 def __rsub__(x,y):return -x+y
 def __mul__(x,y):
  if not isinstance(y,Q):y=Q(F(y))
  return Q(x.a*y.a-3*x.b*y.b,x.a*y.b+x.b*y.a)
 __rmul__=__mul__
 def conj(x):return Q(x.a,-x.b)
 def __truediv__(x,y):
  if not isinstance(y,Q):y=Q(F(y))
  a=x*y.conj();d=y.a*y.a+3*y.b*y.b
  return Q(a.a/d,a.b/d)
def M(rows):return np.array([[v if isinstance(v,Q) else Q(F(v)) for v in row] for row in rows],dtype=object)
def scal(A,q):return np.vectorize(lambda x:x*q,otypes=[object])(A)
def diag(v):return M([[v[i] if i==j else 0 for j in range(len(v))] for i in range(len(v))])
I=diag([1]*3);O=diag([0]*3);W=diag([F(5,8),F(1,4),F(1,8)]);Wi=diag([F(8,5),4,8])
s=Q(0,1); R=I-scal(M([[1]*3]*3)@W,2); V=M([[1]*3]*3)@W
A=diag([1,Q(F(4,13),F(5,13)),Q(F(-1,13),F(2,13))]); C=R@A@R;D=A+C
ad=lambda x:Wi @ np.vectorize(lambda q:q.conj(),otypes=[object])(x.T) @ W
E=scal(scal(ad(D)@D,13)-scal(I,4),F(1,23)); Fp=I-E
rho=scal(V,F(5,28))+scal(E-V,F(23,28))
comm=lambda x,y:x@y-y@x
h=lambda x:ad(D)@x+ad(x)@D
P=[diag([int(i==j) for j in range(3)]) for i in range(3)]; QR=[R@p@R for p in P]
def J(i,j):
 x=O.copy();x[i,j]=W[j,j];x[j,i]=-W[i,i];return x
def K(i,j):
 x=O.copy();x[i,j]=s*W[j,j];x[j,i]=s*W[i,i];return x
bs=[J(0,1),J(0,2),K(0,1)]
ell=lambda x:E@h(comm(x,C))@E
L=np.array([[ell(b)[0,k].a for b in bs] for k in range(3)],dtype=object)
def solve(L,b):
 import sympy as S
 return [F(c) for c in S.Matrix(L.tolist()).inv()*S.Matrix(b)]
tr=lambda x:sum((rho@x)[i,i] for i in range(3))
flat=scal(J(0,1),F(-3,5))+scal(J(0,2),F(2,5))+J(1,2)
inputs=[]
# A1, A2, B1 first; A3 real perturbation fourth
for l,n,eta in [(P[0],O,Q(F(-15,17),1)),(P[1],O,Q(F(-9,5),1)),(O,QR[0],Q(F(-15,17),1)),(P[2],O,Q(1))]:
 V=scal(l,eta); N=scal(n,eta);t=E@h(V+N)@E
 X=sum((scal(b,c) for c,b in zip(solve(L,[-t[0,k].a for k in range(3)]),bs)),O)
 assert np.all(E@h(V+N+comm(X,C))@E==O)
 inputs.append((X,V,N))
inputs.append((flat,O,O))
assert tr(ad(D)@P[2])==Q()
def gram(i,j):
 U,V,W=inputs[i];X,Y,Z=inputs[j]
 Mi=V+W+comm(U,C);Mj=Y+Z+comm(X,C)
 J2=comm(U,Z)+comm(X,W)+scal(comm(U,comm(X,C))+comm(X,comm(U,C)),F(1,2))
 out=tr(ad(Mi)@Mj+ad(Mj)@Mi+h(J2)+scal(h(Mi)@Fp@h(Mj)+h(Mj)@Fp@h(Mi),F(13,23)))/2
 assert out.b==0
 return out.a
G=np.array([[gram(i,j) for j in range(5)] for i in range(5)])
K=G[:4,:4]-G[:4,4:]*G[4:,:4]/G[4,4]
print('G',G);print('K',K)
assert G[4,4]==F(1,52)
vv=K[:3,3];lam=K[3,3];Ap=K[:3,:3]-np.outer(vv,vv)/lam
b=np.array([9231,396,1564],dtype=object)
kappa=Ap[0,1]*b[0]*b[1]
assert kappa==Ap[0,2]*b[0]*b[2]==Ap[1,2]*b[1]*b[2] and kappa>0 and lam>0
q=-vv*b/lam
assert list(q)==[F(-84708,773),F(-61776,3865),F(35880,773)]
print('reduced',Ap,'b',b,'kappa',kappa,'q',q)
# exact 4-cycle symmetry, all distinct lists and scalar q labels
x=[-4,1,4,-1];y=[5,3,-5,-3];z=[-1,-4,1,4]
color=lambda x,y,z:sum(qi*vi*vi for qi,vi in zip(q,[x,y,z]))
z4=[color(x[0],y[0],z[0]),color(x[1],y[1],z[1]),color(x[0],y[1],z[2]),color(x[1],y[2],z[3])]
assert len(set(z4))==4
edges=[]
for i,j,k,l in product(range(4),repeat=4):
 if x[i]+y[j]+z[k]==0 and color(x[i],y[j],z[k])==z4[l]:edges.append((i,j,k,l))
print('Z4',z4,'edges',edges)
assert set(edges)=={(i,i,i,i%2) for i in range(4)}|{(i,(i+1)%4,(i+2)%4,2+i%2) for i in range(4)}
# row column constraints force off-diagonal count c; q marginals 2c=h
for h in range(1,101):
 assert [c for c in range(h+1) if 2*c==h and 2*(h-c)==h]==([h//2] if h%2==0 else [])
# incidence matrix x,y,z,q and special tangent column
import sympy as sy
I=sy.zeros(8,12)
for r,e in enumerate(edges):
 for j,i in enumerate(e[:3]):I[r,j*4+i]=1
assert I.rank()==7
# x= -4, y0 5 vs y1 3: derivative difference 4*kappa/b1 * (5-3)*(5+3-4)
assert 4*kappa/b[0]*(5-3)*(5+3-4)!=0
print('PASS')
