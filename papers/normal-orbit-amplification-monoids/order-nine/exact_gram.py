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

def setup(l,n,eta):
 V=scal(l,eta); N=scal(n,eta);t=E@h(V+N)@E
 X=sum((scal(b,c) for c,b in zip(solve(L,[-t[0,k].a for k in range(3)]),bs)),O)
 assert np.all(E@h(V+N+comm(X,C))@E==O)
 return X,V,N
def gram(i,j):
 U,V,W=inputs[i];X,Y,Z=inputs[j]
 Mi=V+W+comm(U,C);Mj=Y+Z+comm(X,C)
 J2=comm(U,Z)+comm(X,W)+scal(comm(U,comm(X,C))+comm(X,comm(U,C)),F(1,2))
 out=tr(ad(Mi)@Mj+ad(Mj)@Mi+h(J2)+scal(h(Mi)@Fp@h(Mj)+h(Mj)@Fp@h(Mi),F(13,23)))/2
 assert out.b==0
 return out.a

for i in range(3):print('response',i,tr(ad(D)@P[i]),tr(ad(D)@QR[i]))
inputs=[setup(P[0],O,Q(F(-15,17),1)),setup(P[1],O,Q(F(-9,5),1)),setup(O,QR[0],Q(F(-15,17),1)),setup(O,QR[1],Q(F(-9,5),1)),setup(P[2],O,Q(1)),setup(P[2],O,Q(0,1)),setup(O,QR[2],Q(1)),setup(O,QR[2],Q(0,1)),(flat,O,O)]
G=np.array([[gram(i,j) for j in range(9)] for i in range(9)])
K=G[:8,:8]-G[:8,8:]*G[8:,:8]/G[8,8]
import sympy as S
K=S.Matrix(K.tolist())
print('K');print(K)
print('zero block',K[4:,4:])
print('cross',K[:4,4:]);print('null cross',K[:4,4:].nullspace())

# compute extra normal directions by projecting onto tracezero
norm=[]
for i,ln in enumerate([(P[0],O),(P[1],O),(O,QR[0]),(O,QR[1])]):
 l,n=ln;d=tr(E@h(l+n)@E).a
 V=scal(l,1/d);N=scal(n,1/d);t=E@h(V+N)@E;t=t-scal(E,tr(t))
 X=sum((scal(b,c) for c,b in zip(solve(L,[-t[0,k].a for k in range(3)]),bs)),O)
 assert np.all(E@h(V+N+comm(X,C))@E==E)
 norm.append((X,V,N))
inputs=inputs[:-1]+norm+[(flat,O,O)]
G=np.array([[gram(i,j) for j in range(13)] for i in range(13)])
K=S.Matrix((G[:12,:12]-G[:12,12:]*G[12:,:12]/G[12,12]).tolist())
print('normal cross',K[4:8,8:12])
print('null-cross A3',[45*K[4,i]+K[5,i] for i in range(8,12)])
print('null-cross B3',[45*K[6,i]+K[7,i] for i in range(8,12)])
assert all(45*K[4,i]+K[5,i]==0 for i in range(3))
assert G[12,12]==F(1,52)
assert tr(ad(D)@P[2])==Q()
# Independent unpolarized expansion of the second derivative after flat minimization.
def direct_second(coeffs):
    U=sum((scal(inputs[j][0],c) for j,c in enumerate(coeffs)),O)
    V=sum((scal(inputs[j][1],c) for j,c in enumerate(coeffs)),O)
    N=sum((scal(inputs[j][2],c) for j,c in enumerate(coeffs)),O)
    U=U-scal(flat,sum(G[12,j]*c for j,c in enumerate(coeffs))/G[12,12])
    D1=V+N+comm(U,C)
    D2=comm(U,N)+scal(comm(U,comm(U,C)),F(1,2))
    A1=h(D1)
    A2=h(D2)+ad(D1)@D1
    out=tr(A2+scal(A1@Fp@A1,F(13,23)))
    assert out.b==0
    return out.a
unit=[[int(i==j) for i in range(12)] for j in range(12)]
for i in range(12):
    assert direct_second(unit[i])==K[i,i]
    for j in range(i+1,12):
        assert direct_second([a+b for a,b in zip(unit[i],unit[j])])==K[i,i]+K[j,j]+2*K[i,j]
print('PASS 78 direct unpolarized Gram identities')
from itertools import product
x=[-1,1,-2];y=[-4,-7,-6];z=[5,6,8]
b=[5015,215,850]
a=[45*K[4,i]+K[5,i] for i in range(8,11)]
v=[K[4,i]*b[i] for i in range(3)]
lam=45*45*K[4,4]+2*45*K[4,5]+K[5,5]
assert a==[F(-195,28),F(39,14),F(65,7)] and lam==F(1755,7)
assert v==[F(5,3332)*5015,F(1,196)*215,-F(25,6664)*850]
kappa=K[0,1]*b[0]*b[1]
assert kappa==K[0,2]*b[0]*b[2]==K[1,2]*b[1]*b[2]>0
edges=[(i,j,k) for i,j,k in product(range(3),repeat=3) if x[i]+y[j]+z[k]==0]
assert set(edges)=={(i,i,i) for i in range(3)}|{(i,(i+1)%3,(i+2)%3) for i in range(3)}
def fun(e):return sum(a[i]*u[e[i]]+v[i]*u[e[i]]**2 for i,u in enumerate([x,y,z]))
es=sorted(edges,key=fun)
assert es==[(0,1,2),(2,2,2),(1,1,1),(0,0,0),(1,2,0),(2,0,1)]
theta1=(fun(es[1])+fun(es[2]))/2;theta2=(fun(es[3])+fun(es[4]))/2
c=-theta2/lam
print('theta1',theta1,'theta2',theta2,'c',c)
psi={1:theta1-theta2,0:0,-1:0}
labels=[1,1,0,0,-1,-1]
for e,w0 in zip(es,labels):
 f=fun(e)-theta2
 assert psi[w0]==(psi[1] if e[2]==2 else 0)
 vals={w:w*f-psi[w] for w in psi}
 assert all(vals[w]-vals[w0]>=F(239,196) for w in psi if w!=w0)
 print('edge',e,'F',fun(e),'color',w0,'strict dual gap',min(vals[w]-vals[w0] for w in psi if w!=w0))
assert sum(x+y+z)==0
assert c==F(73,1638) and theta1==F(-17103,392) and theta2==F(-1095,98)
for h in range(1,1001):
 assert [u for u in range(h+1) if 2*u==h]==([h//2] if h%2==0 else [])
I=S.zeros(6,9)
for j,e in enumerate(edges):
 for i,k in enumerate(e):I[j,i*3+k]=1
assert I.rank()==5
assert 4*kappa/b[0]*(y[0]-y[1])*(y[0]+y[1]+x[0])!=0
print('PASS order-nine color certificate')

