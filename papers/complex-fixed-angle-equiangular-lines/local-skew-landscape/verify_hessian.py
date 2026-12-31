import sympy as s
t=s.symbols('t',positive=True);a=(t-12/t)/2; y=s.sqrt(a*(2-a));b=6/t
E=[(0,1),(0,2),(1,2),(0,3),(1,3),(2,3)]
c=[1-a]*3+[-1]*3;z=[y,-y,y,0,0,0]
R=s.eye(4)*t;Y=s.zeros(4)
for ij,x,v in zip(E,c,z):
 i,j=ij;R[i,j]=R[j,i]=x-1;Y[i,j]=v;Y[j,i]=-v
p=s.Matrix([1,1,1,b]);p1=s.Matrix([0,1,-1,0])
f=3*(t*t-4)/(2*t*y);g=-(t+2)*(2*t**3-9*t*t-18*t+72)/(12*t*y)
v=s.Matrix([f,f,0,2*g,-g,-g])
# from known directions first minus second: (f,f,0,2g,-g,-g)
def mats(theta):
 A=s.zeros(4);B=s.zeros(4)
 for (i,j),c0,z0,u in zip(E,c,z,theta):
  A[i,j]=A[j,i]=-z0*u;B[i,j]=c0*u;B[j,i]=-c0*u
 return A,B
def eq(A,B,p):return (A*p).col_join((B*p)[:3,0])
dR,dY=mats(v);assert all(s.simplify(x)==0 for x in eq(dR,dY,p)+eq(R,Y,p1))
J=s.Matrix.hstack(*[eq(*mats([int(i==j) for i in range(6)]),p) for j in range(6)],eq(R,Y,s.Matrix([1,0,0,0])))
# second derivative forcing
d2R=s.zeros(4);d2Y=s.zeros(4)
for (i,j),c0,z0,u in zip(E,c,z,v):
 d2R[i,j]=d2R[j,i]=-c0*u*u;d2Y[i,j]=-z0*u*u;d2Y[j,i]=z0*u*u
rhs=-(eq(d2R,d2Y,p)+2*eq(dR,dY,p1)).applyfunc(s.simplify)
print('solving',flush=True)
sol=J.inv()*rhs
sol=sol.applyfunc(s.simplify)
print('solved exact Jacobian system',flush=True)
uR,uY=mats(sol[:6]);d2R+=uR;d2Y+=uY
# K^2 derivative from v^T R v/det R using derivative product; d/ds = local path derivative
D0=R[:3,:3];D1=dR[:3,:3];D2=d2R[:3,:3]
def ax(M):return s.Matrix([M[1,2],-M[0,2],M[0,1]])
w0,w1,w2=map(ax,[Y,dY,d2Y])
N0=(w0.T*D0*w0)[0]
N1=(2*w1.T*D0*w0+w0.T*D1*w0)[0]
N2=(2*w2.T*D0*w0+2*w1.T*D0*w1+4*w1.T*D1*w0+w0.T*D2*w0)[0]
Di=D0.inv();det=D0.det();tr=s.trace(Di*D1);tr2=s.trace(Di*D2-Di*D1*Di*D1)
k1=s.simplify((N1-N0*tr)/det)
k2=s.factor((N2-2*N1*tr+N0*(tr**2-tr2))/det)
print('K1',k1,'K2',k2,flush=True)
from math import comb
P=4*t**7-36*t**6-39*t**5+696*t**4+288*t**3-5328*t**2-1296*t+15552
expected=2*t*P/(27*(t-2)**3*(t+2)*(t*t-12))
assert s.simplify(k1)==0 and s.simplify(k2-expected)==0
assert all(s.simplify(v)==0 for v in J*sol-rhs)
x=s.symbols('x');Q=s.Poly(P.subs(t,4+x/2),x)
bern=[sum(Q.nth(i)*s.Rational(comb(j,i),comb(7,i)) for i in range(j+1)) for j in range(8)]
assert all(x<0 for x in bern)
print('exact second derivative',expected,'Bernstein',bern,'PASS')
