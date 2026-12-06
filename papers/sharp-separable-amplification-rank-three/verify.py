"""Integer/ Gaussian-integer regression; theorem proof is analytic."""
import numpy as np
from random import Random
from itertools import combinations
rng=Random(819240)
def zero(n,m): return (np.zeros((n,m),dtype=object),np.zeros((n,m),dtype=object))
def real(x): return (np.array(x,dtype=object),np.zeros(np.shape(x),dtype=object))
def diag(x): return real(np.diag(np.array(x,dtype=object)))
def plus(x,y): return (x[0]+y[0],x[1]+y[1])
def minus(x,y): return (x[0]-y[0],x[1]-y[1])
def mul(x,y): return (x[0]@y[0]-x[1]@y[1],x[0]@y[1]+x[1]@y[0])
def mult(a,x): return tuple(a*z for z in x)
def adj(x): return (x[0].T,-x[1].T)
def outer(x): return mul(x,adj(x))
def hs(x): return int(sum((x[0]**2+x[1]**2).ravel()))
def trp(x,y):
 a,b=mul(x,y)
 assert sum(b.diagonal())==0
 return int(sum(a.diagonal()))
def kro(x,y): return (np.kron(x[0],y[0])-np.kron(x[1],y[1]),np.kron(x[0],y[1])+np.kron(x[1],y[0]))
def block(x,i,j,m): return tuple(z[i*m:(i+1)*m,j*m:(j+1)*m] for z in x)
def ran(n,m): return tuple(np.array([[rng.randrange(-3,4) for _ in range(m)] for i in range(n)],dtype=object) for _ in range(2))
def test(J,c,a,h,exact=None):
 d=len(c[0]);r=len(a);B=mul(c,c);norm=hs(B)*h*h
 U=[mul(c,mul(block(J,i,i,d),c)) for i in range(r)]
 P=[minus(mult(h,B),u) for u in U]
 dlt=[norm-hs(u) for u in U]
 us=[trp(u,p) for u,p in zip(U,P)]
 vs=[h*trp(B,p) for p in P]
 F=sum(x*x*hs(u) for x,u in zip(a,U))
 for i in range(r):
  assert dlt[i]==us[i]+vs[i] and 0<=us[i]<=vs[i]
 for i,j in combinations(range(r),2):
  Y=mul(c,mul(block(J,i,j,d),c))
  g=hs(Y);w=trp(P[i],P[j])
  assert w>=0 and (g+w)**2<=dlt[i]*dlt[j]
  A=us[i]*us[j];C=(vs[i]-w)*(vs[j]-w)
  assert A>=0 and C>=0
  if g*g>A+C: assert (g*g-A-C)**2<=4*A*C
  assert g*g<=hs(U[i])*hs(U[j])
  F+=2*a[i]*a[j]*g
 N=norm*sum(x*x for x in a)
 if r<=2: assert F<=N
 if r==3: assert 3*F<=4*N
 if r>=2: assert 2*F<=r*N
 if exact: assert F*exact[1]==N*exact[0]
 return F,N
for r in (2,3,4,5):
 for d in range(2,11):
  for z in range(5):
   # Scale an entangled rank-one PSD matrix with known product norm 1;
   # add rank-one separable terms whose product norms are their exact traces.
   psi=zero(r*d,1);psi[0][0,0]=1
   psi[1][d+1,0]=1
   h=9327; J=mult(h,outer(psi))
   for _ in range(3):
    x,y=ran(r,1),ran(d,1);v=kro(x,y)
    h+=hs(v);J=plus(J,outer(v))
   test(J,outer(ran(d,1+rng.randrange(d))),[rng.randrange(1,6) for _ in range(r)],h)
def wh(e):
 d=3*e;J=real(np.eye(3*d,dtype=object))
 for i in range(3):
  for j in range(3):
   for k in range(e):
    J[0][i*d+j*e+k,j*d+i*e+k]-=1
 return J
for e in (1,2,3,4):
 J=wh(e)
 for t in range(1,8):
  c=diag([t+i for i in range(e)]*3)
  test(J,c,[1,1,1],1,(4,3))
for d in (2,3,6,8):
 v=zero(2*d,1);v[0][0,0]=1;v[0][d+1,0]=1
 for t in range(1,6):
  c=diag([t,6-t]+[0]*(d-2));test(outer(v),c,[t*t,(6-t)**2],1,(1,1))
for r,d in [(2,3),(3,3),(3,6)]:
 A=[rng.randrange(1,4) for _ in range(r)];B=[rng.randrange(1,4) for _ in range(d)]
 W=diag([x*y for x in A for y in B]); J=outer(ran(r*d,r)); K=outer(ran(r*d,d))
 QT=(J[0].T,J[1].T)
 left=trp(mul(QT,W),mul(K,W))
 right=sum(int((A[i]*A[k]*B[j]*B[l])*(
    (J[0]*K[0]-J[1]*K[1])[i*d+j,k*d+l])) for i in range(r) for k in range(r) for j in range(d) for l in range(d))
 assert left==right
print("Exact PASS: 180 qudit rank-bound cases; 28 qutrit Werner/spectator saturations, 20 qubit Bell saturations, 3 Schmidt trace identities.")
