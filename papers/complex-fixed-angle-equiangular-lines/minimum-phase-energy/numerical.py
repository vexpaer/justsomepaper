"""Supplementary quartic optimization and exact nonlinear fan reconstruction.
Numerical agreement below k=7 is not a proof."""
import numpy as np
from scipy.linalg import null_space
from scipy.optimize import minimize, brentq
from itertools import combinations
rng=np.random.default_rng(20261230)
for n in range(5,13):
 E=list(combinations(range(n),2));m=len(E);D=np.zeros((n,m));A=D.copy()
 for j,(u,v) in enumerate(E):D[u,j]=1;D[v,j]=-1;A[u,j]=A[v,j]=1
 V=null_space(D);d=V.shape[1]
 def fun(x):
  norm=np.linalg.norm(x);x=x/norm;y=V@x;b=A@(y*y)
  val=2*np.sum(y**4)-np.sum(b*b)/n
  g=V.T@(8*y**3-4*y*(A.T@b)/n)
  g=(g-x*(x@g))/norm
  return -val,-g
 best=-100
 for i in range(50):
  x=rng.normal(size=d);x/=np.linalg.norm(x)
  r=minimize(fun,x,jac=True,method='BFGS',options={'gtol':1e-9,'maxiter':200})
  z=-r.fun
  if z>best:best=z
 rho=(n-2)/n
 exact=2*(rho*rho+2/((n-2)*n*n))-(2*((n-1)/n)**2+4/((n-2)*n*n))/n
 print('quartic',n,best,exact,best-exact,flush=True)
 assert abs(best-exact)<1e-7
for k in range(5,41):
 m=k-2
 for eps in (1e-3,1e-4,1e-5):
  t=2*(k-1)-eps;d=t-2*(m-1)
  def a(b):return t-2*m*b*b/d
  def f(b):return a(b)*(2-a(b))-4*m*m*b**3*(2-b)/d**2
  b=brentq(f,2-eps,2,xtol=1e-15);aa=a(b);y=np.sqrt(b*(2-b));x=np.sqrt(aa*(2-aa));p=np.r_[np.ones(2)*d/(2*b),np.ones(m)]
  Z=np.full((k,k),-2,dtype=complex);np.fill_diagonal(Z,t)
  Z[0,1]=-aa+1j*x;Z[1,0]=Z[0,1].conj()
  for j in range(2,k):
   Z[0,j]=-b-1j*y;Z[1,j]=-b+1j*y;Z[j,0]=Z[0,j].conj();Z[j,1]=Z[1,j].conj()
  assert np.max(abs(Z@p))<1e-8
  assert np.max(abs(abs(1+Z[np.triu_indices(k,1)])-1))<1e-10
  assert np.linalg.eigvalsh(Z)[0]>-1e-8
  assert np.linalg.eigvalsh(Z)[1]>1
  assert abs(np.sum(Z.imag**2)-(2*x*x+4*m*y*y))<1e-10
 print('actual nonlinear fan',k,'3 epsilons validated')
