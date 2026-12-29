"""Supplemental numerical implementation of the analytic parametrization.
The theorem is proved independently of convergence of these finite tests.
"""
import numpy as np
rng=np.random.default_rng(20261230)
worst=0.;count=0
for k in range(3,15):
 p0=np.ones(k)/np.sqrt(k);J=np.ones((k,k))-np.eye(k)
 for trial in range(10):
  R=rng.normal(size=(k,k));B=R-R.T
  P=np.eye(k)-np.outer(p0,p0);B=P@B@P
  B*=np.sqrt(2*k)/np.linalg.norm(B)
  for eps in (.01,.001,.0001):
   def solve(sig):
    p=p0.copy()
    for _ in range(30):
     K=np.outer(p,p0)-np.outer(p0,p);Q=np.eye(k)+K+K@K/(1+p@p0)
     C=Q@B@Q.T;Y=np.sqrt(sig)*C
     A=(1+np.sqrt(1-Y*Y))*J
     val,V=np.linalg.eigh(A);q=V[:,-1]
     if q@p0<0:q=-q
     if np.linalg.norm(q-p)<2e-15: p=q;break
     p=q
    return 2*(k-1)-val[-1],p,A,Y
   lo,hi=0,2*eps
   for _ in range(45):
    mid=(lo+hi)/2
    if solve(mid)[0]<eps:lo=mid
    else:hi=mid
   sig=(lo+hi)/2;err,p,A,Y=solve(sig);Z=(2*(k-1)-eps)*np.eye(k)-A+1j*Y
   residue=max(np.linalg.norm(Z@p),np.max(np.abs(np.abs(1+Z)[~np.eye(k,dtype=bool)]-1)),abs(err-eps))
   assert residue<2e-11 and min(p)>0 and np.linalg.eigvalsh(Z)[0]>-2e-11 and np.linalg.eigvalsh(Z)[1]>1
   # inverse parameter
   K=np.outer(p,p0)-np.outer(p0,p);Q=np.eye(k)+K+K@K/(1+p@p0)
   assert np.linalg.norm(Q.T@Y@Q/np.sqrt(sig)-B)<1e-11
   b=np.sum(B*B,axis=1);c=np.sum(B**4)/(8*k)-np.sum((b-2)**2)/(8*k*k)
   # diagnostic of expansion; bounded remainder, not a proof.
   assert abs(sig-eps+c*eps*eps)<.5*eps**3
   worst=max(worst,residue);count+=1
print(count,"nonlinear reconstructions; worst residual",format(worst,'.3e'),"; numerical only.")
