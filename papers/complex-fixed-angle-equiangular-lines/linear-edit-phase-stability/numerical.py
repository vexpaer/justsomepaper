import numpy as np
from math import tanh,cosh
# Numeric BL trial, not evidence of rigorous theorem.
for n in [20,40,80,160,320,640]:
 d=np.where(np.arange(n)%2==0,-1.,1.)
 S=np.sign(np.arange(n)[None,:]-np.arange(n)[:,None])*d[:,None]*d[None,:]
 # S has row imbalance d for alternating d
 assert np.array_equal(S.sum(axis=1),d)
 K=S+np.diag(d);N=n*(n-1)//2
 G=n/2*(np.eye(n)-np.ones((n,n))/n)-np.outer(d,d)/(2*N)+(K@K.T-4*np.outer(d,d)/n)/(2*(n+2))
 G0=2*G/n+np.ones((n,n))/n
 lam=(2/n)*np.linalg.solve(G0,d)
 i,j=np.triu_indices(n,1);s=S[i,j]
 def P(v):return v-v.mean()
 def A(v):return np.bincount(i,weights=v,minlength=n)+np.bincount(j,weights=v,minlength=n)
 def C(v):
  return np.bincount(i,weights=s*v,minlength=n)-np.bincount(j,weights=s*v,minlength=n)
 def Ct(v):return P(s*(v[i]-v[j]))
 def B(v):
  v=P(v);r=A(v);r=r-r.mean();return v/2+(r[i]+r[j])/(2*(n+2))
 def M(v):
  r=A(v);return 2*v-(r[i]+r[j])/n
 def L(v):
  b=B(v);return b-B(Ct(2/n*np.linalg.solve(G0,C(b))))
 y=-B(Ct(lam));ell=M(P(y*y))+2*y*M(y);z=-L(ell)/2
 a=y+z;f=(2*a+P(a*a))/(1+np.dot(a,a)/N)
 h=np.dot(f,M(f));value=(n/(n-1))**2*h/2
 coeff=n*(value-4*tanh(1));expected=12*tanh(1)-4/cosh(1)**2
 print(n,coeff,expected,'err',coeff-expected,'n cub',4*n*np.dot(M(y),y*y))
