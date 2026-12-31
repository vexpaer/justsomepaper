import numpy as np,sys
# Numerical probe only: explicit fourth-order surrogate, not a proof.
def cost(S):
 n=len(S);i,j=np.triu_indices(n,1);N=len(i);d=S.sum(1);s=S[i,j]
 assert np.max(abs(d))==1 and abs(d.sum())<1e-12
 def P(v):return v-v.mean()
 def Av(v):return np.bincount(i,v,minlength=n)+np.bincount(j,v,minlength=n)
 def At(v):return v[i]+v[j]
 def Dv(v):return np.bincount(i,s*v,minlength=n)-np.bincount(j,s*v,minlength=n)
 def Dt(v):return s*(v[i]-v[j])
 def B(v):return P(v)/2+At(P(Av(v)))/(2*(n+2))
 def M(v):return 2*v-At(Av(v))/n
 def C(v):return Dv(P(v))
 def Ct(v):return P(Dt(v))
 K=S+np.diag(d)
 G=n/2*(np.eye(n)-np.ones((n,n))/n)-np.outer(d,d)/(2*N)+(K@K.T-np.outer(K.sum(1),K.sum(1))/n)/(2*(n+2))
 A=G+np.ones((n,n))/n
 lam=np.linalg.solve(A,d)
 y=-B(Ct(lam))
 My=M(y);ell=M(P(y*y))+2*y*My
 b=B(ell);z0=-.5*(b-B(Ct(np.linalg.solve(A,C(b)))))
 x=y+z0
 f=P(2*x+x*x)
 h=f@M(f)/(1+x@x/N)**2
 return h,4*d@lam,4*My@(y*y),(P(y*y)@M(P(y*y))),-8*(y@M(y))*(y@y)/N,-ell@(-2*z0)
def signs(n,p=None):
 d=np.array([(-1)**(i+1) for i in range(n)])
 K=np.triu(np.ones((n,n)),1);K=K-K.T
 if p is not None:
  for i,j in [(p,p+1),(p,p+4),(p+1,p+4)]:K[i,j]*=-1;K[j,i]*=-1
 S=d[:,None]*K*d[None,:];assert np.array_equal(S.sum(1),d);return S
for n in [80,160,320,640,1280]:
 h,hq,hc,h4,hn,hz=cost(signs(n));print(n,hc*n*n,h4*n*n,hn*n*n,hz*n*n)
tau=np.tanh(1.0);s=1-tau*tau
pred=tau**4/2+259*tau**3/6+272*tau*tau/3-107*tau/2-121/6
for n in [40,80,160,320,640,1280]:
 h=cost(signs(n))[0];scaled=h/2/(1-1/n)**2
 print('full expansion',n,(scaled-4*tau-(12*tau-4*s)/n)*n*n,'target',pred)
