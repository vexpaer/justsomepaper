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
 return h,4*d@lam
def signs(n,p=None):
 d=np.array([(-1)**(i+1) for i in range(n)])
 K=np.triu(np.ones((n,n)),1);K=K-K.T
 if p is not None:
  for i,j in [(p,p+1),(p,p+4),(p+1,p+4)]:K[i,j]*=-1;K[j,i]*=-1
 S=d[:,None]*K*d[None,:];assert np.array_equal(S.sum(1),d);return S
rng=np.random.default_rng(777)
for n in [20,40,80,160,320]:
 baseS=signs(n); base,baseq=cost(baseS)
 results=[]
 for rep in range(25):
  S=baseS.copy()
  for _ in range(rep+1):
   i,j,k=rng.choice(n,3,replace=False)
   if S[i,j]==S[j,k]==S[k,i]:
    for a,b in [(i,j),(j,k),(k,i)]:S[a,b]*=-1;S[b,a]*=-1
  d=S.sum(1);T=d[:,None]*S*d[None,:]
  z=np.linalg.solve(np.eye(n)-T/n,np.ones(n));q=z.mean()
  order=np.argsort(-z);T0=T[np.ix_(order,order)]
  i,j=np.triu_indices(n,1);B=np.sum((j-i)[T0[i,j]==-1])
  if not B:continue
  qstar=np.tanh(n*np.arctanh(1/n));h,hq=cost(S)
  results.append((B,(h-base-8*(q-qstar))*n**4/B,(hq-baseq-8*(q-qstar))*n**4/B,(h-base)*n**3/B))
 print(n,'samples',len(results),'max errors',max(abs(x[1]) for x in results),max(abs(x[2]) for x in results),'min sign gap',min(x[3] for x in results))
