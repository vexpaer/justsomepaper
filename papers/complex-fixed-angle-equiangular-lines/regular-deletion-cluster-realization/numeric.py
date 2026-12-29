import numpy as np
from scipy.linalg import null_space,eigh
from verify import select
def walsh(n):
 h=np.ones((1,1))
 while len(h)<n:h=np.block([[h,h],[h,-h]])
 return h/np.sqrt(n)
def regular(N):
 R=np.ones((1,1));B=(np.ones((4,4))-2*np.eye(4))/2
 while len(R)<N:R=np.kron(R,B)
 return R
def make(a,Fmat,j):
 f,tensor,F0=select(a);q=len(f)
 H0=np.diag(f)@walsh(q)
 if tensor:H0=np.kron(walsh(2),H0)
 H=np.kron(H0,regular(4**j));b=len(H);d=int(Fmat.sum(axis=1)[0])
 if b<=a-1:return
 # t from quotient x*y=4ab, choose positive branch
 A0=2*a-2-2*d;B0=2*b-2;t=(A0+B0+np.sqrt((A0-B0)**2+16*a*b))/2
 x=t-A0;y=t-B0;pL=2*b/x;L0=np.column_stack([np.ones(a),null_space(np.ones((1,a)))])[:,1:]
 ev,U=eigh(L0.T@((t+2)*np.eye(a)+2*Fmat)@L0)
 XL=np.vstack([L0@U*np.sqrt(ev),np.zeros((b,a-1))])
 s=H.T@np.ones(b);q=np.sqrt(t+2);r=(q+np.sqrt(y))/b
 Z=np.vstack([np.sqrt(x/(a*b))*np.ones((a,1))*s[None,:],q*H-r*np.ones((b,1))*s[None,:]])
 X=np.column_stack([XL,Z]);A=X@X.T
 target=np.block([( [t*np.eye(a)-2*(np.ones((a,a))-np.eye(a)-Fmat),-2*np.ones((a,b))] ),([-2*np.ones((b,a)),(t+2)*np.eye(b)-2*np.ones((b,b))])])
 assert np.max(abs(A-target))<1e-8
 W=X.T@(np.r_[np.full(a,pL),np.ones(b)][:,None]*X)
 assert np.max(abs(W-np.diag(np.diag(W))))<1e-8
 assert np.max(abs(W[-b:,-b:]-(t+2)*np.eye(b)))<1e-8
 ix=np.where(abs(s)<1e-10)[0][:a-1];assert len(ix)==a-1
 perm=np.arange(a+b-1)
 for i,j0 in enumerate(ix):
  j0+=a-1;perm[i],perm[j0]=perm[j0],perm[i]
 D0=(X*X)@(X[:,perm]**2).T
 assert np.max(abs(D0-D0.T))<1e-8
 v=np.ones((a+b,1))/np.sqrt(a+b);P=null_space(v.T)
 low1=eigh(P.T@(A-D0/2)@P,eigvals_only=True,subset_by_index=[0,0])[0]
 low2=eigh(A+D0/2,eigvals_only=True,subset_by_index=[0,0])[0]
 print('a,b,d,F0',a,b,d,float(F0),'t',t,'gap+',low2,'gap-',low1,flush=True)
 return low1,low2
for a in [2,3,4,5,6,7,8,9]:
 for d in [2 if a>=3 else 1, a-1]:
  if d==a-1:Fmat=np.ones((a,a))-np.eye(a)
  elif d==1:Fmat=np.array([[int(i^1==j) for j in range(a)] for i in range(a)])
  else:Fmat=np.array([[int((i-j)%a in [1,a-1]) for j in range(a)] for i in range(a)])
  for j in range(1,3):
   if len(select(a)[0])*(2 if select(a)[1] else 1)*4**j>1024:break
   res=make(a,Fmat,j)
   if res and min(res)>1e-7:break
