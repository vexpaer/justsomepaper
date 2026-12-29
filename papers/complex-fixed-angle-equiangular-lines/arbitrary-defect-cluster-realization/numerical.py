"""Supplementary actual integer-order checks; failures retained."""
import numpy as np
from selector import select
from itertools import combinations
def walsh(n):
 h=np.ones((1,1))
 while len(h)<n:h=np.block([[h,h],[h,-h]])
 return h/np.sqrt(n)
def check(a,edges,j):
 f,tensor,F0=select(a);m=len(f);H=f[:,None]*walsh(m)
 if tensor:H=np.kron(walsh(2),H)
 for _ in range(j):H=np.kron(H,(np.ones((4,4))-2*np.eye(4))/2)
 b=len(H);k=a+b
 if b<a-1:return
 F=np.zeros((a,a))
 for x,y in edges:F[x,y]=F[y,x]=1
 # Solve exact Perron equation to floating precision independently of full Gram.
 lo,hi=2*k-4*len(edges)/k,2*k
 for _ in range(60):
  T=(lo+hi)/2;p=np.linalg.solve(T*np.eye(a)+2*F,T*np.ones(a))
  if T>2*(b+sum(p)):hi=T
  else:lo=T
 T=(lo+hi)/2;p=np.linalg.solve(T*np.eye(a)+2*F,T*np.ones(a));S=sum(p);t=T-2
 A=T*np.eye(k)-2*np.ones((k,k));A[:a,:a]+=2*F
 C=T*np.eye(a)+2*F-T/S*np.ones((a,a));lam,Q=np.linalg.eigh(np.sqrt(p)[:,None]*C*np.sqrt(p)[None,:]);Y=Q[:,1:]*np.sqrt(lam[1:])[None,:]/np.sqrt(p)[:,None]
 s=H.T@np.ones(b);u=(np.sqrt(T)+np.sqrt(2*S))/b
 Z=np.vstack([np.sqrt(2/S)*np.ones((a,1))*s[None,:],np.sqrt(T)*H-u*s[None,:]])
 X=np.column_stack([np.vstack([Y,np.zeros((b,a-1))]),Z])
 pw=np.r_[p,np.ones(b)]
 er=np.max(np.abs(X@X.T-A));W=X.T@(pw[:,None]*X);ew=np.max(np.abs(W-np.diag(np.diag(W))))
 zeros=np.flatnonzero(abs(s)<1e-9);assert len(zeros)>=a-1
 ids=np.arange(k-1)
 for i,z in enumerate(zeros[:a-1]):ids[i],ids[a-1+z]=ids[a-1+z],ids[i]
 D=(X**2)@(X[:,ids]**2).T
 # Householder basis of constant orthogonal complement.
 v=np.ones(k)/np.sqrt(k);v[-1]-=1;P=np.eye(k)-2*np.outer(v,v)/(v@v);Q=P[:,:-1]
 emin=np.linalg.eigvalsh(Q.T@(A-D/2)@Q)[0];ep=np.linalg.eigvalsh(A+D/2)[0]
 assert er<1e-7 and ew<1e-7
 return b,er,ew,emin,ep
if __name__=='__main__':
 data=[(3,[(0,1),(1,2)]),(4,[(0,i) for i in range(1,4)]),(4,[(0,1),(1,2),(2,3)]),(5,[(0,i) for i in range(1,5)]),(5,[(0,1),(1,2),(2,0),(0,3)]),(6,[(0,1),(1,2),(2,3),(3,4),(4,5)]),(6,[(0,i) for i in range(1,6)]),(7,[(0,i) for i in range(1,7)])]
 passes=0;total=0
 for a,e in data:
  for j in (1,2):
   z=check(a,e,j)
   if z is None:continue
   b,er,ew,emin,ep=z;ok=emin>1e-8 and ep>1e-8
   total+=1;passes+=ok
   print(a,e,'b',b,'factor error',er,'weighted error',ew,'minima',emin,ep,'strict?',ok,flush=True)
 print('strict positive',passes,'of',total,'actual graph reconstructions')
