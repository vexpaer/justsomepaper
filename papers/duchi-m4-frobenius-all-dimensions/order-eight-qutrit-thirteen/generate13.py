from verify13 import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack
rows=np.zeros((len(valid),N));rhs=np.array([bool(E)for E in valid],float)
for i,(pos,neg) in enumerate(wordrows):rows[i,pos]=1;rows[i,neg]=-1
rows=hstack([csr_matrix(rows),csr_matrix((len(valid),12))]);NUM=10**9
cnt=0
def solvebox(n,box,depth=0):
 global cnt
 r=coeffs(n,box)
 if r is None:return None
 co,c,v=r; u=upper_moments(n,box)
 if any(a>b for a,b in zip(v,u)):raise RuntimeError(('inconsistent',box))
 cof=np.array(co,float);cv=np.array(c,float);vv=np.array(v,float);up=np.array(u,float)
 obj=np.r_[cv,vv,-up];Aeq=np.hstack([cof,-np.eye(6),np.eye(6)])
 rr=linprog(-obj,A_ub=rows,b_ub=rhs,A_eq=Aeq,b_eq=np.zeros(6),bounds=(0,None),method='highs')
 if rr.success and -rr.fun-float(target(n))>.00001:
  w=[max(0,round(x*NUM)) for x in rr.x[:N]]
  data=[[j,k]for j,k in enumerate(w)if k]
  gap,den=exact_row(n,box,data,False)
  if gap>0:
   cnt+=1
   if cnt%20==0:print(n,cnt,'depth',depth,'gap',float(gap),flush=True)
   return ['leaf',data]
 if depth>=23:raise RuntimeError((n,box,float(-rr.fun-float(target(n))) if rr.success else None))
 widths=[box[1]-box[0],box[3]-box[2]]
 axis=0 if widths[0]>=widths[1] else 2
 lo,hi=box[axis:axis+2];mid=(lo+hi)/2
 A=list(box);B=list(box);A[axis+1]=mid;B[axis]=mid
 return [axis,solvebox(n,tuple(A),depth+1),solvebox(n,tuple(B),depth+1)]
n=13;a=F(n-12,4*(n-3));d={str(n):solvebox(n,(F(0),F(2),a,F(1)))}
Path('cert13.json').write_text(json.dumps(d,separators=(',',':')));print('CERTIFIED',n,cnt,flush=True)
