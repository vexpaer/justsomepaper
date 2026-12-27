from verify_short import *
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,vstack
rows=np.zeros((len(valid),N));rhs=np.array([bool(E) for E in valid],dtype=float)
for i,(pos,neg) in enumerate(wordrows):rows[i,pos]=1;rows[i,neg]=-1
rows=csr_matrix(rows);NUM=10**8
cnt=0
def solvebox(n,box,depth=0):
 global cnt
 r=coeffs(n,box)
 if r is None:return None
 co,c,v=r;cof=np.array(co,float);cv=np.array(c,float);vv=np.array(v,float)
 obj=cof.T@vv+cv
 rr=linprog(-obj,A_ub=vstack([rows,-csr_matrix(cof)]),b_ub=np.r_[rhs,np.zeros(6)],bounds=(0,None),method='highs')
 if rr.success and -rr.fun-float(target(n))>.0001:
  w=[max(0,round(x*NUM)) for x in rr.x]
  for l in range(6):
   z=sum(x*k for x,k in zip(co[l],w) if k)
   if z<0:
    j=next(j for j,(a,b) in enumerate(events) if b-a==l+2)
    w[j]+=(-z.numerator+z.denominator-1)//z.denominator
  data=[[j,k]for j,k in enumerate(w)if k]
  gap,den=exact_row(n,box,data,False)
  if gap>0:
   cnt+=1
   if cnt%20==0:print(n,cnt,'depth',depth,'gap',float(gap),flush=True)
   return ['leaf',data]
 if depth>=15:raise RuntimeError((n,box,float(-rr.fun-float(target(n))) if rr.success else None))
 # split widest relevant dimension; n>=15 often only t matters; use t until smaller
 widths=[box[1]-box[0],box[3]-box[2]]
 axis=0 if widths[0]>=widths[1] or n>=15 and widths[0]>F(1,32) else 2
 lo,hi=box[axis:axis+2];mid=(lo+hi)/2
 A=list(box);B=list(box);A[axis+1]=mid;B[axis]=mid
 return [axis,solvebox(n,tuple(A),depth+1),solvebox(n,tuple(B),depth+1)]
d={}
for n in [16,15,14]:
 a=F(n-12,4*(n-3));cnt=0
 d[str(n)]=solvebox(n,(F(0),F(2),a,F(1)))
 Path('short_certs.json').write_text(json.dumps(d,separators=(',',':')))
 print('CERTIFIED',n,cnt,flush=True)
