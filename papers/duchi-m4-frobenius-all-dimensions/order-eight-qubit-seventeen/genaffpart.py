from checkaff import *
from scipy.optimize import linprog
from scipy.sparse import csr_matrix,hstack,vstack
import numpy as np
import time,sys
rows=np.zeros((len(valid),N));rhs=np.array([bool(E)for E in valid],float)
for i,(pos,neg) in enumerate(wordrows):rows[i,pos]=1;rows[i,neg]=-1
rows=csr_matrix(rows);rowplus=hstack([rows,csr_matrix((len(valid),1))]);obj=np.r_[np.zeros(N),-1.]
# Four affine corner lower bounds, combined with fixed per-column remainder.
def lp_aff(n,box):
 co,c,mu=af_coeff(n,box)
 aa=[AF.cast(c[j])+sum(co[k][j]*mu[k+2]for k in range(6)if co[k][j])for j in range(N)]
 cc=np.array([[float(a.a+x*a.b+y*a.c-a.d)for a in aa]for x,y in ((-1,-1),(-1,1),(1,-1),(1,1))])
 mat=vstack([rowplus,csr_matrix(np.column_stack([-cc,np.ones(4)]))])
 rr=linprog(obj,A_ub=mat,b_ub=np.r_[rhs,np.zeros(4)],bounds=[(0,None)]*N+[(None,None)],method='highs')
 if not rr.success or rr.x[-1]<=float(target(n))+.0000001:return None
 data=[[j,k]for j,x in enumerate(rr.x[:N])if (k:=max(0,round(x*10**9)))]
 gap=af_row(n,box,data)
 if gap>0:return data,gap
 return None
n=17;root=(F(1,3),F(1),F(0),F(1,2))
# Log every certified box to enable exact partial progress / deterministic resumption.
prefix=sys.argv[1] if len(sys.argv)>1 else ''
J=Path('aff17v2_'+prefix+'.jsonl')
known={}
if J.exists():
 for line in J.read_text().splitlines():
  p,z=json.loads(line);known[p]=z
cnt=0;started=time.monotonic()
def put(p,z):
 known[p]=z
 with J.open('a')as f:f.write(json.dumps([p,z],separators=(',',':'))+'\n')
def run(box,p=''):
 global cnt
 if p in known:return known[p]
 if feasible_box(n,box) is None:put(p,None);return None
 try:
  r=lp_aff(n,box)
 except (AssertionError,ValueError,ZeroDivisionError,OverflowError) as ex:
  if len(p)>18:raise
  r=None
 if r:
  row,gap=r;z=['leaf',row];put(p,z);cnt+=1
  if cnt%10==0:print(cnt,'depth',len(p),'sec',round(time.monotonic()-started,1),'gap',float(gap),flush=True)
  return z
 if len(p)>=23:raise RuntimeError((box,p))
 w=box[1]-box[0];h=box[3]-box[2];axis=0 if w>=h else 2
 mid=(box[axis]+box[axis+1])/2;A=list(box);B=list(box);A[axis+1]=mid;B[axis]=mid
 z=[axis,run(tuple(A),p+'0'),run(tuple(B),p+'1')]
 # Do not duplicate huge completed internal records; leaf journal covers.
 return z
box=root
for bit in prefix:
 w=box[1]-box[0];h=box[3]-box[2];axis=0 if w>=h else 2;mid=(box[axis]+box[axis+1])/2
 box=list(box);box[axis+(1 if bit=='0' else 0)]=mid;box=tuple(box)
tree=run(box,prefix)
Path('cert17aff_'+prefix+'.json').write_text(json.dumps(tree,separators=(',',':')))
print('CERTIFIED',cnt,flush=True)
