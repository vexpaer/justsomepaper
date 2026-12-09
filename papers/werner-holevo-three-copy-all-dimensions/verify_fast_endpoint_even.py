from math import lcm
from fractions import Fraction as Q
from flint import fmpz_mat,fmpq_mat,fmpq
from wh_fast_wrapper import Maps
from itertools import combinations_with_replacement
import gzip,json,sys
import numpy as np
from flint import nmod_mat
from verify_structural_tail import local_checks,w0,group_scale
n=int(sys.argv[1]); assert n%2==0
for file in sys.argv[2:]:
 d=json.load(gzip.open(file));y=Q(d['y']);assert 0<=y<=Q(2,3)
 groups=d['gram']; assert groups
 h=[]
 for lab,S,r,K,E,H in groups:
  dim=len(K);L=S.count(2)-2*r+1
  assert lab in ('reg','A') and len(S)==n and all(t in (0,1,2) for t in S)
  assert 0<=r<=S.count(2)//2
  assert len(E)==dim and all(len(row)==L for row in K+E)
  assert all(type(c)==int for rr in K for c in rr)
  assert all(type(c)==int and c>=0 for rr in E for c in rr)
  z=[fmpq(t) for t in H];h.extend(Q(x) for x in H)
  G=fmpq_mat(dim,dim)
  for (i,j),v in zip(combinations_with_replacement(range(dim),2),z,strict=True):G[i,j]=G[j,i]=v
  for i in range(dim):
   pivot=G[i,i];assert pivot>0,(file,i,pivot)
   for j in range(i+1,dim):
    for k in range(j,dim):G[j,k]-=G[i,j]*G[i,k]/pivot
 m=Maps(n,groups);A,b=m.finite(y)
 r=[x/2**(4*n) for x in b]
 den=lcm(*(v.denominator for v in h),*(v.denominator for v in r))
 H=fmpz_mat([[int(x*den)] for x in h]);T=fmpz_mat(A.tolist())
 assert all(int(x)==y0*den for x,y0 in zip((T*H).entries(),r,strict=True))
 local_checks()
 assert y==0
 for l,S,ex,K,X,H0 in groups:group_scale(l,S,ex,K,X,n)
 w=np.array([w0(v,n) for v in m.labels],dtype=object)
 assert w[0]!=0 and not np.any(w@A) and not np.any(w@b)
 rank=nmod_mat((A%1000003).astype(np.int64).tolist(),1000003).rank()
 assert rank==len(w)-1
 print('exact physical compatibility and endpoint rank',rank,flush=True)
 print(n,'copy rational certificate:',y,'all',len(m.labels),'equations and',len(groups),'strict blocks passed',flush=True)
