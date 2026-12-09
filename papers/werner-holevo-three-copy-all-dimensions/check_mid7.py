"""Verify the finite positive-Gram charts covering the seventh-power middle."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from math import comb,lcm
from pathlib import Path
from flint import fmpz_mat,fmpq_mat,fmpq
import gzip,json,os
import numpy as np

def shift_poly(X,c,r,b,degree):
 return np.stack([sum(comb(i,j)*X[i]*c**(i-j)*b**(degree-i)
                          for i in range(j,len(X)))*r**j for j in range(len(X))])

def triu_exact(v, k):
 i,j=np.triu_indices(k)
 assert len(v)==len(i)
 Z=fmpq_mat(k,k)
 for a,b,x in zip(i,j,v,strict=True):Z[int(a),int(b)]=Z[int(b),int(a)]=fmpq(x)
 return Z

def positive(Z):
 for i in range(Z.nrows()):
  p=Z[i,i];assert p>0
  for j in range(i+1,Z.nrows()):
   for k in range(j,Z.nrows()):Z[j,k]-=Z[i,j]*Z[i,k]/p

def one_chart(C):
 low=Fraction(C['l']);high=Fraction(C['h'])
 assert 0<low<high<=1
 c=(low+high)/2; t=(high-low)/2; den=lcm(c.denominator,t.denominator)
 A=shift_poly(AA,int(c*den),int(t*den),den,len(BB)-1)
 B=shift_poly(BB,int(c*den),int(t*den),den,len(BB)-1)
 s=C['basis_denominator'];h=C['entry_denominator']
 assert s>0 and h>0 and (2*h) % 2**28 == 0
 Lo=np.array(C['lo'],dtype=object);Hi=np.array(C['hi'],dtype=object)
 assert len(Lo)==len(Hi)==A.shape[-1]
 rows=C['rows'];cols=C['cols']
 assert len(rows)==len(cols)==153 and len(set(rows))==len(set(cols))==153
 assert all(isinstance(j,int) and 0<=j<A.shape[1] for j in rows)
 assert all(isinstance(j,int) and 0<=j<A.shape[2] for j in cols)
 mask=np.full(A.shape[-1],-1);mask[cols]=np.arange(len(cols))
 u=fmpq_mat([[fmpq(x)] for x in C['u']]); assert len(u.entries())==153 and min(u.entries())>0
 z=[fmpq(0)]*len(mask)
 for j,x in zip(cols,u.entries(),strict=True): z[j]=x
 blocks=[]; masklist=[]
 floor=fmpq(C['floor']);assert floor>0
 pos=0
 assert len(C['L'])==len(groups)
 for item,ls in zip(groups,C['L'],strict=True):
  k=len(item[3]); assert len(ls)==k and all(len(l)==k for l in ls)
  i,j=np.triu_indices(k);length=len(i); start=pos;pos+=length
  L0=np.array(ls,dtype=object)
  inv=fmpq_mat(ls).inv()*s
  for point in (Lo,Hi):
   G=inv*triu_exact([int(x) for x in point[start:pos]],k)*inv.transpose()/h
   for m in range(k):G[m,m]-=floor
   positive(G)
  norm=triu_exact(z[start:pos],k)
  assert max(sum(norm[p,q] for q in range(k)) for p in range(k))<floor
  U=L0[i[:,None],i]*L0[j[:,None],j]
  U[:,i!=j]+=(L0[i[:,None],j]*L0[j[:,None],i])[:,i!=j]
  sel=mask[start:pos]
  use=np.flatnonzero(sel>=0)
  if len(use): masklist.append((start,pos,sel[use],U[:,use]))
 assert pos==len(Lo)

 def J(Q):
  result=np.empty((len(cols),len(cols)),dtype=object)
  for a,b,p,U in masklist:result[:,p]=Q[:,a:b]@U
  return fmpz_mat(result.tolist())
 Ax=A[:,rows,:]

 # Numerically propose a short inverse candidate. Its quality and every
 # positivity assertion below are checked in exact integer arithmetic.
 # The certificate never assumes the numerical inverse is correct.
 physical_scale=den**(len(BB)-1)*s*s
 A0=J(Ax[0])
 test=np.array([[float(Fraction(int(x),physical_scale)) for x in rr]
               for rr in A0.tolist()])
 Ainv=np.linalg.inv(test)
 pscale=2**90
 R=fmpz_mat([[round(float(x)*pscale) for x in rr] for rr in Ainv])
 factor=pscale*physical_scale
 eye=fmpz_mat([[factor*int(i==j) for j in range(153)] for i in range(153)])
 E0=eye-R*A0
 M=fmpz_mat([[abs(x) for x in rr] for rr in E0.tolist()])
 rhs=fmpz_mat(153,1)
 for j in range(len(B)):
  if j>0 and j<len(A):
   Jj=R*J(Ax[j])
   M+=fmpz_mat([[abs(x) for x in rr] for rr in Jj.tolist()])
  w=B[j,rows]*(2*h//2**28)
  if j<len(A):w-=Ax[j]@(Lo+Hi)
  if j>0 and j-1<len(A):w-=Ax[j-1]@(Hi-Lo)
  q=R*fmpz_mat(153,1,w.tolist())
  rhs+=fmpz_mat([[abs(x)] for x in q.entries()])
 assert min((u*factor-fmpq_mat(M)*u-fmpq_mat(rhs)*fmpq(s*s,2*h)).entries())>0
 return low,high

def replay_mid(bounds):
 root=Path(__file__).resolve().parent
 gz=b''.join(p.read_bytes() for p in sorted(root.glob('certificate7-midrange-recipes.json.gz.part*')))
 C=json.loads(gzip.decompress(gz))
 with ProcessPoolExecutor(min(4,os.cpu_count() or 1)) as pool:
  intervals=list(pool.map(one_chart,C))
 intervals.sort()
 assert intervals[0][0]==bounds[0] and intervals[-1][1]==bounds[1]
 assert all(a[1]==b[0] for a,b in zip(intervals,intervals[1:]))
 print(f"Seven-copy middle: {len(intervals)} certified positivity charts, no dimension gap.")
