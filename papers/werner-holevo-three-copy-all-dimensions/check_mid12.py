"""Certify exact positive chart coverage, using integer evaluation samples."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as Q
from math import comb,lcm,factorial,prod
from pathlib import Path
from flint import fmpz_mat,fmpq_mat,fmpq
import gzip,json,os,sys
import numpy as np
from polyblocks_fast import P,A,IX,cyc,mul,index
n=int(sys.argv[1]); assert n==12
rank=206
samples=Path(f'tail{n}_samples')
g=json.load(gzip.open('certificate12-0-structural.json.gz'))['gram']
maxe=max(e for *_,X,H in g for row in X for e in row);degree=4*n
pdeg=max(
 n+2*max(e for row,x in zip(K,X) for k,e in zip(row,x) if k)
 if lab=='reg' else
 max(n+r+min(i,j)+a+b for u,x in zip(K,X) for v,z in zip(K,X)
     for i,(c,a) in enumerate(zip(u,x)) if c for j,(d,b) in enumerate(zip(v,z)) if d)
 for lab,S,r,K,X,H in g)
assert pdeg==24
nodes=list(range(pdeg+1))
key,hist,tags,lookup=index(n,True)
terms=[(v,lookup[sum(key[i] for i in v)],factorial(n)//prod(factorial(v.count(i)) for i in range(6))) for v in hist]
def interpolate(vals,xs):
 out=np.zeros((len(vals),)+vals[0].shape,dtype=object); basis=[1]
 for k in range(len(xs)):
  for j,p in enumerate(basis):
   if p:out[j]+=p*vals[0]
  if len(vals)==1:break
  L=[]
  for j,(a,b) in enumerate(zip(vals,vals[1:])):
   d=xs[j+k+1]-xs[j];c=b-a
   assert np.all(c%d==0)
   L.append(c//d)
  vals=L
  basis=[a-xs[k]*b for a,b in zip([0]+basis,basis+[0])]
 return out
def target(y):
 t=y+2;g=y+1
 c=[t**cyc(r)*y**(3-cyc(r)) for r in P]
 f=[x-c[IX[mul(A,r)]] for x,r in zip(c,P)]
 b=[0]*len(tags)
 for v,o,k in terms:
  z=prod(c[i] for i in v);w=t**(n//2);assert z%w==0
  b[o]+=k*(2**(n-n%2)*(z//w)-prod(f[i] for i in v))
 return np.array(b,dtype=object)*g**n
B0=interpolate([target(y) for y in range(degree+1)],list(range(degree+1)))
def shift(X,c,r,b,degree):
 return np.stack([sum(comb(i,j)*X[i]*c**(i-j)*b**(degree-i)
                          for i in range(j,len(X)))*r**j for j in range(len(X))])
def triu_exact(v,k):
 i,j=np.triu_indices(k);assert len(v)==len(i)
 Z=fmpq_mat(k,k)
 for a,b,x in zip(i,j,v,strict=True):Z[int(a),int(b)]=Z[int(b),int(a)]=fmpq(x)
 return Z
def positive(Z):
 for i in range(Z.nrows()):
  p=Z[i,i];assert p>0
  for j in range(i+1,Z.nrows()):
   for k in range(j,Z.nrows()):Z[j,k]-=Z[i,j]*Z[i,k]/p
def certify(C):
 low=Q(C['l']);high=Q(C['h'])
 assert 0<=low<high<=1
 c=(low+high)/2;t=(high-low)/2;den=lcm(c.denominator,t.denominator)
 c1,t1=int(c*den),int(t*den)
 s=C['basis_denominator'];h=C['entry_denominator'];assert s>0 and h>0 and (2*h)%2**(4*n)==0
 Lo=np.array(C['lo'],dtype=object);Hi=np.array(C['hi'],dtype=object)
 cols=C['cols'];rows=C['rows']
 assert len(rows)==len(cols)==rank and len(set(rows))==len(set(cols))==rank
 assert all(0<=j<len(tags) for j in rows)
 assert all(0<=j<len(Lo) for j in cols)
 mask=np.full(len(Lo),-1);mask[cols]=np.arange(len(cols))
 u=fmpq_mat([[fmpq(x)] for x in C['u']]); assert len(u.entries())==rank and min(u.entries())>0
 z=[fmpq(0)]*len(Lo)
 for j,x in zip(cols,u.entries(),strict=True):z[j]=x
 floor=fmpq(C['floor']);assert floor>0
 pos=0;masklist=[]
 assert len(C['L'])==len(g)
 for item,ls in zip(g,C['L'],strict=True):
  k=len(item[3]); assert len(ls)==k and all(len(l)==k for l in ls)
  i,j=np.triu_indices(k);length=len(i);start=pos;pos+=length
  L0=np.array(ls,dtype=object)
  inv=fmpq_mat(ls).inv()*s
  for point in (Lo,Hi):
   G=inv*triu_exact([int(x) for x in point[start:pos]],k)*inv.transpose()/h
   for p in range(k):G[p,p]-=floor
   positive(G)
  norm=triu_exact(z[start:pos],k)
  assert max(sum(norm[p,q] for q in range(k)) for p in range(k))<floor
  F=L0[i[:,None],i]*L0[j[:,None],j]
  F[:,i!=j]+=(L0[i[:,None],j]*L0[j[:,None],i])[:,i!=j]
  sel=mask[start:pos];use=np.flatnonzero(sel>=0)
  if len(use):masklist.append((start,pos,sel[use],F[:,use]))
 assert pos==len(Lo)==len(Hi)
 Js=[];Hs=[]
 for y in nodes:
  D=np.load(samples/f'node{y:02}.npz',allow_pickle=True)['A'][rows,:]
  J=np.empty((len(rows),len(cols)),dtype=object)
  for a,b,p,F in masklist:J[:,p]=D[:,a:b]@F
  Js.append(J)
  Hs.append(np.stack([D@(Lo+Hi),D@(Hi-Lo)],axis=1))
 J=shift(interpolate(Js,nodes),c1,t1,den,degree)
 H=shift(interpolate(Hs,nodes),c1,t1,den,degree)
 B=shift(B0[:,rows],c1,t1,den,degree)
 A0=fmpz_mat(J[0].tolist());scale=den**degree*s*s
 Z=np.array([[float(Q(int(x),scale)) for x in rr] for rr in A0.tolist()])
 N=np.linalg.inv(Z); p0=2**95
 R=fmpz_mat([[round(n*p0) for n in rr] for rr in N])
 common=scale*p0
 M0=fmpz_mat([[common*int(i==j) for j in range(rank)] for i in range(rank)])-R*A0
 M=fmpz_mat([[abs(t) for t in row] for row in M0.tolist()]);v=fmpz_mat(rank,1)
 for j in range(len(B)):
  if j>0 and j<len(J):
   Qj=R*fmpz_mat(J[j].tolist())
   M+=fmpz_mat([[abs(t) for t in rr] for rr in Qj.tolist()])
  residual=B[j]*(2*h//2**(4*n))
  if j<len(H):residual-=H[j,:,0]
  if j>0 and j-1<len(H):residual-=H[j-1,:,1]
  w=R*fmpz_mat(rank,1,residual.tolist());v+=fmpz_mat([[abs(z)] for z in w.entries()])
 assert min((common*u-fmpq_mat(M)*u-fmpq_mat(v)*fmpq(s*s,2*h)).entries())>0
 print(f'{n}-copy exact chart {low} to {high}',flush=True)
 return low,high
if __name__=='__main__':
 C=json.load(gzip.open(sys.argv[2]))
 assert C
 with ProcessPoolExecutor(min(int(os.environ.get('WHVERIFYJOBS','2')),os.cpu_count() or 1)) as pool:
  intervals=list(pool.map(certify,C))
 intervals.sort()
 print('Intervals:',[(str(l),str(r)) for l,r in intervals],flush=True)
