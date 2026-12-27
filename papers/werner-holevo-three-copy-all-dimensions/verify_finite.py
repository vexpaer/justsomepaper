"""Exact finite-n/d point certificates, with short dyadic witnesses."""
from fractions import Fraction as Q
from math import factorial,prod
from pathlib import Path
from flint import fmpz_mat,fmpq_mat,fmpq
from concurrent.futures import ProcessPoolExecutor
import gzip,json,sys,os,lzma
import numpy as np
sys.set_int_max_str_digits(0)
from polyblocks_fast import P,A,IX,cyc,mul,index,probes
n=int(sys.argv[1]);rank={9:363,10:112}[n]
base=json.load(gzip.open(f'certificate{n}-poly.json.gz'))['gram']
keys,hist,tags,inds=index(n,n==10)
cnt=[(v,inds[sum(keys[j] for j in v)],factorial(n)//prod(factorial(v.count(j)) for j in range(6))) for v in hist]
maxe=max(e for *_,X,H in base for row in X for e in row)

def target(d):
 y=Q(2,d-1);p,q=y.numerator,y.denominator;g=q+p;t=g+q
 cp=[t**cyc(r)*p**(3-cyc(r)) for r in P]
 f=[u-cp[IX[mul(A,r)]] for u,r in zip(cp,P)]
 out=[0]*len(tags)
 for v,i,k in cnt:
  u=prod(cp[j] for j in v); assert u%t**(n//2)==0
  out[i]+=k*(2**(n-n%2)*u//t**(n//2)*q**(n//2)-prod(f[j] for j in v))
 return np.array(out,dtype=object)*g**n,p,q
def verify(C):
 d=C['d']; rows=C['rows'];cols=C['cols']; x=np.array(C['x'],dtype=object)
 assert len(rows)==len(cols)==rank and len(set(rows))==len(set(cols))==rank

 Acoef=np.load(f'coeff{n}-int.npy',mmap_mode='r')
 degree=2*n+2*maxe
 assert len(Acoef)==degree+1 and 0<=maxe<=n
 assert all(0<=i<Acoef.shape[1] for i in rows)
 assert all(0<=i<Acoef.shape[2] for i in cols)
 b,p,q=target(d)
 ix=np.ix_(rows,cols)
 Z=Acoef[-1,rows,:].astype(object)
 v=Z@x
 J0=Acoef[-1][ix].astype(object)
 power=q
 for a in Acoef[-2::-1]:
  v=v*p+(a[rows,:].astype(object)@x)*power
  J0=J0*p+a[ix].astype(object)*power
  power*=q
 common=2**(4*n)*q**(4*n-degree)
 r=b[rows]*2**125-common*v
 J=fmpz_mat(J0.tolist())
 norm=max(abs(x) for x in J.entries());assert norm>0
 h=[fmpq(z,2**125) for z in x]
 try:
  N=np.array([[float(Q(int(x),int(norm))) for x in R] for R in J.tolist()])
  inv=np.linalg.inv(N); den=2**100
  M=fmpz_mat([[round(y*den) for y in row] for row in inv])
  scale=norm*den
  E=fmpz_mat([[scale if i==j else 0 for j in range(rank)] for i in range(rank)])-M*J
  if 2*max(sum(abs(v) for v in row) for row in E.tolist())>scale:raise ValueError('inverse')
  # Minor invertibility and the previously checked polynomial left-null
  # make the pivot solution solve every orbit equation.
  Nres=M*fmpz_mat(rank,1,r.tolist())
  variation=fmpq(2*max(abs(z) for z in Nres.entries()),scale*2**125*common)
 except (np.linalg.LinAlgError,OverflowError,ValueError):
  variation=None

 def exact_adjust():
  R=fmpq_mat(J).solve(fmpq_mat([[int(z)] for z in r]))
  assert fmpq_mat(J)*R==fmpq_mat([[int(z)] for z in r])
  for i,z in zip(cols,R.entries()):h[i]+=z/(2**125*common)
 def schur_bound(variation):
  pos=0
  for lab,sel,r0,K,X,H in base:
   q=len(K);M=fmpq_mat(q,q)
   for i,j in zip(*np.triu_indices(q)):M[int(i),int(j)]=M[int(j),int(i)]=h[pos];pos+=1
   for i in range(q):M[i,i]-=q*variation
   for i in range(q):
    p=M[i,i]
    if p<=0:return False
    for j in range(i+1,q):
     for k in range(j,q):M[j,k]-=M[i,j]*M[i,k]/p
  assert pos==len(h)
  return True
 if variation is None or not schur_bound(variation):
  exact_adjust()
  assert schur_bound(fmpq(0)),d
 print(n,'copy exact d=',d,flush=True)
 return d
if __name__=='__main__':

 first=int(sys.argv[2]);assert first>4
 fmt='xz' if n==9 else 'gz'
 files=sorted(Path('.').glob(f'certificate{n}-finite-window.json.{fmt}.part*'))
 unpack=lzma.decompress if fmt=='xz' else gzip.decompress
 L=json.loads(unpack(b''.join(p.read_bytes() for p in files)))
 assert [r['d'] for r in L]==list(range(4,first))
 with ProcessPoolExecutor(min(4,os.cpu_count() or 1)) as pool: nums=list(pool.map(verify,L))
 assert nums==list(range(4,first))
 print(f'{n}-copy verified every finite dimension d=4 through {first-1}.')
