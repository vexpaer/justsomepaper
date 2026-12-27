"""Exact degree, compatibility and anchor rank check for the nine-copy tail."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, prod
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from flint import fmpz_mat, fmpq_mat
import json, gzip, os, sys
import numpy as np
from polyblocks_fast import P,A,IX,mul,inv,cyc,index,probes
n=9
store_samples="--store-samples" in sys.argv
here=Path(__file__).resolve().parent
raw=json.loads(gzip.decompress((here/'certificate9-poly.json.gz').read_bytes()))
keys,hist,labels,ind=index(n,False)
groups=raw['gram']
def pairs(v):
 if not v:
  yield ();return
 for j in v[1:]:
  for s in pairs(tuple(k for k in v[1:] if k!=j)):yield ((v[0],j),)+s
matchings=[(i,M) for i in range(n) for M in pairs(tuple(j for j in range(n) if j!=i))]
assert len(matchings)==945 and len(labels)==364 and raw['y']=='0'
targets=[(p,ind[sum(keys[i] for i in p)],factorial(n)//prod(factorial(p.count(i)) for i in range(6))) for p in hist]

def one(y):
 g=y+1;t=y+2

 # D*6 times the inverse of the central S_3 convolution at nonsingular y,
 # with D=2(t+y)(t+2y)(t-2y).  The character formula gives degree at most two.
 def v(r):
  k=cyc(r)
  sign=(-1)**(3-k)
  standard={3:2,2:0,1:-1}[k]
  return 2*(t-2*y)+sign*(t+y)*(t+2*y)+2*standard*(t+2*y)*(t-2*y)
 V=[[v(mul(inv(p),q)) for q in P] for p in P]
 w=np.array([sum((V[o[k]][0]+V[o[k]][1])*prod(V[o[i]][o[j]] for i,j in m) for k,m in matchings) for o in labels],dtype=object)
 assert w[0]!=0
 c=[t**cyc(a)*y**(3-cyc(a)) for a in P]
 f=[c[j]-c[IX[mul(A,a)]] for j,a in enumerate(P)]
 T=[0]*len(w); U=T.copy()
 for p,o,a in targets:T[o]+=a*prod(c[j] for j in p);U[o]+=a*prod(f[j] for j in p)
 # T has n factors of g+1, so the target degree is at most 4n.
 b=np.array([g**n*(2**(n-1)*(x//t**(n//2))-z) for x,z in zip(T,U)],dtype=object)
 assert all(x%t**(n//2)==0 for x in T)
 assert w@b==0
 get=probes(n,g,1,False)
 out=[]
 retain=y==0 or (store_samples and y<=2*n+2*max(e for _,_,_,_,X,_ in groups for row in X for e in row)+1)
 for lab,sel,r,K,X,H in groups:
  assert lab in ('reg','A','B') and len(sel)==9 and len(K)==len(X)>0
  assert all(e>=0 for rr in X for e in rr)
  S=np.array(get(lab,sel,r),dtype=object)
  K=np.array([[c*g**e for c,e in zip(rr,xx)] for rr,xx in zip(K,X)],dtype=object)
  # The orbit contraction can be performed before congruence.
  nullsum=(S*w[:,None,None]).sum(axis=0)
  assert not np.any(K@nullsum@K.T),(y,lab,sel,r)
  if retain:
   KSK=K@S@K.T;i,j=np.triu_indices(len(K))
   out.append(KSK[:,i,j]*(1+(i!=j)))
 if out:
  output=np.hstack(out)
  if store_samples: np.savez(f'tail{n}_samples/node{y:02}.npz',A=output,b=b)
  if y==0:return output
 return y

if __name__=='__main__':
 if store_samples:Path(f'tail{n}_samples').mkdir(exist_ok=True)
 max_e=max(e for *_,X,H in groups for rr in X for e in rr)
 nodes=[y for y in range(12+max(2*n+2*max_e,4*n)) if y!=2]
 # The entries of V have degree at most two; w uses five factors.
 assert len(nodes)==11+max(2*n+2*max_e,4*n)
 A0=one(0)
 # This row elimination only picks a candidate anchor minor. The modular
 # elimination certifies its rank, since the original matrix is integral.
 R=A0.copy(); R=np.array(R%1000003,dtype=np.int64)
 rr=0
 for j in range(R.shape[1]):
  loc=next((i for i in range(rr,R.shape[0]) if R[i,j]),None)
  if loc is None:continue
  R[[rr,loc]]=R[[loc,rr]]
  v=pow(int(R[rr,j]),-1,1000003)
  for i in range(rr+1,R.shape[0]):
   fac=int(R[i,j])*v%1000003
   if fac:R[i,j:]=(R[i,j:]-fac*R[rr,j:])%1000003
  rr+=1
 assert rr==363
 print("Nine-copy tail: exact anchor rank 363.",flush=True)
 with ProcessPoolExecutor(min(6,os.cpu_count() or 1)) as pool:
  for y in pool.map(one,nodes[1:]):
   assert y in nodes[1:]
 print('Nine-copy tail: exact polynomial compatibility.')
