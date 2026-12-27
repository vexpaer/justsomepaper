"""Independent rational replay of seven-copy and ten-copy point certificates."""
from fractions import Fraction as Q
from math import lcm, factorial, prod
from pathlib import Path
import gzip,json,sys
from polyblocks_fast import P,A,mul,cyc,IX,index,probes,orbit
from flint import fmpz_mat

def check(file,n,want=None):
 raw=json.loads(gzip.decompress(Path(file).read_bytes()))
 y=Q(raw['y'])
 assert 0<=y<=Q(2,3) and (want is None or y==want)
 g=1+y; p,q=y.numerator,y.denominator
 assert n in (7,9,10,11,12)
 keys,hist,tags,ind=index(n,n%2==0)
 assert len(tags)=={7:154,9:364,10:113,11:756,12:207}[n]
 c=[(g+1)**cyc(r)*y**(3-cyc(r)) for r in P];f=[x-c[IX[mul(A,r)]] for x,r in zip(c,P)]
 T=[Q(0)]*len(tags);U=[Q(0)]*len(tags)
 for v in hist:
  i=ind[sum(keys[j] for j in v)]
  mult=factorial(n)//prod(factorial(v.count(j)) for j in range(6))
  T[i]+=mult*prod(c[j] for j in v);U[i]+=mult*prod(f[j] for j in v)
 probe=probes(n,p+q,q,n%2==0)
 groups=raw['gram']
 assert groups
 H=[[Q(x) for x in h] for *_,h in groups]
 den=lcm(*(x.denominator for h in H for x in h))
 extra=max(e for *_,X,h in groups for ex in X for e in ex)
 assert extra>=0
 result=[0]*len(tags)
 for (lab,sel,r,K,X,_),hh in zip(groups,H,strict=True):
  k=sel.count(2);m=k-2*r+1
  assert lab in (('reg','A') if n%2==0 else ('reg','A','B'))
  assert len(sel)==n and all(j in range(3) for j in sel) and 0<=r<=k//2
  assert len(K)==len(X)>0 and all(len(v)==m for v in K+X)
  assert all(isinstance(c,int) for row in K for c in row)
  assert all(isinstance(e,int) and e>=0 for row in X for e in row)
  count=len(K)
  ij=[(i,j) for i in range(count) for j in range(i,count)]
  assert len(ij)==len(hh)
  D=[[Q(0)]*count for i in K]
  for z,(i,j) in zip(hh,ij):D[i][j]=D[j][i]=z
  for i in range(count):
   piv=D[i][i]
   assert piv>0
   for j in range(i+1,count):
    for k in range(j,count):D[j][k]-=D[i][j]*D[i][k]/piv
  W=[[a*(p+q)**e*q**(extra-e) for a,e in zip(k,x)] for k,x in zip(K,X)]
  hh=[int(z*den)*(1+(i!=j)) for z,(i,j) in zip(hh,ij)]
  for row,M in enumerate(probe(lab,sel,r)):
   QW=[[sum(a*b for a,b in zip(m,k)) for m in M] for k in W]
   result[row]+=sum(z*sum(a*b for a,b in zip(QW[i],W[j])) for z,(i,j) in zip(hh,ij))
 scale=den*q**(2*n+2*extra)
 beta=(g+1)**(n//2)*2**(n%2)
 if "overlap_target" in raw:
  assert y==0
  beta=1/Q(raw["overlap_target"])

 residual=[scale*g**n*(2**n*t-beta*u)-2**(4*n)*beta*r for r,t,u in zip(result,T,U)]
 if raw.get('constraints')=='orthogonal_plane_average':
  assert y==0 and n%2==1
  rank_id={p:i for i,p in enumerate(tags)}
  direction=[0]*len(tags);direction[rank_id[orbit((IX[A],)*n,False)]]=1
  D=[direction]
  for p in tags:
   w=[0]*len(tags)
   for q in P:
    U=orbit(tuple(IX[mul(q,P[j])] for j in p),False)
    V=orbit(tuple(IX[mul(P[j],q)] for j in p),False)
    w[rank_id[U]]+=1;w[rank_id[V]]-=1
   if any(w):D.append(w)
  W,k=fmpz_mat(D).nullspace()
  assert k==529
  common=lcm(*(v.denominator for v in residual))
  r=fmpz_mat(1,len(tags),[int(v*common) for v in residual])
  m=(r*W).entries()
  assert not any(m[:k])
  print(f'{n}-copy exact plane-average and orthogonality quotient verified: constraint rank {len(tags)-k}.')
 else:
  assert all(v==0 for v in residual)
 print(f'{n}-copy y={y}: independently verified {len(tags)} exact identities and {len(H)} positive rational blocks')

if __name__=='__main__':
 for file in sys.argv[2:]:check(file,int(sys.argv[1]))
