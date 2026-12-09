"""Exact replay of a plane-averaged odd-power rational Gram witness."""
from itertools import combinations_with_replacement
from fractions import Fraction as Q
from functools import lru_cache
from math import lcm,gcd
from pathlib import Path
from flint import fmpz_mat,fmpq_mat,fmpq,nmod_mat
import numpy as np
import json,gzip,sys
sys.set_int_max_str_digits(0)
from wh_fast_wrapper import Maps
from polyblocks_fast import P,A,B,IX,mul,inv,cyc,orbit
from verify_structural_tail import w0,local_checks,group_scale

def weighted_match(m,y):
 p,q=y.numerator,y.denominator
 t=p+2*q
 def V(r):
  c=cyc(r)
  return 2*(t-2*p)*q+(-1)**(3-c)*(t+p)*(t+2*p)+2*{3:2,2:0,1:-1}[c]*(t+2*p)*(t-2*p)
 M=[[V(mul(inv(i),j)) for j in P] for i in P]
 S=[M[0][j]+M[IX[B]][j] for j in range(6)]
 @lru_cache(None)
 def even(u):
  if not any(u):return 1
  i=next(i for i,v in enumerate(u) if v)
  w=list(u);w[i]-=1
  ans=0
  for j,v in enumerate(w):
   if not v:continue
   w[j]-=1;ans+=v*M[i][j]*even(tuple(w));w[j]+=1
  return ans
 def odd(u):
  z=0
  w=list(u)
  for i,v in enumerate(w):
   if v:
    w[i]-=1;z+=v*S[i]*even(tuple(w));w[i]+=1
  return z
 choose=odd if m.n%2 else even
 return np.array([choose(tuple(a.count(j) for j in range(6))) for a in m.labels],dtype=object)

def equalities(m,y):
 tags=m.labels;n=m.n;rank_id={v:i for i,v in enumerate(tags)}
 D=[]
 z=[0]*len(tags)
 if y==0:z[rank_id[orbit((IX[A],)*n,False)]]=1
 else:
  p,q=y.numerator,y.denominator;t=p+2*q
  c=[t**cyc(r)*p**(3-cyc(r)) for r in P]
  for v,o,k in m.target:z[o]+=k*np.prod([c[IX[mul(A,P[j])]] for j in v],dtype=object)
 D.append([int(v) for v in z])
 for p in tags:
  w=[0]*len(tags)
  for q in P:
   L=orbit(tuple(IX[mul(q,P[j])] for j in p),False)
   R=orbit(tuple(IX[mul(P[j],q)] for j in p),False)
   w[rank_id[L]]+=1;w[rank_id[R]]-=1
  if any(w):D.append(w)
 W,k=fmpz_mat(D).nullspace()
 W=[[int(W[i,j]) for i in range(len(tags))] for j in range(k)]
 W=[[a//gcd(*r) for a in r] for r in W]
 return D,W

def check(n,file):
 a=json.load(gzip.open(file));y=Q(a['y'])
 assert a['constraints']=='orthogonal_plane_average' and 0<=y<=Q(2,3) and n%2==1
 g=a['gram']; assert g
 m=Maps(n,g);D,W=equalities(m,y)
 vals=[]
 for lab,S,r,K,X,H in g:
  d=len(K);L=S.count(2)-2*r+1
  assert lab in ('reg','A','B') and len(S)==n and all(v in (0,1,2) for v in S)
  assert 0<=r<=S.count(2)//2 and d>0 and len(X)==d and all(len(v)==L for v in K+X)
  assert all(type(v)==int for row in K for v in row)
  assert all(type(v)==int and v>=0 for row in X for v in row)
  if y==0:group_scale(lab,S,r,K,X,n)
  h=[Q(v) for v in H];vals+=h
  Z=fmpq_mat(d,d)
  for (i,j),v in zip(combinations_with_replacement(range(d),2),h,strict=True):Z[i,j]=Z[j,i]=fmpq(v.numerator,v.denominator)
  for i in range(d):
   p=Z[i,i];assert p>0,(file,lab,i)
   for j in range(i+1,d):
    for k in range(j,d):Z[j,k]-=Z[i,j]*Z[i,k]/p
 A,b=m.finite(y)
 w=weighted_match(m,y)
 assert w[0]>0 and not np.any(w@A) and not np.any(w@b)
 assert all(sum(int(v)*a for v,a in zip(w,d,strict=True))==0 for d in D)
 rhs=[z/2**(4*n) for z in b]
 den=lcm(*(x.denominator for x in vals),*(x.denominator for x in rhs))
 r=fmpz_mat([[int(v*den)] for v in rhs])-fmpz_mat(A.tolist())*fmpz_mat([[int(v*den)] for v in vals])
 wf=fmpz_mat(W)
 assert not any((wf*r).entries())
 if y==0:
  local_checks()
  assert [int(q) for q in w]==[int(w[0])//w0(m.labels[0],n)*w0(q,n) for q in m.labels]
 if y==0 or '--rank' in sys.argv:
  p0=1000003
  Am=(A%p0).astype(np.int64)
  Aq=np.stack([sum((int(v)%p0)*Am[j] for j,v in enumerate(u) if v)%p0 for u in W])
  rk=nmod_mat(Aq.tolist(),p0).rank()
  assert rk==len(W)-1,(rk,len(W)); print('exact projected rank',rk,'at y=',y,flush=True)
 print(n,'copy plane-average certificate',y,len(m.labels),'identities modulo',len(m.labels)-len(W),'verified equality directions;',len(g),'strict blocks',flush=True)
if __name__=='__main__':
 for file in sys.argv[2:]:
  if file!='--rank':check(int(sys.argv[1]),file)
