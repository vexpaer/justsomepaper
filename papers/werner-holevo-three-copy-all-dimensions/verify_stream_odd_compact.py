"""Independent streaming rank and Gram verification, supporting the LA lift."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from math import lcm
from flint import fmpz_mat,fmpq_mat,fmpq,nmod_mat
import numpy as np,os,json,gzip,sys
sys.set_int_max_str_digits(0)
from verify_fast_odd import Maps,weighted_match,equalities
from verify_structural_tail import local_checks,group_scale
from verify_lift_local import lift_local_checks,lift_group_scale
from polyblocks_fast import P,A,IX,mul,cyc,orbit
from odd_optimizer_variance import variance_column
from compact_plane_quotient import sparse_basis

def check(n,file,rank=False):
 cert=json.load(gzip.open(file));y=Q(cert['y']);p,q=y.numerator,y.denominator
 assert n%2 and 0<=y<=Q(2,3) and cert['constraints']=='orthogonal_plane_average'
 g=cert['gram']
 spots=[i for i,b in enumerate(g) if b[0]=='variance']
 assert len(spots)<=1
 var=None; varindex=None
 if spots:
  assert cert['odd_optimizer_variance'] is True and y==0
  j=spots[0]
  varindex=sum(len(u[3])*(len(u[3])+1)//2 for u in g[:j])
  t=g.pop(j)
  assert t[:5]==['variance',[0]*n,0,[[1]],[[0]]] and len(t[5])==1
  var=Q(t[5][0]);assert var>0
 m=Maps(n,g);nr=len(m.labels);E=m.maxe
 if y:
  # Finite exact equality uses the same single polynomial orthogonality row.
  q0,q1=y.numerator,y.denominator; tt=q0+2*q1
  trc=[tt**cyc(r)*q0**(3-cyc(r)) for r in P];oo={}
  from math import prod
  for v,o,k in m.target:
   oo[o]=oo.get(o,0)+k*prod(trc[IX[mul(A,P[j])]] for j in v)
  D,W=sparse_basis(m.labels,n,{i:v for i,v in oo.items() if v})
 else:D,W=sparse_basis(m.labels,n)
 w0=weighted_match(m,y);assert w0[0]>0
 assert all(sum(w0[i]*v for i,v in r.items())==0 for r in D)
 if spots:
  raw=variance_column(n,y)
  assert len(raw)==nr and not sum(a*b for a,b in zip(w0,raw,strict=True))
 lift=any(b[0]=='LA' for b in g)
 vals=[]
 for typ,S,r,K,X,H in g:
  dim=len(K);j=S.count(2);m0=j-2*r+1
  assert typ in ('reg','A','B','LA') and len(S)==n and all(c in (0,1,2) for c in S)
  assert 0<=r<=j//2 and dim>0 and len(X)==dim and all(len(a)==m0 for a in K+X)
  assert all(type(c)==int for a in K for c in a)
  assert all(type(c)==int and c>=0 for a in X for c in a)
  if typ=='LA':lift_group_scale(S,r,K,X)
  else:group_scale(typ,S,r,K,X,n)
  h=[Q(v) for v in H];vals+=h
  M=fmpq_mat(dim,dim)
  for (i,j),z in zip(combinations_with_replacement(range(dim),2),h,strict=True):M[i,j]=M[j,i]=fmpq(z.numerator,z.denominator)
  for i in range(dim):
   v=M[i,i];assert v>0,(typ,S,r,i)
   for j in range(i+1,dim):
    for k in range(j,dim):M[j,k]-=M[i,j]*M[i,k]/v
 t=y+2;c=[t**cyc(r)*y**(3-cyc(r)) for r in P];ff=[v-c[IX[mul(A,r)]] for r,v in zip(P,c)]
 b=[Q(0)]*nr
 fac=(1+y)**n*q**(2*n+2*E)/2**(4*n)
 for v,o,j in m.target:
  b[o]+=j*(2**(n-1)*np.prod([c[k] for k in v],dtype=object)/t**(n//2)-np.prod([ff[k] for k in v],dtype=object))*fac
 assert sum(int(a)*b for a,b in zip(w0,b,strict=True))==0
 if spots:
  # Rational scaling matches the ordinary contraction matrix, where the
  # square-root-free kernel weights were cleared by q**(2*E).
  b=[v-var*c*q**(2*E) for v,c in zip(b,raw,strict=True)]
 L=lcm(*(v.denominator for v in vals),*(v.denominator for v in b))
 V=[int(v*L) for v in vals];R=[int(v*L) for v in b]
 g0=p+q
 prime=1000003
 if rank or not y:
  total=m.nt+bool(spots)
  if 'rank_cols' in cert:
   ind=sorted(cert['rank_cols']);assert len(ind)==len(set(ind))==len(W)-1 and 0<=ind[0] and ind[-1]<total
  else:ind=list(range(total))
  pd={(j-int(bool(spots) and j>varindex)):i for i,j in enumerate(ind) if j!=varindex}
  rcols=np.empty((len(W),len(ind)),dtype=np.int32)
  Ws=[[(i,v%prime) for i,v in x.items() if v%prime] for x in W]
  if spots and varindex in ind:
   rcols[:,ind.index(varindex)]=[sum(a*raw[i] for i,a in w.items())*pow(q,2*E,prime)%prime for w in W]
 else:pd={}
 local_checks()
 if lift:lift_local_checks()
 with TemporaryDirectory(prefix='odd-replay-') as tmp:
  fp=Path(tmp)/'source.in'
  rank_id={a:i for i,a in enumerate(m.labels)}
  with fp.open('wt') as out:
   out.write(f'{n} {m.nt} {nr} {len(m.runs)} {len(g)} {g0} {q}\n')
   out.write(m.dirs)
   if lift:
    for a in m.hist:
     k0=sum(m.keys[i] for i in a)
     u0=Counter()
     for s in P:u0[rank_id[orbit(tuple(IX[mul(s,P[i])] for i in a),False)]]+=3
     u0[m.runs[k0]]-=2
     u=[(i,v) for i,v in u0.items() if v]
     out.write(f'{k0} {len(u)} '+' '.join(f'{i} {v}' for i,v in u)+'\n')
   for typ,S,r,K,X,H in g:
    out.write(f'{("reg","A","B","LA").index(typ)} {S.count(0)} {S.count(1)} {S.count(2)} {r} {len(K)}\n')
    for v,e in zip(K,X):out.write(' '.join(str(x*g0**j*q**(E-j)) for x,j in zip(v,e))+'\n')
  env={**os.environ,'WHFAST_CACHE_LIMIT':'1'}
  if lift:env['WH_LIFT']='1'
  else:env.pop('WH_LIFT',None)
  with fp.open() as inp,Popen(['./wh_stream_lift' if lift else './wh_stream_probe'],stdin=inp,stdout=PIPE,env=env) as stream:
   at=0
   for j,entry in enumerate(g):
    d=len(entry[3]);dim=d*(d+1)//2
    assert tuple(map(int,stream.stdout.readline().split()))==(j,nr,dim)
    T=np.array([list(map(int,stream.stdout.readline().split())) for _ in range(nr)],dtype=object)
    assert T.shape==(nr,dim) and not np.any(w0@T)
    v=V[at:at+dim]
    corr=(fmpz_mat(T.tolist())*fmpz_mat([[i] for i in v])).entries()
    R=[u-int(x) for u,x in zip(R,corr,strict=True)]
    slots=[k for k in range(dim) if at+k in pd]
    if slots:
     a=(T[:,slots]%prime).astype(np.int64)
     rcols[:,[pd[at+k] for k in slots]]=np.stack([sum(c*a[j] for j,c in ww)%prime for ww in Ws]).astype(np.int32)
    at+=dim
    if j%100==0:print('replayed',j,'of',len(g),'blocks',flush=True)
   assert stream.wait()==0 and at==m.nt
 assert not any(sum(a*R[i] for i,a in v.items()) for v in W)
 if pd:
  rk=nmod_mat(rcols.tolist(),prime).rank()
  assert rk==len(W)-1,(rk,len(W));print('exact projected rank',rk,'at y=',y,flush=True)
 print(n,'copy plane-average certificate',y,nr,'identities modulo',nr-len(W),'verified equality directions;',len(g),'strict blocks',flush=True)

if __name__=='__main__':
 for f in sys.argv[2:]:
  if f!='--rank':check(int(sys.argv[1]),f,'--rank' in sys.argv)
