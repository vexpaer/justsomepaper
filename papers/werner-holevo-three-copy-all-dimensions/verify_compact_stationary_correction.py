"""Independent streaming rank and Gram verification, supporting the LA lift."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations_with_replacement
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import Popen,PIPE
from math import lcm
import lzma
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
 cert=json.load(lzma.open(file,'rt'));y=Q(0);p,q=0,1
 bits=cert['dyadic_bits'];assert bits==4*n+300
 L=1<<bits; drop=cert['drop']; assert drop==2
 assert n%2 and 0<=y<=Q(2,3) and cert['constraints']=='orthogonal_plane_average'
 assert cert['stationary_sector'] is True and y==0
 g=[v for v in cert['gram'] if v[0] in ('reg','A','B','LA')]
 extra=cert['gram'][len(g):]
 assert cert['gram']==g+extra and extra
 from odd_stationarity_columns import columns
 from odd_sector_stationarity import sector_columns
 mapping={'variance':variance_column(n,y),**{f'quadratic-{j}':v for j,v in enumerate(columns(n,y))},**sector_columns(n,y)}
 scalars=[]
 for typ,S,r,K,X,H in extra:
  assert typ in mapping and S==[0]*n and r==0 and K==[[1]] and X==[[0]] and len(H)==1
  a=Q(int(H[0]),L)
  scalars.append((a,mapping[typ]))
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
 for aa,col in scalars:
  assert len(col)==nr and not sum(a*b for a,b in zip(w0,col,strict=True))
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
  assert len(H)==dim*(dim+1)//2
  h=[Q(int(v),L) for v in H]; vals+=h
 t=y+2;c=[t**cyc(r)*y**(3-cyc(r)) for r in P];ff=[v-c[IX[mul(A,r)]] for r,v in zip(P,c)]
 b=[Q(0)]*nr
 fac=(1+y)**n*q**(2*n+2*E)/2**(4*n)
 for v,o,j in m.target:
  b[o]+=j*(2**(n-1)*np.prod([c[k] for k in v],dtype=object)/t**(n//2)-np.prod([ff[k] for k in v],dtype=object))*fac
 assert sum(int(a)*b for a,b in zip(w0,b,strict=True))==0
 for aa,col in scalars:
  b=[v-aa*c for v,c in zip(b,col,strict=True)]
 assert all(L%v.denominator==0 for v in vals) and all(L%v.denominator==0 for v in b)
 V=[int(v*L) for v in vals];R=[int(v*L) for v in b]
 V+= [int(a*L) for a,_ in scalars]
 g0=p+q
 prime=1000003
 if rank or not y:
  total=m.nt+len(scalars)
  ind=sorted(cert['rank_cols']);assert len(ind)==len(set(ind))==len(W)-1 and 0<=ind[0] and ind[-1]<total
  pd={j:i for i,j in enumerate(ind) if j<m.nt}
  rcols=np.empty((len(W),len(ind)),dtype=np.int32)
  selected_cols={}
  Ws=[list(x.items()) for x in W]
  for j,col in enumerate(ind):
   if col>=m.nt:
    u=scalars[col-m.nt][1]
    cx=[sum(a*u[i] for i,a in w.items()) for w in W]
    assert all(Q(xx).denominator==1 for xx in cx)
    selected_cols[j]=list(map(int,cx))
    rcols[:,j]=[v%prime for v in selected_cols[j]]
 else:pd={}
 local_checks()
 if lift:lift_local_checks()
 from multiprocessing import get_context
 import pickle
 widths=[len(u[3])*(len(u[3])+1)//2 for u in g]
 starts=np.r_[0,np.cumsum(widths)].tolist()
 def worker(chunk, workpath, outpath, worker_id):
  fp=Path(workpath)
  rank_id={a:i for i,a in enumerate(m.labels)}
  with fp.open('wt') as out:
   out.write(f'{n} {sum(widths[j] for j in chunk)} {nr} {len(m.runs)} {len(chunk)} {g0} {q}\n')
   out.write(m.dirs)
   if lift:
    for aa in m.hist:
     k0=sum(m.keys[i] for i in aa)
     u0=Counter()
     for s in P:u0[rank_id[orbit(tuple(IX[mul(s,P[i])] for i in aa),False)]]+=3
     u0[m.runs[k0]]-=2
     u=[(i,v) for i,v in u0.items() if v]
     out.write(f'{k0} {len(u)} '+' '.join(f'{i} {v}' for i,v in u)+'\n')
   for j in chunk:
    typ,S,r,K,X,H=g[j]
    out.write(f'{("reg","A","B","LA").index(typ)} {S.count(0)} {S.count(1)} {S.count(2)} {r} {len(K)}\n')
    for v,e in zip(K,X):out.write(' '.join(str(x*g0**j*q**(E-j)) for x,j in zip(v,e))+'\n')
  env={**os.environ,'WHFAST_CACHE_LIMIT':'1'}
  if lift:env['WH_LIFT']='1'
  else:env.pop('WH_LIFT',None)
  rr=[0]*nr;idx=[];mat=[]
  with fp.open() as inp,Popen(['./wh_stream_lift' if lift else './wh_stream_probe'],stdin=inp,stdout=PIPE,env=env) as stream:
   for k,j in enumerate(chunk):
    at=starts[j];dim=widths[j]
    assert tuple(map(int,stream.stdout.readline().split()))==(k,nr,dim)
    T=np.array([list(map(int,stream.stdout.readline().split())) for _ in range(nr)],dtype=object)
    assert T.shape==(nr,dim) and not np.any(w0@T)
    v=V[at:at+dim]
    corr=(fmpz_mat(T.tolist())*fmpz_mat([[i] for i in v])).entries()
    rr=[u+int(x) for u,x in zip(rr,corr,strict=True)]
    slots=[k for k in range(dim) if at+k in pd]
    if slots:
     aa=T[:,slots]
     idx.extend(pd[at+k] for k in slots)
     mat.extend(zip(*[list(map(int,sum(c*aa[j] for j,c in ww))) for ww in Ws],strict=True))
    if k%75==0:print('worker',worker_id,'replayed',k,'of',len(chunk),'blocks',flush=True)
   assert stream.wait()==0
  temp=outpath.with_name(outpath.name+'.tmp')
  with temp.open('wb') as out:pickle.dump((rr,idx,mat),out,protocol=5)
  temp.replace(outpath)
  print('finished exact block shard',worker_id,len(chunk),flush=True)
 def split(nb):
  # Keep work with the same local Schur polynomial together. Cut-cache
  # sharing is optional for correctness; every raw coefficient is replayed.
  from collections import defaultdict
  dd=defaultdict(list)
  for i,(typ,S,r,*_) in enumerate(g):dd[typ,S.count(2),r].append(i)
  pile=[[]for i in range(nb)];cost=[0]*nb
  for w,ii in sorted(dd.items(),key=lambda e:-(e[0][1]+1)**4-18*sum(widths[i] for i in e[1])):
   j=min(range(nb),key=lambda t:cost[t])
   pile[j]+=ii;cost[j]+=(w[1]+1)**4+18*sum(widths[i] for i in ii)
  # The native stream uses a deliberately tiny cache. Ordering a shard
  # by its Schur block keeps identical local polynomial expansions contiguous.
  key=lambda i: ((1 if g[i][0]=='LA' else ('reg','A','B').index(g[i][0])),g[i][1].count(2),g[i][2],i)
  return [sorted(ii,key=key) for ii in pile if ii]
 nb=max(1,min(12,int(os.getenv('WHVERIFY_WORKERS','4'))))
 ns=max(nb,min(40,int(os.getenv('WHVERIFY_CHUNKS',str(nb)))))
 chunks=split(ns)
 assert sorted(j for p in chunks for j in p)==list(range(len(g)))
 import hashlib
 from contextlib import nullcontext
 keep=os.getenv('WHVERIFY_STATE')
 with (nullcontext(keep) if keep else TemporaryDirectory(prefix='odd-replay-')) as tmp:
  root=Path(tmp);root.mkdir(exist_ok=True,parents=True)
  signature={'n':n,'r':bool(rank),'parts':chunks,
   'document':hashlib.sha256(Path(file).read_bytes()).hexdigest(),
   'python':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
   'native':hashlib.sha256(Path('wh_stream_lift' if lift else 'wh_stream_probe').read_bytes()).hexdigest()}
  meta=root/'manifest.json'
  if meta.exists():assert json.loads(meta.read_text())==signature
  else:meta.write_text(json.dumps(signature))
  procs=[];outputs=[];ctx=get_context('fork')
  for j,ii in enumerate(chunks):
   src=root/f'input{j}';out=root/f'partial{j}'
   outputs.append((ii,out))
   if out.exists():
    print('resuming independently computed saved shard',j,len(ii),flush=True);continue
   proc=ctx.Process(target=worker,args=(ii,src,out,j))
   proc.start();procs.append(proc)
   if len(procs)>=nb:
    p=procs.pop(0);p.join();assert p.exitcode==0
  for p in procs:p.join();assert p.exitcode==0
  seen=[]
  for ii,o in outputs:
   with o.open('rb') as z:rr,idx,A0=pickle.load(z)
   assert len(rr)==nr
   assert sorted(idx)==sorted(pd[z] for j in ii for z in range(starts[j],starts[j]+widths[j]) if z in pd)
   assert len(idx)==len(A0)
   for j,col in zip(idx,A0,strict=True):
    assert len(col)==len(W) and j not in selected_cols
    selected_cols[j]=col
    rcols[:,j]=[v%prime for v in col]
   seen.extend(idx)
   R=[u-v for u,v in zip(R,rr,strict=True)]
  assert len(set(seen))==len(seen)==len(pd)
 v=[sum(a*R[i] for i,a in w.items()) for w in W]
 assert len(selected_cols)==len(W)-1
 if rank:
  rk=nmod_mat(rcols.tolist(),prime).rank()
  assert rk==len(W)-1,(rk,len(W));print('exact projected rank',rk,'at y=',y,flush=True)
 del rcols
 # Determine the exact rational correction from the independently
 # generated raw coefficients. Check also the dropped coefficient.
 N=len(W);k=len(ind);C=fmpz_mat(k,k)
 omit=[0]*k
 for j in range(k):
  col=selected_cols.pop(j);omit[j]=col[drop]
  for i,x in enumerate(col):
   if i!=drop and x:C[i-(i>drop),j]=x
 b=fmpz_mat([[x]for i,x in enumerate(v)if i!=drop])
 print('begin exact reconstruction on selected pivot',k,flush=True)
 D=C.solve(b)
 Num,den=D.numer_denom()
 assert C*Num==b*den and sum(x*y for x,y in zip(omit,Num.entries(),strict=True))==v[drop]*den
 del C
 result=[Q(x,L)for x in V]
 for j,c in zip(ind,Num.entries(),strict=True):result[j]+=Q(int(c),int(den)*L)
 from rational_gram_interval import strict_gram
 p0=0
 for G in cert['gram']:
  dim=len(G[3]);d=dim*(dim+1)//2
  h=result[p0:p0+d];p0+=d
  assert strict_gram(h,dim),(G[:3],'exact corrected Gram must be strictly positive')
 assert p0==len(result)
 print(n,'copy compact stationary-sector exact certificate',y,nr,'identities modulo',nr-len(W),'verified equality directions;',len(g),'strict Gram blocks plus',len(scalars),'positive scalars',flush=True)

if __name__=='__main__':
 for f in sys.argv[2:]:
  if f!='--rank':check(int(sys.argv[1]),f,'--rank' in sys.argv)
