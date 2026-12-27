from collections import Counter
import numpy as np
import os
from fractions import Fraction as Q
from pathlib import Path
from subprocess import check_output
from math import factorial,prod
from polyblocks_fast import P,A,IX,mul,cyc,index
class Maps:
 def __init__(self,n,groups):
  self.n=n;self.groups=groups
  self.keys,self.hist,self.labels,self.runs=index(n,n%2==0)
  self.nt=sum(len(K)*(len(K)+1)//2 for _,S,r,K,X,H in groups)
  self.maxe=max(u for *_,X,H in groups for row in X for u in row)
  self.dirs=''.join(f'{z} {j}\n' for z,j in self.runs.items())
  self.target=[]
  for p in self.hist:
   self.target.append((p,self.runs[sum(self.keys[i] for i in p)],factorial(n)//prod(factorial(v) for v in Counter(p).values())))
 def finite(self,y):
  y=Q(y);n=self.n;p,q=y.numerator,y.denominator
  g0=p+q;E=self.maxe
  data=[f'{n} {self.nt} {len(self.labels)} {len(self.runs)} {len(self.groups)} {g0} {q}\n',self.dirs]
  for lab,S,r,K,X,h in self.groups:
   data.append(f'{("reg","A","B").index(lab)} {S.count(0)} {S.count(1)} {S.count(2)} {r} {len(K)}\n')
   for k,z in zip(K,X):data.append(' '.join(str(v*g0**e*q**(E-e)) for v,e in zip(k,z))+'\n')
  r=check_output([str(Path(__file__).with_name('wh_fast_probe').absolute())],input=''.join(data).encode())
  A0=np.array([list(map(int,l.split())) for l in r.splitlines()],dtype=object)
  assert A0.shape==(len(self.labels),self.nt)
  fac=q**(2*n+2*E)
  t=y+2
  c=[t**cyc(v)*y**(3-cyc(v)) for v in P]
  f=[u-c[IX[mul(A,v)]] for u,v in zip(c,P)]
  b=[Q(0)]*len(self.labels)
  for p,o,k in self.target:
   b[o]+=k*(2**(n-n%2)*prod(c[i] for i in p)/t**(n//2)-prod(f[i] for i in p))
  return A0,np.array(b,dtype=object)*(1+y)**n*fac # objective scaled by 2**(4*n)
if __name__=='__main__':
 import json,gzip,sys,time
 from concurrent.futures import ThreadPoolExecutor
 n=int(sys.argv[1]);start=int(sys.argv[2]);end=int(sys.argv[3])
 seed=f'certificate{n}-0'+('-twirl-structural' if n%2 else '-structural')+'.json.gz'
 m=Maps(n,json.load(gzip.open(seed))['gram'])
 where=Path(f'tail{n}_samples');where.mkdir(exist_ok=True)
 def task(y):
  t=time.monotonic();a,b=m.finite(y);assert all(x.denominator==1 for x in b)
  b=np.array([int(x) for x in b],dtype=object)
  out=where/f'node{y:02}.npz'
  if out.exists():
   old=np.load(out,allow_pickle=True)
   assert np.array_equal(a,old['A']) and np.array_equal(b,old['b']),y
   print(y,'exact matched existing Python sample',round(time.monotonic()-t,2),flush=True)
  else:
   tmp=out.with_name(f'fast-{out.name}');np.savez_compressed(tmp,A=a,b=b);tmp.replace(out)
   print(y,'new',round(time.monotonic()-t,2),flush=True)
 with ThreadPoolExecutor(max_workers=max(1,int(os.environ.get('WHFAST_JOBS','2')))) as ex:
  list(ex.map(task,range(start,end+1)))
