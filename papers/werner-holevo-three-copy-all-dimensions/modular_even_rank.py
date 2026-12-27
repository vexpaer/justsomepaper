"""Regenerate the fixed-dimensional integer coefficient matrix over a prime field."""
from fractions import Fraction as Q
from pathlib import Path
from subprocess import check_output
from flint import nmod_mat
import os,json,gzip,sys,numpy as np
from wh_fast_wrapper import Maps

def modular_matrix(m,y,p0):
 p,q=y.numerator,y.denominator
 g0=p+q;E=m.maxe;n=m.n
 data=[f'{n} {m.nt} {len(m.labels)} {len(m.runs)} {len(m.groups)} {g0} {q}\n',m.dirs]
 for lab,S,r,K,X,h in m.groups:
  data.append(f'{("reg","A","B").index(lab)} {S.count(0)} {S.count(1)} {S.count(2)} {r} {len(K)}\n')
  for k,z in zip(K,X):data.append(' '.join(str(v*g0**e*q**(E-e)%p0) for v,e in zip(k,z))+'\n')
 raw=check_output([str(Path(__file__).with_name('wh_mod_probe').absolute())],input=''.join(data).encode(),env={**os.environ,'WH_MOD_PRIME':str(p0)})
 return [list(map(int,row.split())) for row in raw.splitlines()]

if __name__=='__main__':
 n=int(sys.argv[1]);ds=list(map(int,sys.argv[2:]))
 for d in ds:
  y=Q(2,d-1)
  label=str(y).replace('/','_')
  f=next(z for z in (Path(f'certificate{n}-{label}-charts.json.gz'),Path(f'certificate{n}-{label}-structural.json.gz'),Path(f'public111/source/certificate{n}-{label}-charts.json.gz')) if z.exists())
  dat=json.load(gzip.open(f));assert Q(dat['y'])==y
  m=Maps(n,dat['gram']);p=1000003
  for p in (1000003,1000033,1000037):
   M=modular_matrix(m,y,p); assert len(M)==len(m.labels) and len(M[0])==m.nt
   r=nmod_mat(M,p).rank()
   if r==len(m.labels)-1:break
  assert r==len(m.labels)-1,(d,r)
  print(f'{n}-copy d={d}: exact rational rank lower bound {r} via prime {p}',flush=True)
