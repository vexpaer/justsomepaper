#!/usr/bin/env python3
"""Reconstruct the 495 rigorous integer upper bounds from frozen exact maxima."""
from fractions import Fraction as F
from pathlib import Path
from math import ceil
import json,sys
D={tuple(map(int,k.split(','))):v for k,v in json.loads(Path('exact5_certificate.json').read_text()).items()}
counts=[(a,b,c,d,8-a-b-c-d) for a in range(9) for b in range(9-a) for c in range(9-a-b) for d in range(9-a-b-c)]
SD={k:[d for d in range(1,6) for _ in range(k[d-1])] for k in counts}
def direct(a):
 n=len(a);dp=[[0]*n for _ in range(1<<n)]
 for i in range(n):dp[1<<i][i]=1
 for m in range(1,1<<n):
  for i in range(n):
   if dp[m][i]:
    for j in range(n):
     if a[i]>>j&1 and not(m>>j&1):dp[m|1<<j][j]+=dp[m][i]
 S=sum(dp[-1]);R=sum((a[i]>>j&1)*(a[j]>>i&1)for i in range(n)for j in range(i));T=sum((a[i]>>j&1)*(a[j]>>k&1)*(a[k]>>i&1)for i in range(n)for j in range(n)for k in range(n))
 return S+24*R+2*T
for k,z in D.items():
 a=z['masks'];assert len(a)==8 and all(not (m>>i&1) for i,m in enumerate(a))
 assert sorted(m.bit_count()for m in a)==SD[k] and direct(a)==z['max']
 if '--replay' in sys.argv:
  ss=Path('mixed5-'+'-'.join(map(str,k))+'.log').read_text().splitlines()[-1].split()
  assert ss[0]=='MAX' and int(ss[6])==z['max'] and int(ss[ss.index('prefix')+1])==z['prefixes'] and int(ss[ss.index('leaves')+1])==z['partial_paths']
U={}
for k in counts:
 t=SD[k]
 def bound(k0,z):
  out=F(z['max'])
  for a,b in zip(t,SD[k0]):
   if a>b:out*=F(a,b)
  return out
 U[k]=ceil(min(bound(k0,z) for k0,z in D.items()))
 if k in D:assert U[k]==D[k]['max']
# Check componentwise monotonicity on cover relations.
for k,v in U.items():
 for j in range(4):
  if k[j]:
   kk=list(k);kk[j]-=1;kk[j+1]+=1;assert U[tuple(kk)]>=v
s=''.join(' '.join(map(str,(*k,v)))+'\n' for k,v in sorted(U.items()))
if Path('upper5.txt').exists():assert Path('upper5.txt').read_text()==s
else:Path('upper5.txt').write_text(s)
print('Exact maxima and witnesses',len(D),'rigorous upper bounds',len(U),'PASS')
