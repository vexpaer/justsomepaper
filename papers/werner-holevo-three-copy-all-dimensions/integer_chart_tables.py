"""Write numeric scouting tables using exact divided differences, in row batches."""
import sys
from pathlib import Path
import numpy as np
n=int(sys.argv[1])
data=Path(f'tail{n}_samples')
nodes=[i for i in range((2*n+10)+2) if i!=2]
assert len(nodes)==2*n+11
assert all((data/f'node{i:02}.npz').exists() for i in nodes), 'wait for exact polynomial sample files'
def coefficient(nodes,vals):
 d=len(vals); ans=np.zeros((d,)+vals[0].shape,dtype=object); bas=[1]
 for k in range(d):
  for j,p in enumerate(bas):
   if p:ans[j]+=p*vals[0]
  if len(vals)==1:break
  DD=[]
  for j,(z0,z1) in enumerate(zip(vals,vals[1:])):
   d0=nodes[j+k+1]-nodes[j];tz=z1-z0
   assert np.all(tz%d0==0)
   DD.append(tz//d0)
  vals=DD
  bas=[a-nodes[k]*b for a,b in zip([0]+bas,bas+[0])]
 return ans
C=[np.load(data/f'node{i:02}.npz',allow_pickle=True) for i in nodes]
# Preserve integer data for sampled proof recipes; this float table is for scouts only.
m,q=C[0]['A'].shape
cache=Path(f'coefficient_samples_{n}');cache.mkdir(exist_ok=True)

stride=12
for k,c in zip(nodes,C):
 f=cache/f'node-{k:03}'
 if not f.is_dir():
  f.mkdir()
  obj=c['A']
  for j in range(0,m,stride):np.save(f/f'{j:03}.npy',obj[j:j+stride,:],allow_pickle=True)
  del obj
cs=np.lib.format.open_memmap(f'coeff{n}-int.npy',mode='w+',dtype=np.int64,shape=(len(nodes),m,q))
for j in range(0,m,stride):
 vals=[np.load(cache/f'node-{k:03}'/f'{j:03}.npy',allow_pickle=True) for k in nodes]
 out=coefficient(nodes,vals)
 down=out.astype(np.int64)
 assert np.all(down.astype(object)==out)
 cs[:,j:j+stride,:]=down
 print('rows',j,'to',min(j+stride,m),flush=True)
cs.flush()
