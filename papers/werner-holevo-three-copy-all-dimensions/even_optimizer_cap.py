"""A scalar cubic local-marginal cap column for an even diagonal maximizing pair."""
from collections import Counter
from fractions import Fraction as Q
from math import factorial,prod
from polyblocks_fast import index,A,IX,P,mul,cyc
CYCLE=(1,2,0)
def column(n,y=Q(0)):
 t=y+2
 c=[t**cyc(p)*y**(3-cyc(p)) for p in P]
 p2=[c[IX[mul(A,u)]] for u in P]
 p3=[c[IX[mul(CYCLE,u)]] for u in P]
 invd=y/t
 v=[(1+4*invd)*x-2*z-(invd+2*invd**2)*w for x,z,w in zip(p2,p3,c)]
 keys,hist,tags,indexes=index(n,True)
 out=[Q(0)]*len(tags)
 for tup in hist:
  j=indexes[sum(keys[i] for i in tup)]
  k=factorial(n)//prod(factorial(s) for s in Counter(tup).values())
  out[j]+=k*sum(v[i]*prod(c[a] for b,a in enumerate(tup) if b!=j0) for j0,i in enumerate(tup))
 return out
if __name__=='__main__':
 import numpy as np,sys
 from verify_structural_tail import w0
 n=int(sys.argv[1]); col=column(n)
 w=[w0(t,n) for t in index(n,True)[2]]
 assert all(v.denominator==1 for v in col) and not sum(a*b for a,b in zip(w,col))
 d=np.load(f'endpoint{n}-odd-pencil.npz',allow_pickle=True)
 data={k:d[k] for k in d.files}
 import json
 groups=json.loads(str(data['groups']))
 groups.append(['cap',[0]*n,0,[[1]],[[0]],[]])
 data['groups']=json.dumps(groups,separators=(',',':'))
 T=data['T']; data['T']=np.column_stack([T,np.array(list(map(int,col)),dtype=T.dtype)])
 np.savez_compressed(f'endpoint{n}-cap-pencil.npz',**data)
 print('verified exact benchmark-annihilating cap with',sum(bool(x) for x in col),'nonzero coordinates')
