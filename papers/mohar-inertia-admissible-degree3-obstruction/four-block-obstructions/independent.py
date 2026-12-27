# Reconstruct the inequalities by actual Boolean cube submasks, not binomial formulas.
from collections import Counter
from verify import build_kblock, build_sk_pairs_mz
def check(q,s,orbit,incoming):
 groups={}
 for m in range(1<<q):groups.setdefault(orbit(m),m)
 keys=sorted(groups,key=lambda k: (tuple(-c for c in k[0]),k[1]) if isinstance(k[0],tuple) else k)
 objs=[k for k in keys if k!=orbit((1<<q)-1)]
 idx={k:j for j,k in enumerate(objs)}
 rows=[]
 for k,t in groups.items():
  if t.bit_count()<=s:continue
  v=[0]*len(objs)
  u=t
  while True:
   if u!=(1<<q)-1:v[idx[orbit(u)]]+=(-1)**(t.bit_count()-u.bit_count())
   if u==0:break
   u=(u-1)&t
  rows.append((tuple(v),int(t==(1<<q)-1)))
 _,A,b,n=incoming
 assert len(objs)==n
 assert Counter(rows)==Counter((tuple(a),z) for a,z in zip(A,b)),(q,s)
 return len(rows)
def blocks(p):
 masks=[];off=0
 for a in p:masks.append(((1<<a)-1)<<off);off+=a
 return lambda m:tuple((m&x).bit_count() for x in masks)
def skew(k,b,z):
 L=[(w,y) for w in range(b+1) for y in range(2)]
 def key(m):
  cnt=[0]*len(L)
  for i in range(k):
   w=((m>>(i*(b+1)))&((1<<b)-1)).bit_count()
   y=(m>>(i*(b+1)+b))&1
   cnt[L.index((w,y))]+=1
  return (tuple(cnt),(m>>(k*(b+1))).bit_count())
 return key
spec=[((5,1,1,1),3),((4,2,1,1),3),((3,3,1,1),3),((6,1,1,1),3),((5,2,1,1),3),((4,3,1,1),3),((4,2,2,1),3),((3,3,2,1),3),((7,1,1,1),3),((6,2,1,1),3),((8,1,1,1),4),((7,2,1,1),4),((9,1,1,1),4),((10,1,1,1),4),((11,1,1,1),5),((7,3,1),4),((7,2,2),4),((6,4,1),4),((6,3,2),4),((5,4,2),4)]
n=sum(check(sum(p),s,blocks(p),build_kblock(p,s)) for p,s in spec)
for k,b,z in [(3,1,2),(2,2,2)]:n+=check(k*(b+1)+z,3,skew(k,b,z),build_sk_pairs_mz(k,b,z,3))
print('22 independently reconstructed complete orbit systems;',n,'exact rows match')
