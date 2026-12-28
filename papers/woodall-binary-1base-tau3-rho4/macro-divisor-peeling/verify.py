from itertools import product
from math import gcd
from functools import reduce
import random
def audit(edges,cap,n,m):
 deg=[0]*(n+m)
 for (x,y),a in zip(edges,cap):deg[x]+=a;deg[n+y]+=a
 g=reduce(gcd,deg)
 if g<1:return 0
 # require connected support
 seen={0}
 while True:
  new=seen|{x for (x,y),a in zip(edges,cap) if a and n+y in seen}|{n+y for (x,y),a in zip(edges,cap) if a and x in seen}
  if new==seen:break
  seen=new
 if len(seen)<n+m:return 0
 count=0
 for mask in range(1,(1<<(n+m))-1):
  if any((mask>>(n+y)&1) and not(mask>>x&1) for x,y in edges):continue
  k=sum(a for (x,y),a in zip(edges,cap) if mask>>x&1 and not(mask>>(n+y)&1))
  v=sum(deg[x] for x in range(n) if mask>>x&1)-sum(deg[n+y] for y in range(m) if mask>>(n+y)&1)
  assert v==k and k>0 and k%g==0
  count+=1
 return count
r=random.Random(445);checks=cases=0
for _ in range(1000):
 n=r.randrange(2,5);m=r.randrange(2,5)
 E=[(i,j) for i,j in product(range(n),range(m)) if r.randrange(5)!=0]
 a=[r.randrange(1,6)*r.choice([2,2,2]) for e in E]
 c=audit(E,a,n,m)
 if c:cases+=1;checks+=c
E=[(0,0),(0,1),(1,1),(1,2),(2,2)]
assert audit(E,[2]*5,3,3)>0
assert all((x,y) not in [(0,1)] for x,y in [(0,0),(1,1),(2,2)])
print(cases,'connected capacity profiles;',checks,'actual dicuts checked')
