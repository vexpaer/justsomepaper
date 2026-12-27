from functools import lru_cache
from itertools import combinations
def build(B):
 n=len(B); full=(1<<n)-1
 sums=[sum(B[i] for i in range(n) if mask>>i&1) for mask in range(full+1)]
 maxs=[max((B[i] for i in range(n) if mask>>i&1),default=0) for mask in range(full+1)]
 @lru_cache(None)
 def V(mask,d):
  if not mask:return -d
  if sums[mask]<=d:return sums[mask]-d
  best=-10**30
  t=mask
  while t:
   if ((d==0 and t&(t-1)==0) or (d>0 and sums[t]>=d and sums[t]-maxs[t]<d)):
    best=max(best,-V(mask^t,sums[t]-d))
   t=(t-1)&mask
  return best
 return V,full
c=0
for a in (1,2):
 for b in range(a+2,a+20):
  for c0 in (2*b+1,2*b+2,3*b,100*b+1):
   for d in (c0+2,c0+3,c0+10,2*c0+1,1000*c0+1):
    B=(a,a+1,b,b+1,c0,c0+1,d,d+1)
    v,f=build(B)
    assert v(f,0)==0,(B,v(f,0))
    assert -v(f^2,a+1)>=0,B
    c+=1
print(c,'small-start boards and fixed openings passed')
