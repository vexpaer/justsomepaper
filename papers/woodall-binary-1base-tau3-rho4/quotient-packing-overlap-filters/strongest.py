from strong import candidates,weakcomp,lower
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import perf_counter
pairs=list(combinations(range(4),2))
# only seven? all subsets 31
@lru_cache(None)
def feasible(n2,c2,n3,c3,n4,c4):
 for a in weakcomp(n3,4):
  if n4==0 and min(a)==0:continue
  for c in weakcomp(c3,4):
   if any(y>x for x,y in zip(a,c)):continue
   if tuple(zip(a,c))!=tuple(sorted(zip(a,c))):continue
   aa=a+(n4,);cc=c+(c4,)
   masks=[mask for mask in range(1,32) if sum(aa[i] for i in range(5) if mask>>i&1)>0]
   # unique nonempty vertex subgroups (avoid masks of empty classes)
   masks=list(dict.fromkeys(sum(1<<i for i in range(5) if (mask>>i&1) and aa[i]>0) for mask in masks))
   limits=[5*sum(aa[i] for i in range(5) if mask>>i&1) for mask in masks]
   opts=[]
   for i,j in pairs:
    members=[i,j,4]
    A=sum(aa[i] for i in members);CW=sum(cc[i] for i in members)
    row=[]
    for e in range(max(0,3-A),n2+1):
     for c2ij in range(min(c2,e)+1):
      if 1+e+A<4*(c2ij+CW):continue
      T=e+A+c2ij+CW
      costs=[]
      for mask in masks:
       b=sum(aa[i] for i in members if mask>>i&1)
       cb=sum(cc[i] for i in members if mask>>i&1)
       if b==0: costs.append(0);continue
       rem=1+e+A-b
       cost=max(T*(4-rem) if rem<4 else b+cb,4*T-5*rem)
       costs.append(cost)
      if all(x<=y for x,y in zip(costs,limits)):row.append((e,c2ij,costs))
    if not row:break
    opts.append(row)
   if len(opts)!=6:continue
   # sort pairs by fewest options
   opts.sort(key=len)
   def go(k,e,c,L):
    if k==6:return e==n2 and c==c2
    for u,v,W in opts[k]:
     if e+u>n2 or c+v>c2:continue
     M=[l-w for l,w in zip(L,W)]
     if min(M)<0:continue
     if go(k+1,e+u,c+v,M):return True
    return False
   if go(0,0,0,limits):return True
 return False
if __name__=='__main__':
 for m in range(5,9):
  t=perf_counter();ct=Counter();surv=[]
  for n1,n2,n3,n4,c1,c2,c3,c4 in candidates(m):
   if not lower(n2,c2,n3,c3,n4,c4):continue
   key=0 if n4==0 and c3==0 else 1 if n4==0 else 2
   ct[key,'before']+=1
   if feasible(n2,c2,n3,c3,n4,c4):
    ct[key,'after']+=1;surv.append((n1,n2,n3,n4,c1,c2,c3,c4))
  print(m,ct,len(surv),round(perf_counter()-t,3),flush=True)
  open(f'strongersurvivors{m}.txt','w').write('\n'.join(map(str,surv)))
