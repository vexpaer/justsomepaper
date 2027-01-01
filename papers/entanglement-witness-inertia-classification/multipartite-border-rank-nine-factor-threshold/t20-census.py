from collections import defaultdict
from itertools import product
from functools import lru_cache
def ideals(domain):
    order=sorted([f for f in range(1,32) if domain>>f&1],key=lambda f:(f.bit_count(),f))
    req={f:sum(1<<(f^(1<<i)) for i in range(5) if (f>>i)&1) for f in order}
    ups={f:sum(1<<g for g in order if f&g==f) for f in order}
    result=[]
    def rec(pos,mask,blocked):
        if pos==len(order):
            result.append(mask);return
        f=order[pos]
        if blocked>>f&1:
            rec(pos+1,mask,blocked);return
        assert mask&req[f]==req[f]
        rec(pos+1,mask|(1<<f),blocked)
        rec(pos+1,mask,blocked|ups[f])
    rec(0,1,0)
    return result
D=sum(1<<f for f in range(32) if f&3!=3)
E=sum(1<<f for f in range(32) if f&3!=3 and not f&4)
allD=ideals(D);allE=ideals(E)
groupD=defaultdict(list);groupE=defaultdict(list)
for a in allD:groupD[a.bit_count()].append(a)
for a in allE:groupE[a.bit_count()].append(a)
print("domains",D.bit_count(),E.bit_count(),"ideals",len(allD),len(allE))
V=[sum(1<<f for f in range(32) if f>>i&1) for i in range(5)]
# 8 vertices: original B 0..4, x=5, y=6, z=7. Forbidden pairs 0,1; 2,6; 5,7.
for m in (71,72):
 out=set();raw=0
 for B in groupD[20]:
  for sizeA in range(20,25):
   for A0 in groupD[sizeA]:
    if A0&B!=B:continue
    for q in range(8,12):
     for Axy in groupE[q]:
      if Axy&A0!=Axy:continue
      for sy in range(max(q,20-q),13):
       sx=m-20-sizeA-q-sy
       if sx<max(q,20-q) or sx>sizeA:continue
       for Ay in groupE[sy]:
        if Ay&A0!=Ay or Ay&Axy!=Axy:continue
        for Ax in groupD[sx]:
         if Ax&A0!=Ax or Ax&Axy!=Axy:continue
         if any(sum((C&v).bit_count() for C in (B,A0,Ax,Ay,Axy))<20 for v in V):continue
         raw+=1
         mask=A0 | (Ax<<32) | (Ay<<64) | (Axy<<96) | (B<<128)
         # Swap double categories 0/1, unaffected singletons 3/4; preserve 2.
         out.add(mask)
 with open('t20-'+str(m)+'.txt','w') as f:
  for mask in sorted(out):
   f.write(' '.join(str((mask>>i)&0xffffffff) for i in (0,32,64,96,128))+'\n')
 print(m,raw,len(out))
