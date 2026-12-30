from itertools import combinations,product
from functools import lru_cache
from collections import Counter
from time import perf_counter
pairs=list(combinations(range(4),2))
def weakcomp(n,k):
 if k==1:yield (n,);return
 for i in range(n+1):
  for r in weakcomp(n-i,k-1):yield (i,)+r
@lru_cache(None)
def triples(n3,c3,n4,c4):
 # all unlabeled patterns under permutation of 4 indices
 out=[]
 for a in weakcomp(n3,4):
  if n4==0 and min(a)==0:continue
  for c in weakcomp(c3,4):
   if any(y>x for x,y in zip(a,c)):continue
   if tuple(zip(a,c))!=tuple(sorted(zip(a,c))):continue
   # W_l = a_l+Q, proper, T empty => g=-a-c, need nonempty
   out.append(tuple((a[l]+a[m]+n4,c[l]+c[m]+c4) for l,m in pairs))
 return tuple(out)
@lru_cache(None)
def lower(n2,c2,n3,c3,n4,c4):
 cap=5*(n3+n4)
 for pattern in triples(n3,c3,n4,c4):
  dp={(0,0):0}
  for A,CW in pattern:
   nd={}
   for e in range(max(0,3-A),n2+1):
    for c in range(min(e,c2)+1):
     if 1+e+A < 4*(c+CW):continue
     lb=A+CW if e>=3 else (e+A+c+CW)*(3-e)
     if lb>cap:continue
     for (es,cs),old in dp.items():
      if es+e>n2 or cs+c>c2 or old+lb>cap:continue
      key=(es+e,cs+c);nd[key]=min(nd.get(key,cap+1),old+lb)
   dp=nd
   if not dp:break
  if (n2,c2) in dp:return True
 return False

def candidates(m):
 R,C=3*(m-1),m-4
 bound=5*m+1
 for n4 in range(bound//9+1):
  for n3 in range(4 if n4==0 else 0,(bound-9*n4)//4+1):
   for n2 in range(R+C-n3-n4+1):
    for n1 in range(R+C-n2-n3-n4+1):
     if n2+3*n3+6*n4<18:continue
     ns=n1+n2+n3+n4
     for c4 in range(min(n4,C)+1):
      for c3 in range(min(n3,C-c4)+1):
       for c2 in range(min(n2,C-c4-c3)+1):
        for c1 in range(min(n1,C-c4-c3-c2)+1):
         cs=c1+c2+c3+c4
         if ns-cs>R:continue
         w1,w2,w3,w4=n1+c1,n2+c2,n3+c3,n4+c4
         if w3+3*w4<4 or 3*w3+8*w4>12+w1 or w2+3*w3+6*w4<18:continue
         if 12+n1+2*n2+3*n3+4*n4-4*(c1+2*c2+3*c3+4*c4)<16:continue
         if 6+n2+3*n3+6*n4<4*(c2+3*c3+6*c4):continue
         if 12+w1+w2-2*w4>5*m:continue
         if 4*(6-w3-3*w4+cs)>6+ns:continue
         yield(n1,n2,n3,n4,c1,c2,c3,c4)
if __name__=='__main__':
 for m in range(5,10):
  t=perf_counter();counts=Counter(); survivors=[]
  for n1,n2,n3,n4,c1,c2,c3,c4 in candidates(m):
   key=0 if n4==0 and c3==0 else 1 if n4==0 else 2
   counts[key,'before']+=1
   if lower(n2,c2,n3,c3,n4,c4):
    counts[key,'after']+=1;survivors.append((n1,n2,n3,n4,c1,c2,c3,c4))
  print(m,counts,len(survivors),round(perf_counter()-t,3),flush=True)
  open(f'survivors{m}.txt','w').write('\n'.join(map(str,survivors)))
