from itertools import permutations
from functools import lru_cache
from collections import Counter
from math import factorial
from fractions import Fraction as F
from reduce import parts
# ordinary C edge color0, E_p color p>=1. Canonical unlabelled multigraph small (up to 4 vertices).
def key(n,E):
 if any(a==b and t==0 for a,b,t in E):return None
 def encode(p):
  q={a:i for i,a in enumerate(p)}
  return tuple(sorted((min(q[a],q[b]),max(q[a],q[b]),t)for a,b,t in E))
 return n,min(encode(p)for p in permutations(range(n))) if n<=4 else encode(range(n))
def rem(n,E,v,merge=None):
 if merge:
  a,b=merge;E=[(a if i==b else i,a if j==b else j,t)for i,j,t in E];deleted={v,b}
 else:deleted={v}
 d={i:k for k,i in enumerate(i for i in range(n)if i not in deleted)}
 return key(n-len(deleted),[(d[i],d[j],t)for i,j,t in E])
@lru_cache(None)
def reduce(k):
 if k is None:return {}
 n,E=k
 if n==0:return {k:F(1)}
 deg=Counter(i for a,b,t in E for i in (a,b))
 v=min(range(n),key=lambda i:deg[i])
 if deg[v]==0:return {i:12*w for i,w in reduce(rem(n,E,v)).items()}
 if deg[v]==1:
  e=next(e for e in E if v in e[:2])
  if e[2]>0:return {}
  return {i:5*w for i,w in reduce(rem(n,[x for x in E if v not in x[:2]],v)).items()}
 v=next((i for i in range(n)if deg[i]==2 and all(a!=b for a,b,t in E if i in (a,b))),None)
 if v is None:return {k:F(1)}
 nei=[(b if a==v else a,t)for a,b,t in E if v in (a,b)];rest=[e for e in E if v not in e[:2]]
 (a,p),(b,q)=nei; ans=Counter()
 def add(c,k):
  for j,w in reduce(k).items():ans[j]+=c*w
 if p==q==0:
  if a==b:add(3,rem(n,rest,v))
  else:
   add(2,rem(n,rest,v));add(1,rem(n,rest,v,(a,b)))
  add(1,rem(n,rest+[(a,b,1)],v))
 elif p*q==0:
  p=max(p,q);add(1,rem(n,rest+[(a,b,p)],v));add(F(1,2),rem(n,rest+[(a,b,p+1)],v))
 else:
  add(1,rem(n,rest+[(a,b,p+q)],v));add(F(1,4),rem(n,rest+[(a,b,p+q+1)],v))
 return dict(ans)
def calc():
 ans=Counter()
 for p in parts(8):
  if any(a==b for a,b in zip(p,p[1:])):continue
  fact=1
  for cnt in Counter(p).values():fact*=(-1)**(cnt-1)*factorial(cnt-1)
  k=key(max(p)+1,[(a,b,0)for a,b in zip(p,p[1:])])
  for i,w in reduce(k).items():ans[i]+=fact*w
 return {k:w for k,w in ans.items() if w}
def forest_bound(k,h):
 n,E=k;C=Counter((min(i,j),max(i,j))for i,j,t in E if t==0);r=list(range(n))
 def find(i):
  while r[i]!=i:i=r[i]
  return i
 b=1
 for (i,j),m in sorted(C.items(),key=lambda x:-x[1]):
  i0,j0=find(i),find(j)
  if i0!=j0:r[i0]=j0;b*=5 if m==1 else 3+h
 return b*12**len({find(i)for i in range(n)})
if __name__=='__main__':
 A=calc();c=Counter()
 for k,w in A.items():
  E=k[1];p=sum(t for _,_,t in E);m=sum(t>0 for _,_,t in E)
  if not p:continue
  c[p]+=abs(w)*forest_bound(k,F(0))/4**m
 print('terms',len(A),'degree bounds',c)
 for k,w in sorted(A.items(),key=lambda kv:-abs(kv[1])*forest_bound(kv[0],F(0)))[:45]:
  if any(t for _,_,t in k[1]):print(w,k,forest_bound(k,F(0)))

