from itertools import permutations,combinations
from functools import lru_cache
from collections import Counter
from math import factorial
def parts(n):
 def rec(a):
  if len(a)==n:yield a;return
  for j in range(max(a)+2):yield from rec(a+(j,))
 yield from rec((0,))

from itertools import permutations
from functools import lru_cache
from collections import Counter
from math import factorial
from fractions import Fraction as F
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

from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from math import factorial,prod
def calc(N,m):
 d=F(N,3)-1;q=F(N,9)-m/3;beta=m-1;alpha=m-2
 @lru_cache(None)
 def reduce(k):
  if k is None:return {}
  n,E=k
  if n==0:return {k:F(1)}
  deg=Counter(i for a,b,t in E for i in (a,b));v=min(range(n),key=lambda i:deg[i])
  if deg[v]==0:return {i:N*w for i,w in reduce(rem(n,E,v)).items()}
  if deg[v]==1:
   e=next(e for e in E if v in e[:2])
   if e[2]>0:return {}
   return {i:d*w for i,w in reduce(rem(n,[x for x in E if v not in x[:2]],v)).items()}
  v=next((i for i in range(n)if deg[i]==2 and all(a!=b for a,b,t in E if i in (a,b))),None)
  if v is None:return {k:F(1)}
  nei=[(b if a==v else a,t)for a,b,t in E if v in (a,b)];rest=[e for e in E if v not in e[:2]]
  (a,p),(b,t)=nei;ans=Counter()
  def add(c,k):
   for i,w in reduce(k).items():ans[i]+=c*w
  if p==t==0:
   if a==b:add(q+beta,rem(n,rest,v))
   else:
    add(q,rem(n,rest,v));add(beta,rem(n,rest,v,(a,b)));add(alpha,rem(n,rest+[(a,b,0)],v))
   add(1,rem(n,rest+[(a,b,1)],v))
  elif p*t==0:
   p=max(p,t);add(beta,rem(n,rest+[(a,b,p)],v));add(F(1),rem(n,rest+[(a,b,p+1)],v))
  else:
   add(m,rem(n,rest+[(a,b,p+t)],v));add(F(1),rem(n,rest+[(a,b,p+t+1)],v))
  return dict(ans)
 ans=Counter()
 for p in parts(8):
  if any(a==b for a,b in zip(p,p[1:])):continue
  fact=1
  for cnt in Counter(p).values():fact*=(-1)**(cnt-1)*factorial(cnt-1)
  k=key(max(p)+1,[(a,b,0)for a,b in zip(p,p[1:])])
  for i,w in reduce(k).items():ans[i]+=fact*w
 return {k:w for k,w in ans.items() if w}
