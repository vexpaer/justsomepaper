from itertools import permutations,combinations
from functools import lru_cache
from collections import Counter
from math import factorial
def parts(n):
 def rec(a):
  if len(a)==n:yield a;return
  for j in range(max(a)+2):yield from rec(a+(j,))
 yield from rec((0,))
def key(n,edges):
 M=[[0]*n for _ in range(n)]
 for a,b in edges:
  if a==b:return None
  M[a][b]+=1;M[b][a]+=1
 if n<=4:
  return (n,min(tuple(M[i][j] for k,i in enumerate(p)for j in p[k+1:]) for p in permutations(range(n))))
 return (n,tuple(M[i][j] for i in range(n)for j in range(i+1,n)))
def edge_list(k):
 n,m=k;return [(i,j) for (i,j),v in zip(combinations(range(n),2),m)for _ in range(v)]
def rem(n,edges,v,merge=None):
 if merge:
  a,b=merge;edges=[(a if i==b else i,a if j==b else j)for i,j in edges];deleted={v,b}
 else:deleted={v}
 d={i:k for k,i in enumerate(i for i in range(n)if i not in deleted)}
 return key(n-len(deleted),[(d[i],d[j])for i,j in edges])
@lru_cache(None)
def reduce(k):
 if k is None:return Counter()
 n,_=k
 if n==0:return Counter({k:1})
 E=edge_list(k);deg=Counter(i for e in E for i in e)
 v=min(range(n),key=lambda i:deg[i])
 if deg[v]>2:return Counter({k:1})
 nei=[b if a==v else a for a,b in E if v in (a,b)];rest=[e for e in E if v not in e]
 if len(nei)<2 or nei[0]==nei[1]:
  c=[12,5,3][len(nei)];return Counter({i:c*w for i,w in reduce(rem(n,rest,v)).items()})
 ans=Counter({i:2*w for i,w in reduce(rem(n,rest,v)).items()})
 ans.update(reduce(rem(n,rest,v,tuple(nei))))
 return ans
def calc(full=True):
 ans=Counter();ps=0
 # full distinct Mobius coefficient product (-1)^(s-1)(s-1)!
 for p in parts(8):
  if any(a==b for a,b in zip(p,p[1:])):continue
  fact=1
  for cnt in Counter(p).values():fact*=(-1)**(cnt-1)*factorial(cnt-1)
  k=key(max(p)+1,list(zip(p,p[1:])));ps+=1
  for i,w in reduce(k).items():ans[i]+=fact*w
 return ans,ps
if __name__=='__main__':
 ans,n=calc()
 print(n,len(ans))
 for k,w in sorted(ans.items()):
  if w:print(k,w,edge_list(k))

