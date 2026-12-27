from fractions import Fraction as F
from collections import Counter
from functools import lru_cache
from itertools import permutations,product
from math import comb,prod
def bern_bound(P,degs):
 vari=len(degs)
 ans=[]
 for K in product(*(range(d+1)for d in degs)):
  ans.append(sum(w*prod(F(comb(k,i),comb(d,i)) for k,i,d in zip(K,I,degs)) for I,w in P.items()if all(k>=i for k,i in zip(K,I))))
 return max(ans),min(ans)


def groups(A):
 out={}
 for (n,edges),w in A.items():
  ep=tuple((a,b,t)for a,b,t in edges if t)
  if not ep:continue
  c=Counter((a,b)for a,b,t in edges if t==0)
  # canonize colored+unweighted ordinary support, then average all automorphisms
  keys=[]
  for p in permutations(range(n)):
   pe=tuple(sorted((min(p[a],p[b]),max(p[a],p[b]),t)for a,b,t in ep))
   C={(min(p[a],p[b]),max(p[a],p[b])):h for (a,b),h in c.items()}
   key=(n,pe,tuple(sorted(C)))
   keys.append((key,tuple(C[i]for i in key[2])))
  k=min(key for key,_ in keys)
  I=[v for key,v in keys if key==k]
  P=out.setdefault(k,Counter())
  for v in I:P[v]+=w/len(I)
 return out
def graph_bound(N,k,r,d,T,T4,hi):
 n,E=k;C=Counter((a,b)for a,b,t in E if t==0);Z=Counter((a,b)for a,b,t in E if t>0)
 costs={}
 for (a,b)in set(C)|set(Z):
  m=C[a,b];z=Z[a,b]
  if a==b:continue
  costs[a,b]=min(d if m==1 else r if m>=2 else N,(N+hi)/2 if z==1 else hi if z>=2 else N)
 def forest(cycle=()):
  parent=list(range(n));ans=F(1)
  if cycle:
   for i in cycle:parent[i]=cycle[0]
   ans=T if len(cycle)==3 else T4
  def find(i):
   while parent[i]!=i:i=parent[i]
   return i
  for (a,b),v in sorted(costs.items(),key=lambda x:x[1]):
   i,j=find(a),find(b)
   if i!=j:parent[i]=j;ans*=v
  return ans*N**(len({find(i)for i in range(n)})-bool(cycle))
 best=forest()
 for sz in [3,4]:
  for cycle in permutations(range(n),sz):
   es=[tuple(sorted((cycle[j],cycle[(j+1)%sz])))for j in range(sz)]
   if all(e in C for e in es):best=min(best,forest(cycle))
 return best
