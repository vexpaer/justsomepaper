"""Check the forest/cut-matching recurrence against exhaustive exact polynomials."""
from collections import Counter
import networkx as nx
from math import comb
from functools import lru_cache

def pcalc(g):
 n=len(g); adj=tuple(tuple(g.neighbors(x)) for x in range(n))
 @lru_cache(None)
 def match(mask,cut):
  if not mask:return 0
  k=mask&-mask;v=k.bit_length()-1
  mr=mask^k
  return max([match(mr,cut)]+[1+match(mr^(1<<u),cut) for u in adj[v]
      if ((mr>>u)&1) and ((cut>>u)&1)!=((cut>>v)&1)])
 a=Counter()
 for cut in range(1<<(n-1)):a[match((1<<n)-1,cut)]+=2*(-1)**cut.bit_count()
 return {i:x for i,x in a.items() if x}

def parity_count(g):
 def walk(v,p):
  kids=[walk(u,v) for u in g[v] if u!=p]
  return 1+sum(a for a,_ in kids),sum(b+(a%2==0) for a,b in kids)
 return walk(0,-1)[1]
for n in (2,4,6,8,10,12):
 total=0
 for g in nx.nonisomorphic_trees(n):
  c=parity_count(g)
  expected=Counter()
  for i in range(c+1):
   val=2*comb(c,i)*(-2)**i
   expected[i]+=val;expected[i+1]-=val
  assert pcalc(g)=={i:x for i,x in expected.items() if x}
  total+=1
 print(n,total,'nonisomorphic trees verified',flush=True)
