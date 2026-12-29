"""Exact actual lifted graph tests of zero-slack finite-group theorem."""
from itertools import product,permutations
from collections import deque
import random
checks=0
def ck(b):
 global checks
 assert b
 checks+=1
def strong(n,arcs):
 for rev in (False,True):
  adj=[[] for _ in range(n)]
  for u,v in arcs:adj[v if rev else u].append(u if rev else v)
  seen={0};q=[0]
  for u in q:
   for v in adj[u]:
    if v not in seen:seen.add(v);q.append(v)
  if len(seen)!=n:return False
 return True
def cyclic(s):return [[(i+j)%s for j in range(s)]for i in range(s)]
def groupsym(n):
 E=list(permutations(range(n)));I={v:i for i,v in enumerate(E)}
 return [[I[tuple(a[b[j]] for j in range(n))]for b in E]for a in E]
def lift(mul,sets,extra,shuffle=True):
 s=len(mul);A=[];cols=[[],[],[]]
 for i,j in product(range(3),repeat=2):
  if (i,j)==(0,0):vs=list(sets)
  else:vs=[0]
  if shuffle:rng.shuffle(vs)
  for k,t in enumerate(vs):
   for g in range(s):
    arc=(i*s+g,(3+j)*s+mul[t][g]);A.append(arc)
    if k==0:cols[(j-i)%3].append(arc)
 # all extra copies retained uncolored
 ck(len(A)==len(set(A)))
 return A,cols
rng=random.Random(556)
for mul in [cyclic(2),cyclic(3),cyclic(4),cyclic(6),groupsym(3),groupsym(4)]:
 s=len(mul)
 for trial in range(30):
  A,cols=lift(mul,list(range(s)),s)
  for col in cols:ck(strong(6*s,A+[(v,u) for u,v in col]))
  for c in (1,2):
   ck(all(not (u//s==0 and v//s==3) for u,v in cols[c]))
# slack counterexample: only voltages in proper subgroup C4 {0,2}
A,cols=lift(cyclic(4),[0,2],2,False)
for col in cols:ck(not strong(24,A+[(v,u) for u,v in col]))
print('PASS',checks,'zero-slack group-lift and slack obstruction assertions')
