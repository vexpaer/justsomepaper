"""Independent regularized H14 construction and exact connectivity checks."""
from collections import Counter,deque
from itertools import combinations,product
from pathlib import Path
import json
SINKS=[(3,9,10),(3,9,10),(6,8,10),(6,8,10),(2,8,9),(2,8,9),(5,7,10),(5,7,10),(1,7,9),(1,7,9),(4,7,8),(4,7,8),(0,11,12),(0,11,13),(0,12,13),(1,6,11),(1,6,11),(2,5,12),(2,5,12),(3,4,13),(3,4,13)]
COLS=[(1,2,0),(2,0,1),(1,0,2),(1,2,0),(2,0,1),(1,2,0),(0,1,2),(0,2,1),(0,1,2),(2,0,1),(0,2,1),(2,0,1),(2,0,1),(1,0,2),(0,2,1),(0,2,1),(1,0,2),(2,1,0),(0,2,1),(1,2,0),(0,1,2)]
groups={v:(v,) for v in range(14)}
for v in range(7,11):groups[v]=(v,14+2*(v-7),15+2*(v-7))
groups[0]=(0,22,23)
rows=[];colors=[]
for ns,cs in zip(SINKS,COLS):
 rows.append(tuple(groups[u][c] if len(groups[u])==3 else u for u,c in zip(ns,cs)));colors.append(cs)
for v in range(7,11):
 for shift in (1,2):rows.append(groups[v]);colors.append(tuple((c+shift)%3 for c in range(3)))
for shift in (0,1,2):rows.append(groups[0]);colors.append(tuple((c+shift)%3 for c in range(3)))
assert len(rows)==32 and all(len(set(n))==3 for n in rows)
assert Counter(u for n in rows for u in n)==Counter({u:4 for u in range(24)})
assert all(set(c)=={0,1,2} for c in colors)
arcs=[(u,24+j,c) for j,(ns,cs) in enumerate(zip(rows,colors)) for u,c in zip(ns,cs)]
def reach(n,a):
 adj=[[] for _ in range(n)]
 for u,v in a:adj[u].append(v)
 todo=[0];seen={0}
 for u in todo:
  for v in adj[u]:
   if v not in seen:seen.add(v);todo.append(v)
 return len(seen)==n
def strong(n,a):return reach(n,a) and reach(n,[(v,u) for u,v in a])
old_arcs=[(u,14+j,c) for j,(ns,cs) in enumerate(zip(SINKS,COLS)) for u,c in zip(ns,cs)]
old_counts={u:Counter(c for x,y,c in old_arcs if x==u) for u in range(14)}
assert all(old_counts[u]==Counter({0:2,1:2,2:2}) for u in range(7,11))
assert old_counts[0]==Counter({0:1,1:1,2:1})
for c in range(3):
 assert strong(35,[(u,v) for u,v,i in old_arcs]+[(v,u) for u,v,i in old_arcs if i==c])
for c in range(3):
 aug=[(u,v) for u,v,i in arcs]+[(v,u) for u,v,i in arcs if i==c]
 assert strong(56,aug)
print("regularized H24: 24 sources,32 sinks,96 arcs, all source degree4; exact three actual SCCs")
C=[11,12,13,22];R=[i for i in range(24) if i not in C and not 0<=i<=6]
assert len(R)==13
print("C",C,"R",R,"active 24")
# Write independently reproducible finite data.
data={"sinks":rows,"colors":colors,"contract":C,"delete":R,"ground":list(range(7))}
Path("regularized-h24.json").write_text(json.dumps(data,indent=2)+"\n")
# Exhaustive macro source-set test uses inequality before regularization, plus exact expansion identity.
CH=[frozenset((0,1,4,5)),frozenset((0,2,4,6)),frozenset((0,1,2,3)),frozenset((0,3,5,6))]
def mask(xs):return sum(1<<x for x in xs)
tm=[mask(s) for s in SINKS];tm1=[mask(s) for s in rows];c0=mask([11,12,13]);c1=mask(C)
def g(m,s,c):return sum(1 for n in s if m&n==n)-m.bit_count()-(m&c).bit_count()
mx=[-100]*128
for m in range(1,(1<<14)-1):
 sm=0
 for v in range(14):
  if m>>v&1:sm|=mask(groups[v])
 u=g(m,tm,c0);assert g(sm,tm1,c1)==u and (m&127)==(sm&127)
 mx[m&127]=max(mx[m&127],u)
Bs=[frozenset(B) for B in combinations(range(7),4) if all((mask(B)&i).bit_count()>=val+1 for i,val in enumerate(mx))]
assert len(Bs)==31 and set(CH)==set(map(frozenset,combinations(range(7),4)))-set(Bs)
print("16,382 macro expansion equalities;31 bases and exact four nonbases")

# Independent U2 two-color rescue: all true dicuts and all free assignments.
arcs2=[(0,1),(0,2),(0,3),(0,4),(0,4),(1,2),(1,3),(1,5),(2,5),(3,4),(3,5),(4,5),(4,5)]
cuts=[]
for m in range(1,63):
 if any(not m>>u&1 and m>>v&1 for u,v in arcs2):continue
 cuts.append([i for i,(u,v) in enumerate(arcs2) if m>>u&1 and not m>>v&1])
assert min(map(len,cuts))==5
locked=[0,1,2,3,4,-1,-1,0,3,-1,4,1,2];free=[5,6,9]
for sw,ok in [([],False),([(8,11)],True),([(10,12)],True),([(8,11),(10,12)],True)]:
 c=locked[:]
 for i,j in sw:c[i],c[j]=c[j],c[i]
 assert all({c[i] for i in cut}==set(range(5)) for cut in cuts if len(cut)==5)
 count=0
 for z in product(range(5),repeat=3):
  for i,t in zip(free,z):c[i]=t
  count+=all({c[i] for i in cut}==set(range(5)) for cut in cuts)
 assert bool(count)==ok
 print("U2 swaps",sw,"successful completions",count)
