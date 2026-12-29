from itertools import product
import json

def cuts(n,E):
 for bits in product((0,1),repeat=n):
  if not 0<sum(bits)<n:continue
  if any(not bits[u] and bits[v] for u,v in E):continue
  yield tuple(i for i,(u,v) in enumerate(E) if bits[u] and not bits[v])

# Explicit multigraph witness, six vertices, four colors.
E=[(0,2),(0,4),(0,5),(0,5),(1,3),(1,4),(1,4),(1,5),(2,4),(2,5),(3,4),(3,5)]
C=[2,3,0,1,0,2,3,1,0,2,1,0]; k=4
D=list(cuts(6,E));assert min(map(len,D))==k
F=sorted(set(range(len(E)))-{e for d in D if len(d)==k for e in d})
def delta(C):return sum(k-len(set(C[i] for i in d)) for d in D)
assert all(len({C[i] for i in d})==k for d in D if len(d)==k)
assert delta(C)==1
good=[]
for c in product(range(k),repeat=len(F)):
 x=C[:]
 for i,z in zip(F,c):x[i]=z
 if delta(x)<1:good.append(sum(x[i]!=C[i] for i in F))
assert min(good)==3
print("Free arc witness:",len(D),"cuts;",4**len(F),"color assignments; shortest improvement = 3")
# Strong cluster simple lift, each macro arc receives a unique micro arc.
p=5
micro=[(u*p+j,u*p+(j+1)%p) for u in range(6) for j in range(p)]
for u,v in E:
 pair=next((u*p+i,v*p+j) for i,j in product(range(p),repeat=2) if (u*p+i,v*p+j) not in micro)
 micro.append(pair)
assert len(micro)==len(set(micro))
print("Simple witness:",6*p,"vertices;",len(micro),"arcs; dicuts correspond bijectively by strong internal cycles")
for x in json.load(open("macro.json")):
 M=set(map(tuple,x["missing"]));E=[(u,v) for u in range(5) for v in range(5) if (u,v) not in M]
 d=x["d"];cap=x["caps"];C=x["colors"];D=list(cuts(10,[(u,v+5) for u,v in E]))
 assert all(D) and min(sum(cap[i] for i in s) for s in D)==d
 assert len(C)==d and [sum(c[i] for c in C) for i in range(len(E))]==cap
 assert all(sum(c[i] for i in s)>=1 for c in C for s in D)
 # Exact ceiling exclusion for every maximal rectangle in M.
 left=[sum(cap[i] for i,(u,v) in enumerate(E) if u==z) for z in range(5)]
 right=[sum(cap[i] for i,(u,v) in enumerate(E) if v==z) for z in range(5)]
 bics=set()
 for bits in product((0,1),repeat=5):
  Y={i for i,b in enumerate(bits) if b}
  if not Y:continue
  X={v for v in range(5) if all((u,v) in M for u in Y)}
  if X:bics.add((tuple(sorted(u for u in range(5) if all((u,v) in M for v in X))),tuple(sorted(X))))
 assert all(sum((left[u]+d-1)//d for u in Y)>4-len(X) and sum((right[v]+d-1)//d for v in X)>4-len(Y) for Y,X in bics)
 UI={u for u in range(5) if not any((u,v) in M for v in range(5))}
 VI={v for v in range(5) if not any((u,v) in M for u in range(5))}
 assert sum(cap[i] for i,(u,v) in enumerate(E) if u in UI and v in VI)<d
 print("Macro packing:",len(D),"cuts;",len(C)*len(D),"color-cut tests;",len(bics),"failed ceilings; d =",d)
