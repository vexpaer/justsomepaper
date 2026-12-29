"""Independent exact tests of the corrected Woodall statements; uses reviewed Gemini verifier only to generate candidate macros."""
from itertools import combinations,product
from collections import Counter,deque
import g2_2 as m
checks=0
# K4ext strict ceiling and H14 exact triple overlaps.
S0=set(range(7))
non=[{0,1,4,5},{0,2,4,6},{0,1,2,3},{0,3,5,6}]
Ts=[S0-x for x in non]
bs=[set(x) for x in combinations(S0,4) if set(x) not in non]
for mask in range(128):
 A={i for i in S0 if mask>>i&1};r=len(A)
 phi=min(len(b&A) for b in bs)-1
 assert phi==(-1 if r<=2 or r==3 and A not in Ts else 0 if r==3 else r-4);checks+=1
import g2_0 as g
Us=list(map(set,g.H14_U));C=set(g.H14_C)
def f(A): return sum(u in A and v in A for u,v in g.H14_EDGES)-len(A)-len(A&C)
for i,j in combinations(range(4),2):
 X=Us[i]&Us[j];assert f(X)==-1 and any(u in X and v in X for u,v in g.H14_EDGES);checks+=2
for I in combinations(range(4),3):
 W=set.intersection(*(Us[i] for i in I));assert W and not W&S0 and f(W)<=-1;checks+=3
# Exact independent directed-cut check.
arcs=[(0,1),(0,2),(0,3),(0,4),(0,4),(1,2),(1,3),(1,5),(2,5),(3,4),(3,5),(4,5),(4,5)]
bad=[0,1,2,3,4,-1,-1,0,3,-1,4,1,2];good=[0,1,2,3,4,0,0,0,1,0,2,3,4]
free=[5,6,9]
def cuts(n,arcs):
 out=[]
 for mask in range(1,(1<<n)-1):
  if any(not(mask>>u&1) and mask>>v&1 for u,v in arcs):continue
  out.append((mask,tuple(i for i,(u,v) in enumerate(arcs) if mask>>u&1 and not(mask>>v&1))))
 return out
cs=cuts(6,arcs);k=min(len(c) for _,c in cs);mins=[c for _,c in cs if len(c)==k];other=[c for _,c in cs if len(c)>k]
assert k==5 and set(range(len(arcs)))-set().union(*map(set,mins))==set(free);checks+=2
assert all(set(bad[i] for i in c)==set(range(k)) for c in mins);checks+=1
assert all(set(c)&set(free) for c in other);checks+=len(other)
hist=Counter()
for fs in product(range(k),repeat=len(free)):
 col=bad[:]
 for i,j in zip(free,fs):col[i]=j
 assert all(set(col[i] for i in c)==set(range(k)) for c in mins);checks+=len(mins)
 deficit=sum(k-len(set(col[i] for i in c)) for c in other)
 hist[deficit]+=1;checks+=len(other)
assert hist=={1:1,2:10,3:33,4:45,5:36};checks+=1
assert all(set(good[i] for i in c)==set(range(k)) for _,c in cs);checks+=len(cs)
sa=[];sc=[];seen=set();n=6
for e,col in zip(arcs,good):
 if e not in seen:sa.append(e);sc.append(col);seen.add(e)
 else:
  sa.extend([(e[0],n),(n,e[1])]);sc.extend([col,col]);n+=1
scuts=cuts(n,sa); assert min(len(c) for _,c in scuts)==5
for _,c in scuts:assert set(sc[i] for i in c)==set(range(k));checks+=1
# Check every cut of each macro and connectivity of actual perfect-matching lifts with each color reversed/added.
def strong(n,edges,J):
 out=[[] for _ in range(n)];rev=[[] for _ in range(n)]
 for i,(u,v) in enumerate(edges):
  out[u].append(v);rev[v].append(u)
  if i in J:out[v].append(u);rev[u].append(v)
 def reach(adj):
  q=[0];seen={0}
  for u in q:
   for v in adj[u]:
    if v not in seen:seen.add(v);q.append(v)
  return len(seen)==n
 return reach(out) and reach(rev)
for name,a,b,missing in [('H3',5,5,m.F_H3),('H4',6,6,m.F_H4),('H4sym',6,6,m.F_H4_SYM),('empty',5,5,m.F_EMPTY_CORE)]:
 edges,eidx,bics,ui,vi,core,min_dc,ns,caps,dl,dr,d=m.build_ceiling_fail_no_core(a,b,missing,rng=None)
 s1,s2=m.minimal_noncore_transversals(edges,core,ns)
 templ=sorted(s1+s2,key=lambda t:(len(t),-min(caps[i] for i in t)))
 sched=m.find_consistent_template_schedule(a,b,edges,caps,dl,dr,d,templ)
 if sched is None and not ui and not vi:sched=m._f_empty_core_schedule(eidx,d)
 ok,cnt,_=m.pack_via_template_schedule(a,b,edges,caps,sched,d,min_dc);assert ok;checks+=1
 # True residual degree protection (not incidence-only).
 for side,N in [(0,a),(1,b)]:
  for w in range(N):
   removed=sum(sum(edges[i][side]==w for i in t) for t in sched)
   residual=(dl if side==0 else dr)[w]-removed
   assert residual>=d or all(any(edges[i][side]==w for i in t) for t in sched);checks+=1
 # macro cuts exactly, not just minimal ones
 ea=[(u,a+v)for u,v in edges]
 allc=cuts(a+b,ea)
 assert min(sum(caps[i] for i in cut)for _,cut in allc)==d;checks+=1
 for _,cut in allc:
  for c in range(d): assert sum(cnt[c][i] for i in cut)>0;checks+=1
 s=max(caps);micro=[];color=[]
 for i,((u,v),cap) in enumerate(zip(edges,caps)):
  shift=0
  for c in range(d):
   for _ in range(cnt[c][i]):
    for x in range(s):micro.append((u*s+x,(a+v)*s+(x+shift)%s));color.append(c)
    shift+=1
  assert shift==cap;checks+=1
 assert len(set(micro))==len(micro);checks+=1
 for c in range(d):
  assert any(cap>=2 and cnt[c][i]>0 for i,cap in enumerate(caps));checks+=1
  J={i for i,x in enumerate(color) if x==c}
  assert strong((a+b)*s,micro,J);checks+=1
 print(name,'d',d,'macro cut count',len(allc),'s',s,'micro arcs',len(micro),'all colors global dijoins')
 # expose exact macro packing for reproduction, no search.
 if name in ('H3','empty'):
  import json
  json.dump({'name':name,'a':a,'b':b,'edges':edges,'caps':caps,'schedule':sched,'counts':cnt,'d':d},open(name+'.json','w'),indent=2)
print('U2 histogram',dict(sorted(hist.items())),'simple cuts',len(scuts))
print('Independent exact checks:',checks)
