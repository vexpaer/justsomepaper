"""Exact independent finite-group quotient packing and template census."""
from itertools import product,permutations
from math import gcd
from collections import defaultdict,deque
from functools import lru_cache
from strong import candidates,lower
from strongest import feasible
checks=0
def check(x):
 global checks
 assert x
 checks+=1

def reach(n,arcs):
 ad=[[] for _ in range(n)]
 for a,b in arcs:ad[a].append(b)
 todo=[0];seen={0}
 for u in todo:
  for v in ad[u]:
   if v not in seen:seen.add(v);todo.append(v)
 return len(seen)==n

def dijoin(n,arcs,J):
 aug=arcs+[(arcs[i][1],arcs[i][0]) for i in J]
 return reach(n,aug) and reach(n,[(v,u) for u,v in aug])

def subgroup(G,mul,one,gens):
 S={one};todo=[one]
 for x in todo:
  for g in gens:
   y=mul(x,g)
   if y not in S:S.add(y);todo.append(y)
 return S

def cosets(G,mul,H):
 out=[];which={}
 for x in G:
  if x in which:continue
  C={mul(x,h) for h in H}
  check(not(C & which.keys()))
  for y in C:which[y]=len(out)
  out.append(C)
 return out,which

def regcolor(edges,d):
 # Split quotient vertices of degree divisible by d.
 inc=[defaultdict(list),defaultdict(list)]
 for j,(a,b) in enumerate(edges):inc[0][a].append(j);inc[1][b].append(j)
 ends=[{},{}];n=[0,0]
 for side in range(2):
  for v,L in sorted(inc[side].items()):
   check(len(L)%d==0)
   for i,x in enumerate(L):
    ends[side][x]=n[side]+i//d
   n[side]+=len(L)//d
 check(n[0]==n[1])
 E=[(ends[0][i],ends[1][i]) for i in range(len(edges))]
 rem=set(range(len(E)));cls=[]
 for _ in range(d):
  adj=[[] for _ in range(n[0])]
  for j in sorted(rem):adj[E[j][0]].append(j)
  mate=[None]*n[1]
  def dfs(u,seen):
   for j in adj[u]:
    v=E[j][1]
    if v in seen:continue
    seen.add(v)
    if mate[v] is None or dfs(E[mate[v]][0],seen):
     mate[v]=j;return True
   return False
  for u in range(n[0]):check(dfs(u,set()))
  seq=set(mate);check(len(seq)==n[0]);cls.append(seq);rem-=seq
 check(not rem)
 return cls

def test(G,mul,one,g1,g2,bridges,mode):
 k=len(bridges);K=k+1;s=len(G);idx={x:i for i,x in enumerate(G)}
 H1=subgroup(G,mul,one,g1);H2=subgroup(G,mul,one,g2)
 C1,c1=cosets(G,mul,H1);C2,c2=cosets(G,mul,H2)
 # actual lift: row 0 and col 0 remain identity, selected chord voltages generate H_i.
 arcs=[];internal=[set() for _ in range(K)];B=[]
 for block,gens in enumerate([g1,g2]):
  pos=[(i,j) for i in range(1,K) for j in range(1,K)]
  check(len(gens)<=len(pos));vol=dict(zip(pos,gens))
  for i,j in product(range(K),repeat=2):
   c=(j-i)%K
   for g in G:
    a=(block*2*K+i)*s+idx[g]
    b=(block*2*K+K+j)*s+idx[mul(g,vol.get((i,j),one))]
    internal[c].add(len(arcs));arcs.append((a,b))
 qe=[]
 for j,h in enumerate(bridges):
  for g in G:
   y=mul(g,h)
   B.append(len(arcs));arcs.append((K*s+idx[g],2*K*s+idx[y]))
   qe.append((c1[g],c2[y]))
 n=4*K*s
 check(reach(n,arcs+[(b,a) for a,b in arcs]))
 d=min(K,k*gcd(len(H1),len(H2)))
 if mode=='gcd':
  cls=regcolor(qe,k*gcd(len(H1),len(H2)))[:d]
 else:
  P=subgroup(G,mul,one,list(H1)+list(H2))
  _,cg=cosets(G,mul,P)
  check(all(mul(mul(x,h),next(y for y in G if mul(x,y)==one)) in H for x in G for H in (H1,H2) for h in H))
  cls=[set() for _ in range(K)];d=K
  chunks=defaultdict(list)
  for j,h in enumerate(bridges):
   for g in G:chunks[j,cg[g],cg[mul(g,h)]].append(j*s+idx[g])
  for (j,u,v),L in chunks.items():
   ls=sorted({qe[x][0] for x in L});rs=sorted({qe[x][1] for x in L})
   mult=defaultdict(list)
   for x in L:mult[qe[x]].append(x)
   gg=len(next(iter(mult.values())))
   check(len(mult)==len(ls)*len(rs) and all(len(a)==gg for a in mult.values()))
   # color by sum mod smaller dimension and parallel copy.
   q=min(len(ls),len(rs));check(q*gg>=2)
   for c in (0,1):
    choice=set()
    for x,a in enumerate(ls):
     for y,b in enumerate(rs):
      if (x+y)%q==c%q:choice.add(mult[a,b][c//q])
    check({qe[z][0] for z in choice}==set(ls));check({qe[z][1] for z in choice}==set(rs))
    cls[j if c==0 else k]|=choice
 pack=[internal[i]|{B[j] for j in cls[i]} for i in range(d)]
 for i in range(d):
  check(dijoin(n,arcs,pack[i]))
  for j in range(i):check(not(pack[i]&pack[j]))
 print('group',s,'subgroups',len(H1),len(H2),'bridge quotient',len(C1),len(C2),'colors',d,'mode',mode)
 return d

def cyclic(n,a,b,bs,mode):return test(list(range(n)),lambda x,y:(x+y)%n,0,[n//a] if a>1 else [],[n//b] if b>1 else [],bs,mode)
for k in range(3,7):
 for a,b,n in [(2,3,6),(2,3,12),(3,4,12),(2,4,8),(3,3,9),(1,3,6)]:
  bs=[i%n for i in range(k)]
  if gcd(a,b)>1 or min(a,b)==1:cyclic(n,a,b,bs,'gcd')
  if min(a,b)>1:cyclic(n,a,b,bs,'normal')
S=list(permutations(range(3)));I=tuple(range(3))
def sm(a,b):return tuple(a[b[i]] for i in range(3))
test(S,sm,I,[(1,0,2)],[(0,2,1)],[I,(1,0,2),(0,2,1)],'gcd')
G=list(product(S,range(5)))
def mul(a,b):return(sm(a[0],b[0]),(a[1]+b[1])%5)
test(G,mul,(I,0),[((1,0,2),0),((0,2,1),0)],[(I,1)],[(I,0),(I,1),(I,2)],'normal')
for m,expect in [(5,0),(6,0),(7,19),(8,266)]:
 C=0
 for n1,n2,n3,n4,c1,c2,c3,c4 in candidates(m):
  if lower(n2,c2,n3,c3,n4,c4) and feasible(n2,c2,n3,c3,n4,c4):C+=1
 check(C==expect)
 print('strengthened necessary-template survivors',m,C)
print('EXACT ASSERTIONS',checks)
