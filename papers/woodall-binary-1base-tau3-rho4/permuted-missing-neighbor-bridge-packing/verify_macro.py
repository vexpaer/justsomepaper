from random import Random
from collections import deque
R=Random(1505);N=0
def ck(x):
 global N
 assert x;N+=1
def latin(k):
 if k%2:return [[(2*t-c)%k for c in range(k)] for t in range(k)]
 n=k-1
 H=[[(2*t-c)%n for c in range(n)]+[(t-1)%n] for t in range(n)]
 for t in range(n):H[t][(t+1)%n]=n
 H.append([(c-2)%n for c in range(n)]+[n]);return H
def strong(n,E):
 for rev in (False,True):
  adj=[[] for _ in range(n)]
  for u,v in E:
   if rev:u,v=v,u
   adj[u].append(v)
  seen={0};q=[0]
  for u in q:
   for v in adj[u]:
    if v not in seen:seen.add(v);q.append(v)
  if len(seen)<n:return False
 return True
def build(k,b,edges,ints):
 n=b*k;incoming=[[] for _ in range(b)];outgoing=[[] for _ in range(b)];ns=[];fans=[[] for _ in range(k)]
 H=latin(k) if k>=3 else None
 if H:
  ck(all(set(row)==set(range(k)) for row in H));ck(all(set(col)==set(range(k)) for col in zip(*H)));ck(all(H[t][t]==t for t in range(k)))
 for i,(u,v,perm) in enumerate(edges):
  incoming[v].append(perm);outgoing[u].append(i)
  for t in range(k):
   ns.append([u*k+t]+[v*k+x for x in range(k) if x!=perm[t]])
   if H:
    for c in range(k):fans[c].append(u*k+t if c==t else v*k+perm[H[t][c]])
 for v,l in enumerate(ints):
  for j in range(l):
   ns.append(list(range(v*k,(v+1)*k)))
   if H:
    for c in range(k):
     x=incoming[v][0][c] if incoming[v] and j==0 else (c+j+int(not incoming[v]))%k
     fans[c].append(v*k+x)
 if k==2:
  # Every sink is an undirected edge. Robbins DFS orientation by edge id.
  adj=[[] for _ in range(n)]
  for e,(u,v) in enumerate(ns):adj[u].append((v,e));adj[v].append((u,e))
  tin=[-1]*n;used=set();orient=[None]*len(ns);timer=0
  def dfs(u):
   nonlocal timer
   tin[u]=timer;timer+=1
   for v,e in adj[u]:
    if e in used:continue
    used.add(e)
    if tin[v]<0:orient[e]=(u,v);dfs(v)
    else:
     ck(tin[v]<tin[u]);orient[e]=(u,v)
  dfs(0);ck(len(used)==len(ns));fans=[list(x) for x in zip(*orient)]
 ck(len(fans)==k and all(len(f)==len(ns) for f in fans))
 for j,row in enumerate(ns):
  ck(len(set(row))==k and set(row)=={f[j] for f in fans})
 for f in fans:
  ck(strong(n,[(f[j],u) for j,row in enumerate(ns) for u in row if u!=f[j]]))
 return ns,fans
for k in range(2,15):
 for b in range(2,10):
  for z in range(10):
   e=[]
   for v in range(1,b):
    u=R.randrange(v);u,vv=(u,v) if R.randrange(2) else (v,u);p=list(range(k));R.shuffle(p);e.append((u,vv,p))
   for j in range(R.randrange(2*b)):
    u,v=R.sample(range(b),2);p=list(range(k));R.shuffle(p);e.append((u,v,p))
   ints=[R.randrange(1,5) if any(v==i for u,v,p in e) else k-1+R.randrange(4) for i in range(b)]
   build(k,b,e,ints)
print('macro exact assertions',N)
