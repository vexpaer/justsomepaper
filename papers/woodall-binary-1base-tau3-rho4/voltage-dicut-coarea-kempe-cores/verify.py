from itertools import product, permutations
from collections import deque
from random import Random
rng=Random(4381)
checks=0
def ck(b):
 global checks
 assert b
 checks+=1
def cyclic(s):return [[(x+y)%s for y in range(s)] for x in range(s)]
perms=list(permutations(range(3)))
def s3():
 return [[perms.index(tuple(a[b[i]] for i in range(3))) for b in perms] for a in perms]
def lift(n,E,mul):
 s=len(mul)
 return n*s,[(u*s+g,v*s+mul[g][z]) for u,v,z in E for g in range(s)]
def comps(n,E,U=None):
 U=set(range(n)) if U is None else set(U);A={u:[] for u in U}
 for u,v in E:
  if u in U and v in U:A[u].append(v);A[v].append(u)
 out=[]
 while U:
  q=[U.pop()];c=set(q)
  for u in q:
   for v in A[u]:
    if v in U:U.remove(v);q.append(v);c.add(v)
  out.append(c)
 return out
def cuts(n,E):
 for X in range(1,(1<<n)-1):
  if any((X>>v&1) and not(X>>u&1) for u,v in E):continue
  yield X,sum((X>>u&1) and not(X>>v&1) for u,v in E)
def source_cut(n,E,X):return not any(v in X and u not in X for u,v in E)
def min_dicut(n,E):
 # Fixed root suffices by orientation of any shore; infinite reverse capacity forbids entering arcs.
 def flow(s,t):
  g=[[] for _ in range(n)]
  def add(u,v,c):
   g[u].append([v,c,len(g[v])]);g[v].append([u,0,len(g[u])-1])
  for u,v in E:add(u,v,1);add(v,u,len(E)+1)
  f=0
  while True:
   ds=[-1]*n;ds[s]=0;q=deque([s])
   while q:
    u=q.popleft()
    for v,c,rev in g[u]:
     if c and ds[v]<0:ds[v]=ds[u]+1;q.append(v)
   if ds[t]<0:return f
   it=[0]*n
   def dfs(u,b):
    if u==t:return b
    while it[u]<len(g[u]):
     e=g[u][it[u]];v,c,rev=e
     if c and ds[v]==ds[u]+1:
      p=dfs(v,min(b,c))
      if p:e[1]-=p;g[v][rev][1]+=p;return p
     it[u]+=1
    return 0
   while p:=dfs(s,len(E)+1):f+=p
 return min(flow(0,t) for t in range(1,n)) if n<=1 else min(min(flow(0,t),flow(t,0)) for t in range(1,n))
# Exhaustive small micro cuts and independent fibre count decomposition.
samples=0;cuts_checked=0
for s in (2,3):
 M=cyclic(s);n=4
 for _ in range(230):
  E=[(u,v,rng.randrange(s)) for u in range(n) for v in range(u+1,n) if rng.randrange(3)]
  H=[(u,v) for u,v,z in E];N,D=lift(n,E,M)
  if len(comps(N,D))!=1:continue
  samples+=1
  macro=dict(cuts(n,H)); tau=min(macro.values())
  for bits,c in cuts(N,D):
   cuts_checked+=1;cnt=[sum(bits>>(u*s+i)&1 for i in range(s)) for u in range(n)]
   levels=[sum(1<<u for u in range(n) if cnt[u]>=j) for j in range(1,s+1)]
   ck(all(cnt[u]>=cnt[v] for u,v in H));ck(all(mask in macro or mask in (0,(1<<n)-1) for mask in levels));ck(c==sum(macro.get(mask,0) for mask in levels));ck(c>=tau*(max(cnt)-min(cnt)));ck(max(cnt)>min(cnt))
# Nonabelian edge-transitive coset graph: all coset unions; no boundary of one edge.
def subgroup(M,gens):
 K={0};todo=[0]
 for k in todo:
  for g in gens:
   x=M[k][g]
   if x not in K:K.add(x);todo.append(x)
 return K
def cosets(M,K):
 s=len(M);remain=set(range(s));out=[]
 while remain:
  x=min(remain);A={M[x][k] for k in K};out.append(A);remain-=A
 return out
coset_cases=0
for M in [cyclic(4),cyclic(6),cyclic(12),s3()]:
 s=len(M);Ks={frozenset(subgroup(M,g)) for r in (1,2) for g in product(range(s),repeat=r)}
 for K,T in product(Ks,repeat=2):
  if min(len(K),len(T))<2:continue
  ca,cb=cosets(M,K),cosets(M,T)
  def unions(c):return [set().union(*(c[i] for i in range(len(c)) if bits>>i&1)) for bits in range(1<<len(c))]
  for A,B in product(unions(ca),unions(cb)):
   coset_cases+=1
   if B<=A:ck(len(A-B)!=1)
# Exact mincuts for two regular blocks: generate internal subgroup by one chord; ensure full lift connected with bridges.
block_cases=0
for M,opts in [(cyclic(4),(0,2,1)),(cyclic(6),(0,2,3)),(s3(),(0,1,3))]:
 s=len(M);k=3;r=k+1;n=4*r
 for a,b in product(opts,repeat=2):
  E=[(i,r+j,a if i==j==0 else 0) for i in range(r) for j in range(r)]
  E += [(2*r+i,3*r+j,b if i==j==0 else 0) for i in range(r) for j in range(r)]
  # pick bridge labels among group generators, permit parallel arcs
  gens=[0]+list(range(1,min(s,k)))
  E += [(r,2*r,z) for z in gens]
  H=[(u,v) for u,v,z in E];N,D=lift(n,E,M)
  if len(comps(N,D))!=1:continue
  actual=min_dicut(N,D);ka=subgroup(M,[a]);kb=subgroup(M,[b])
  expected=k if min(len(ka),len(kb))==1 else k+1
  ck(actual==expected);ck(min_dicut(n,H)==k);block_cases+=1
# Explicit prime cyclic double Latin-factorization rigidity and mincut classification.
for k in [3,5,7,11,13,17]:
 U0=list(range(k));U1=list(range(k,2*k-1));W0=list(range(2*k-1,3*k-2));W1=list(range(3*k-2,4*k-2));N=4*k-2; E=[]
 for a in range(k):
  for b in range(1,k):E.append((U0[a],W0[b-1],(a+b)%k))
  E.append((U0[a],W1[a],a))
 for a in range(1,k):
  for b in range(k):E.append((U1[a-1],W1[b],(a+b)%k))
 ck(len(E)==k*(2*k-1))
 for c in range(k):
  es=[(u,v) for u,v,z in E if z==c]
  ck(len(es)==2*k-1);ck(len({v for e in es for v in e})==N)
 for a in range(k):
  for b in range(a):
   es=[(u,v) for u,v,z in E if z in (a,b)];ck(len(comps(N,es))==1);ck(len(es)==N)
 # For every size pair count possible mincuts via analytic defect.
 for a in range(k+1):
  for b in range(k):
   q=a+b-(k-1 if a==k else 0)-(a if b==k-1 else 0)
   if (a,b) not in [(0,0),(k,k-1)]:
    ck(q>=1);ck((q==1)==((a+b==1) or (a==k and b==0)))
print('small connected lifts',samples,'micro cuts',cuts_checked,'coset pairs',coset_cases,'two-block exact cases',block_cases,'assertions',checks)
# Exact profile converse: transport compatible root sets, then check cross arcs.
def reconstruct(n,E,M,profile):
 s=len(M);inv=[next(j for j in range(s) if M[i][j]==0) for i in range(s)]
 groups=comps(n,[(u,v) for u,v,z in E if profile[u]==profile[v]])
 opts=[]
 for C in groups:
  root=min(C);path={root:0};todo=[root]
  for u in todo:
   for x,y,z in E:
    if x==u and y in C and y not in path:path[y]=M[path[u]][z];todo.append(y)
    if y==u and x in C and x not in path:path[x]=M[path[u]][inv[z]];todo.append(x)
  variants=[]
  for bits in range(1<<s):
   if bits.bit_count()!=profile[root]:continue
   sets={u:{M[g][path[u]] for g in range(s) if bits>>g&1} for u in C}
   if all({M[g][z] for g in sets[u]}==sets[v] for u,v,z in E if u in C and v in C):variants.append(sets)
  opts.append(variants)
 total=0
 for V in product(*opts):
  A={u:g for X in V for u,g in X.items()}
  total+=all(A[v]<={M[g][z] for g in A[u]} for u,v,z in E)
 return total
from collections import Counter
tested=0
for _ in range(24):
 s=3;n=3;M=cyclic(s)
 E=[(u,v,rng.randrange(s)) for u in range(n) for v in range(u+1,n) for i in range(2) if rng.randrange(3)]
 N,D=lift(n,E,M)
 if len(comps(N,D))!=1:continue
 C=Counter(tuple(sum(bits>>(u*s+i)&1 for i in range(s)) for u in range(n)) for bits,_ in cuts(N,D))
 for profile in product(range(s+1),repeat=n):
  if len(set(profile))==1 or any(profile[u]<profile[v] for u,v,z in E):continue
  ck(reconstruct(n,E,M,profile)==C[profile]);tested+=1
print('profile converse tests',tested,'total exact assertions',checks)
