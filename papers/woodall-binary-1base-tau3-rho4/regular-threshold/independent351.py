from itertools import combinations,product,combinations_with_replacement
from collections import Counter
import verify_r351_regular_q81_threshold as r351
def check(n):
 E=list(combinations(range(n),2));m=len(E); masks=[s for s in range(1,2**n-1) if s.bit_count()>=2]
 pairs=[([i for i,(a,b) in enumerate(E) if s>>a&1 and s>>b&1],s.bit_count()-1) for s in masks]
 trees=[t for t in combinations(range(m),n-1) if r351.is_tree(n,[E[i] for i in t])]
 # independently determine K4 minors by branch sets. n<=5 means 4 singleton or (2,1,1,1).
 km=[]
 for q in combinations(range(n),4):
  km.append(tuple(E.index(e) for e in combinations(q,2)))
 def hasK(mt):
  if any(all(mt[j] for j in q) for q in km):return True
  if n==5:
   for i,(a,b) in enumerate(E):
    if not mt[i]:continue
    rem=[j for j in range(n) if j not in (a,b)]
    if all(mt[E.index(tuple(sorted(e)))] for e in combinations(rem,2)) and all(mt[E.index(tuple(sorted((a,c))))] or mt[E.index(tuple(sorted((b,c))))] for c in rem): return True
  return False
 def pack(mt,k): return all(sum(mt[i] for i in es)<=k*r for es,r in pairs)
 def enum(rem,L):
  if L==0:
   if rem==0:yield ()
   return
  for x in range(max(0,rem-3*(L-1)),min(3,rem)+1):
   for tail in enum(rem-x,L-1):yield (x,)+tail
 cnt=bad=kc=0
 for mt in enum(3*(n-1),m):
  if not pack(mt,3):continue
  cnt+=1
  if not hasK(mt):continue
  kc+=1
  for t in trees:
   if not all(mt[i] for i in t):continue
   nxt=tuple(v-(i in t) for i,v in enumerate(mt))
   if pack(nxt,2) and not hasK(nxt):break
  else:
   bad+=1
   print('BAD',n,mt)
 print('graphic',n,'valid',cnt,'K4',kc,'fail',bad,flush=True)
 assert not bad
for n in [4,5]:check(n)
def rank(C):
 b=[0]*4
 for x in C:
  while x:
   j=x.bit_length()-1
   if b[j]:x^=b[j]
   else:b[j]=x;break
 return sum(bool(x) for x in b)
# independent fundamental cycle basis with K3,3 tree edges (0-3,0-4,0-5,1-3,2-3).
edges=list(product(range(3),range(3,6)));cycles=[{(0,3),(0,v),(u,3),(u,v)} for u in (1,2) for v in (4,5)]
cols=[sum((e in C)<<j for j,C in enumerate(cycles)) for e in edges]
assert len(set(cols))==9 and rank(cols)==4
def K4(C):
 if rank(C)==3:return len(set(C)-{0})>=6
 for q in set(C)-{0}:
  w=q.bit_length()-1
  D={x^q if x>>w&1 else x for x in C}
  if len(D-{0})>=6:return True
 return False
# Independent enumerate exactly which parallel expansions have 3 disjoint bases.
cnt=bad=0
for added in combinations_with_replacement(range(9),3):
 C=cols+[cols[i] for i in added]
 bases=set()
 for B in combinations(range(12),4):
  if rank([C[i] for i in B])==4:bases.add(sum(1<<i for i in B))
 full=(1<<12)-1
 ok=False;haspack=False
 for B in bases:
  R=full^B
  # mask subbases
  for A in bases:
   if A&R==A and R^A in bases:
    haspack=True
    if not K4([C[i] for i in range(12) if R>>i&1]):ok=True
    break
  if ok:break
 if haspack:
  cnt+=1
  if not ok:bad+=1;print('BAD COG',added)
print('cographic',cnt,'fail',bad,flush=True)
assert bad==0
# Check all six simple binary extensions by an actual F7* restriction.
from functools import reduce
for v in sorted(set(range(1,16))-set(cols)):
 D=cols+[v]
 for J in combinations(range(10),7):
  C=[D[i] for i in J]
  if rank(C)!=4:continue
  null=[m for m in range(1,128) if reduce(int.__xor__,[C[i] for i in range(7) if m>>i&1],0)==0]
  # Dual rank-three row space is the [7,3,4] simplex code: every nonzero word has weight 4.
  # This forces seven distinct nonzero dual columns (by character orthogonality).
  if len(null)==7 and all(x.bit_count()==4 for x in null):
   print('nonregular extension',v,J,'F7*');break
 else:raise RuntimeError(v)
