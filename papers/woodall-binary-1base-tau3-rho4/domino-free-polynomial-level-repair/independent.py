"""Exhaustive labelled 4x4 deletion graphs; no incoming code imported."""
from itertools import combinations
from math import lcm
from fractions import Fraction
from collections import Counter
N=4;full=(1<<N)-1
dominoes=[]
for rows in combinations(range(N),3):
 for cols in combinations(range(N),3):
  mask=sum(1<<(N*i+j) for i in rows for j in cols)
  for i,i2 in combinations(rows,2):
   for j,j2 in combinations(cols,2):
    dominoes.extend([(mask,mask ^ (1<<(N*i+j)) ^ (1<<(N*i2+j2))), (mask,mask ^ (1<<(N*i+j2)) ^ (1<<(N*i2+j)))])
den=lcm(*range(1,17))
counts=Counter(); max_charge=0; max_ratio=Fraction(0)
for g in range(1<<(N*N)):
 rows=[(g>>(N*i))&full for i in range(N)]
 cols=[sum((1<<i) for i in range(N) if rows[i]>>j&1) for j in range(N)]
 def common(shores,x):
  t=full
  for i in range(N):
   if x>>i&1:t &= shores[i]
  return t
 # independent exhaustive rectangle test via all nonempty A and B;
 # maximality means each is the other's common neighborhood.
 bic=set()
 for A in range(1,full+1):
  B=common(rows,A)
  if B and common(cols,B)==A:bic.add((A,B))
 domino=any(g&mask==pattern for mask,pattern in dominoes)
 # compare induced forbidden-pattern test with edge-chain characterization
 chain=True; charge={}
 for i in range(N):
  for j in range(N):
   Q=[(A,B) for A,B in bic if A>>i&1 and B>>j&1]
   for (A,B),(C,D) in combinations(Q,2):
    if A&C not in (A,C):chain=False
   charge[i,j]=sum(den//(A.bit_count()*B.bit_count()) for A,B in Q)
 assert chain == (not domino),g
 counts['graphs']+=1
 if domino:continue
 counts['domino-free']+=1;counts['bicliques']+=len(bic)
 vectors=[]
 for i in range(N):
  for j in range(N):
   if not (rows[i]>>j&1):continue
   for k in range(N):
    if cols[j]>>k&1:
     B=rows[i]&rows[k]
     v=tuple(t+1 for t in range(N) if B>>t&1)
     vectors.append(v+(0,)*(N-len(v)))
 # Stable counting-sort passes, right-to-left; dedup before closing.
 for t in reversed(range(N)):
  buckets=[[] for _ in range(N+1)]
  for v in vectors:buckets[v[t]].append(v)
  vectors=[v for bucket in buckets for v in bucket]
 unique=[v for i,v in enumerate(vectors) if not i or v!=vectors[i-1]]
 candidate_B={sum(1<<(j-1) for j in v if j) for v in unique}
 assert len(candidate_B)==len(unique)
 assert {(common(cols,B),B) for B in candidate_B}==bic,g
 counts['pairwise-closure-candidates']+=len(candidate_B)
 assert all(v<=den for v in charge.values())
 counts['edge-charges']+=g.bit_count()
 if g:max_ratio=max(max_ratio,Fraction(len(bic),g.bit_count()))
 max_charge=max(max_charge,max(charge.values()))
 assert len(bic)<=g.bit_count()
print(dict(counts))
print('max charge:',Fraction(max_charge,den),'max bicliques/edges:',max_ratio)
print('All exhaustive forbidden-pattern, chain, closure and charge checks PASS')
