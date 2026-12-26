from itertools import product
from collections import Counter
W=[(0,6),(0,7),(1,7),(2,8),(2,9),(3,9),(4,10),(4,11),(5,11)]
S=[{0,6,2,8,4,10},{0,6,2,3,9,5},{1,2,8,4,5,11},{0,1,7,3,4,10}]
sig=[sum(1<<j for j,x in enumerate(S) if v in x) for v in range(12)]
Z=[(u,v) for u in range(12) for v in range(12) if sig[v]&sig[u]==sig[v] and u!=v and (u,v) not in W]
assert len(Z)==15
cuts=[]
for m in range(1,4095):
 if any((m>>v&1) and not(m>>u&1) for u,v in W+Z):continue
 cuts.append({i for i,(u,v) in enumerate(W) if (m>>u&1) and not(m>>v&1)})
assert len(cuts)==127 and min(map(len,cuts))==2
patterns=[{1,4,7},{1,3,5,6,8},{0,2,4,6,8},{0,2,3,5,7}]
assert all(j&c for c in cuts for j in patterns)
assert Counter(i for j in patterns for i in j)==Counter({i:2 for i in range(9)})
# Independently check exact degrees at every residue and a wide range, using signatures and counted classes.
internal=[1,3,5,6,8,10]; highS=[1,3,5]; highT=[6,8,10]
def mult(d,high):
 m,r=divmod(d+1,5)
 base,bump=(m,0) if r==3 else (m,1) if r==4 else (m-1,3+r)
 order=high+[v for v in internal if v not in high]
 return {v:base+(i<bump) for i,v in enumerate(order)}
for d in range(7,10007):
 a=mult(d,highS); b=mult(d,highT)
 A={**a,0:1,2:1,4:1}; B={**b,7:1,9:1,11:1}
 assert sum(A.values())==sum(B.values())==(6*d+6)//5
 assert max(sum(m for v,m in B.items() if sig[v]&sig[u]!=sig[v]) for u in A)==d
 assert max(sum(m for u,m in A.items() if sig[v]&sig[u]!=sig[v]) for v in B)==d
 assert min(a.values())>=1 and min(b.values())>=1
 if d>=12:assert min(a.values())>=2 and min(b.values())>=2
print("4094 exact core shores; 127 predecessor-closed; all four patterns hit all; 10000 degree profiles PASS")
