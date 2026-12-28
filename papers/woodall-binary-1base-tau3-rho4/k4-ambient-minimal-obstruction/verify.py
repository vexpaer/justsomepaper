from itertools import combinations,product
S=set(range(7));lines=[{0,3,4},{1,3,5},{0,1,2},{2,4,5}]
bases=[set(x) for x in combinations(S,3) if set(x) not in lines]
def rank(B,T):return max(len(x&T) for x in B)
def close(A,V):
 A={frozenset(x) for x in A if x and x!=V}
 while True:
  B=A|{a|b for a in A for b in A if a|b!=V}|{a&b for a in A for b in A if a&b}
  if B==A:return A
  A=B
# All ambient cell families containing the required masks; extra cells multiplicity immaterial.
masks={x:sum(1<<i for i,L in enumerate(lines) if x not in L) for x in S}
required=set(masks.values())|{1,2,4,8}
optional=set(range(1,16))-required
n=0
for bits in product([0,1],repeat=len(optional)):
 V=S|set(range(7,11))
 m=masks|{7+i:1<<i for i in range(4)}
 for idx,b in enumerate(bits):
  if b:V.add(11+idx);m[11+idx]=sorted(optional)[idx]
 U=[{x for x in V if m[x]>>i&1} for i in range(4)]
 F=close(U,V)
 f=lambda W:-2+len(W&set(range(7,11)))+(6 in W)
 for W in F:
  assert f(W)<=2-rank(bases,S-set(W))
  # valid inequality follows from rank inequality, which follows from flacets + box for sparse paving:
  strict=1+f(W)
  T=S-set(W)
  bound=min(len(T),3)
  if len(T)==3 and T in lines:bound=2
  assert strict<=3-bound
  n+=1
 assert all(f(u)==0 and frozenset(u) in F for u in U)
 assert all(u!=V for u in U)
print('ambient families',2**len(optional),'bounds',n)
# six-set obstruction and missing private certificate on all cells
a=lambda m,i: bool(m>>i&1)
for m in range(16):
 x=[a(m,i) for i in range(4)]
 t=sum(x)
 f=[all(x),sum(x[i] for i in (0,1,3))>=2,sum(x[i] for i in (0,1,2))>=2,sum(x[i] for i in (0,2,3))>=2,sum(x[i] for i in (1,2,3))>=2,any(x)]
 assert 2*f[0]+sum(f[1:5])+2*f[5]==2*t
 if m not in (0,1):
  w=[all(x),(x[0] and x[2]) or (x[0] and x[3]) or (x[1] and x[3]),x[2] or (x[0] and x[1]),x[1] or x[3]]
  assert sum(w)==t
print('balanced cells checked')
# direct minor enumeration, construction for every contraction
H=[{0,1,4,5},{0,2,4,6},{0,1,2,3},{0,3,5,6}]
S8=set(range(8)); B=[set(x) for x in combinations(S8,4) if set(x) not in H]
for e in S8:
 T=S8-{e}
 C=[b-{e} for b in B if e in b]; L=[set(x) for x in combinations(T,3) if set(x) not in C]
 if e==0:
  assert len(L)==4
 elif e==7:
  assert not L
 else:
  assert len(L)==2 and len(L[0]&L[1])==1
  U=[T-l for l in L]; F=close(U,T)
  p=next(iter(U[0]-U[1]));q=next(iter(U[1]-U[0]))
  f=lambda W:-1+(p in W)+(q in W)
  for W in F:
   assert f(W)<=2-rank(C,T-set(W))
  assert all(f(u)==0 for u in U)
  assert all((all(len(b&W)>=1+f(W) for W in F))==(b in C) for b in map(set,combinations(T,3)))
 # reversal is isomorphism to dual
 D=[b for b in B if e not in b]
 Cdu=[T-b for b in D]
 Bother=[{7-x for x in b-{7-e}} for b in B if 7-e in b]
 assert {frozenset(x) for x in Cdu}=={frozenset(x) for x in Bother}
print('8 contractions + dual deletions PASS')
# Verify complement-rank certificates and the exact apex contraction.
U=[S-L for L in lines]
W=[set.intersection(*U)]
for tri in combinations(range(4),3):
 W.append(set.union(*(U[i]&U[j] for i,j in combinations(tri,2))))
W.append(set.union(*U))
assert [rank(bases,S-x) for x in W]==[3,3,3,3,3,0]
W=[set.intersection(*U),(U[0]&U[2])|(U[0]&U[3])|(U[1]&U[3]),U[2]|(U[0]&U[1]),U[1]|U[3]]
assert [rank(bases,S-x) for x in W]==[3,3,2,1]
assert {frozenset(x-1 for x in b if x) for b in B if 0 in b}=={frozenset(x) for x in bases}
print('rank certificate + apex contraction PASS')
