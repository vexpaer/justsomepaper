from itertools import permutations, combinations
from random import Random
from fractions import Fraction as F
from math import comb
rng=Random(1918)
cases=words=0
def check(A,D):
 global cases,words
 n=len(A); l=sum(A[0]); assert all(sum(row)==l for row in A)
 assert all(0<=A[i][j]<=D and A[i][j]==A[j][i] and (i!=j or A[i][j]==0) for i in range(n) for j in range(n))
 S=0
 for p in permutations(range(n),6):
  z=1
  for a,b in zip(p,p[1:]):z*=A[a][b]
  S+=z; words+=1
 triples=list(combinations(range(n),3)); V={}
 for P in triples:
  V[P]={i:A[a][b]*(A[i][a]+A[i][b]) for i in P for a,b in [tuple(x for x in P if x!=i)]}
 T=0; U=0
 for P in triples:
  for Q in triples:
   if set(P)&set(Q):continue
   for i,v in V[P].items():
    for j,w in V[Q].items():
     T+=A[i][j]*v*w;U+=A[i][j]*v*v
 assert S==T<=U
 # regroup the AM-GM upper bound by the edge opposite the endpoint
 R=comb(n-4,2)*sum(A[a][b]**2*(A[i][a]+A[i][b])**2*(l-A[i][a]-A[i][b]) for a,b in combinations(range(n),2) for i in range(n) if i not in (a,b))
 assert R==U
 L=F(l,D); M=L-1 if L>=2 else L*L/4
 bound=comb(n-4,2)*n*L**3*M/4
 assert F(S,D**5)<=bound
 cases+=1
 return F(S,D**5)
for n in range(6,11):
 for trial in range(60):
  D=12; A=[[0]*n for _ in range(n)]
  # mixtures of up to five cycle-distance graphs, each has constant row sum
  for k in range(rng.randint(1,5)):
   P=list(range(n));rng.shuffle(P);step=rng.randrange(1,n//2+1);w=rng.randint(1,2)
   E={tuple(sorted((P[i],P[(i+step)%n]))) for i in range(n)}
   if any(A[a][b]+w>D for a,b in E):continue
   for a,b in E:A[a][b]+=w;A[b][a]+=w
  check(A,D)
# exact six-cycle equality, no PSD claim
A=[[0]*6 for _ in range(6)]
for i in range(6):A[i][(i+1)%6]=A[(i+1)%6][i]=1
assert check(A,1)==12
# 130 combinatorial half-integral 2-regular polytope vertices: 2-factors or two half-triangles + matching
seen=set()
for P in permutations(range(6)):
 E=tuple(sorted(tuple(sorted((P[i],P[(i+1)%6]))) for i in range(6)))
 if E in seen:continue
 seen.add(E)
 A=[[0]*6 for _ in range(6)]
 for a,b in E:A[a][b]=A[b][a]=1
 check(A,1)
assert len(seen)==60
for T in combinations(range(1,6),2):
 P=(0,)+T;Q=tuple(i for i in range(6) if i not in P)
 A=[[0]*6 for _ in range(6)]
 for a,b in list(combinations(P,2))+list(combinations(Q,2)):A[a][b]=A[b][a]=1
 check(A,1)
 for q in permutations(Q):
  B=[[2*x//2 for x in row] for row in A] # each triangle edge 1/2
  for a,b in zip(P,q):B[a][b]=B[b][a]=2
  check(B,2)
assert F(6*2**3*(2-1),4)==12
assert F(comb(3,2)*7,4)*F(5,2)**3*F(3,2)==F(7875,64)<F(315,2)
print(f"PASS: {cases} exact scaled matrices, {words} ordered sextuples; triple partition, AM-GM regrouping, general bound; cycle equality S6=12.")
