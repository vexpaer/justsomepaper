"""Small exact checks of the exterior-square and odd-plane moment reductions."""
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from flint import fmpq_mat
from math import comb

for d in range(3,7):
 inds=list(combinations(range(d),2))
 U=[[int((i+2)%d==j)*((-1)**i) for j in range(d)] for i in range(d)]
 W=[[Q(sum((-1)**(e+f)*U[a[e]][b[f]]*U[a[1-e]][b[1-f]] for e,f in product((0,1),repeat=2)),2*d) for b in inds] for a in inds]
 D=[[Q(U[a[0]][b[0]]*U[a[1]][b[1]]-U[a[0]][b[1]]*U[a[1]][b[0]],d) for b in inds]for a in inds]
 assert W==D
 print(d,'exterior-square pairing contraction exactly agrees')

V=list(product((0,1),repeat=3));I=fmpq_mat([[int(v==w) for w in V] for v in V])
P=list(permutations(range(3)))
def perm(t):return fmpq_mat([[int(tuple(w[j] for j in t)==v) for w in V] for v in V])
Z=[perm(t) for t in P]
G=sum(Z[1:],Z[0])/6
Q0=(I+perm((0,2,1)))/2
R=G/12+(Q0-G)/3
S=sum((q*R*q.transpose() for q in Z),fmpq_mat(8,8))/6
assert R*G==G/12 and (R*G+S)*3/4==I/8
print('Exact odd-plane ensemble and mixed-plane moment maps agree')
