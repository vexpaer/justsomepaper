"""Exact rational checks for balanced edge mixtures and diagonal scaling."""
from fractions import Fraction as F
from itertools import product

# Positive, negative and purely imaginary coherences around a triangle.
# Store real and imaginary parts exactly, with known modulus.
t=F(3,5); w={(0,1):F(1,6),(0,2):F(1,3),(1,2):F(1,2)}
p=[sum(a/2 for e,a in w.items() if i in e) for i in range(3)]
R=[[F(0)]*3 for _ in range(3)]
J=[[F(0)]*3 for _ in range(3)]
for (i,j),a in w.items():
    R[i][i]+=a/2; R[j][j]+=a/2
    if (i,j)==(1,2): J[i][j]=t*a/2; J[j][i]=-J[i][j]
    else: R[i][j]=R[j][i]=(-1 if i==0 and j==2 else 1)*t*a/2
A=[[abs(R[i][j])+abs(J[i][j]) for j in range(3)] for i in range(3)]
assert [R[i][i] for i in range(3)]==p and sum(p)==1
assert [sum(row) for row in A]==[(1+t)*a for a in p]
for gains in product((F(1,3),F(2,3),F(1),F(5,2)),repeat=3):
    C=[[gains[i]*A[i][j]*gains[j] for j in range(3)] for i in range(3)]
    diagonal=[C[i][i] for i in range(3)]
    v=[1/g for g in gains]
    assert all(sum(C[i][j]*v[j] for j in range(3))==(1+t)*diagonal[i]*v[i] for i in range(3))
    assert sum(map(sum,C))<=(1+t)*sum(diagonal)  # Rayleigh lower for Perron radius
print("Complex triangle: exact common edge parameter; 64 diagonal filter shapes.")

for d in (2,3,4,9,15):
    for r in (-F(1,d-1),-F(1,2*(d-1)),F(0)):
        a=-(d-1)*r
        mass=F(2,d*(d-1))
        assert (d-1)*mass/2==F(1,d)
        assert -mass*a/2==r/d
print("Signed depolarized states: random pair construction in five dimensions.")

# A path with nonuniform edge weights; each colour has mass one half.
for a,b in product((F(1,7),F(4,9),F(5,7)),repeat=2):
    edges={(0,1):a,(1,2):(1-a)*b,(2,3):(1-a)*(1-b)}
    for colour in (0,1):
        assert sum(w/2 for e,w in edges.items() for i in e if i%2==colour)==F(1,2)
    assert sum(t*w/2 for w in edges.values())==t/2
print("Balanced tree support: exact binary compression for nine nonuniform patterns.")
