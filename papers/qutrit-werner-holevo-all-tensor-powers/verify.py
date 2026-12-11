"""Exact SU(3) Casimir and scalar inequalities, no floating point."""
import sympy as S
from itertools import combinations,product
from fractions import Fraction as F
from math import isqrt
r=range(3); i=S.I
E={(a,b):S.eye(3)[:,a]*S.eye(3)[b,:] for a,b in product(r,repeat=2)}
B=[m for a,b in combinations(r,2) for m in [E[a,b]+E[b,a],i*(E[a,b]-E[b,a])]]
B.extend([S.diag(1,-1,0), S.diag(1,1,-2)])
g=[S.trace(x*x) for x in B]; n=range(8)
assert all(S.trace(x*y)==(g[a] if a==b else 0) for a,x in enumerate(B) for b,y in enumerate(B))
# Skew-adjoint commutator matrices in this exact non-orthonormal basis.
A=[S.Matrix(8,8,lambda a,b:S.expand(S.trace(B[a]*(-i*(x*B[b]-B[b]*x))))/g[a]) for x in B]
assert sum((x*x/z for x,z in zip(A,g)),S.zeros(8))==-6*S.eye(8)
K=sum((S.kronecker_product(x,x)/(4*z) for x,z in zip(A,g)),S.zeros(64))
sq=lambda a,b:8*a+b
vec=lambda p:S.eye(64)[:,p]
M=S.Matrix.hstack(*[vec(sq(a,a)) for a in n],*[vec(sq(a,b))+vec(sq(b,a)) for a,b in combinations(n,2)])
C=K*M; rows=[sq(a,a) for a in n]+[sq(a,b) for a,b in combinations(n,2)]
K36=C.extract(rows,range(36));assert M*K36==C
inner=S.diag(*[g[a]*g[b] for a,b in product(n,repeat=2)])
D=M.T*inner*M
assert D*K36==K36.T*D
omega=S.Matrix([1/z for z in g]+[0]*28)
P=omega*(omega.T*D)/(omega.T*D*omega)[0]
Id=S.eye(36)
assert K36*P==S.Rational(3,2)*P
assert (K36-S.Rational(3,4)*Id)*(K36+Id/2)==S.Rational(3,2)*P
assert ((K36+Id/2-S.Rational(2)*P)*S.Rational(4,5)).trace()==8
assert S.expand(K36.charpoly().as_expr()-((K36.charpoly().gen-S.Rational(3,2))*(K36.charpoly().gen-S.Rational(3,4))**8*(K36.charpoly().gen+S.Rational(1,2))**27))==0
# Endpoint certificate for the centered SVD inequality.
a=F(3,10); b2=F(16,15)
assert 5*5*b2>7
assert F(28)**2*F(7,15)<F(96,5)**2
assert (F(31,10)+F(96,5))**2<512

def eps(i,j,k):
 if len({i,j,k})!=3:return 0
 return (-1)**sum(a>b for a,b in ((i,j),(j,k),(i,k)))
for a,b,c,d in product(range(3),repeat=4):
 assert sum(eps(a,b,k)*eps(c,d,k) for k in range(3))==int(a==c and b==d)-int(a==d and b==c)
z=sum(eps(a,b,c)**2 for a,b,c in product(range(3),repeat=3))
assert z==6 and F(z*z,27)==F(4,3)
print("Exact checks passed: symmetric-square Casimir, cubic endpoint, wedge normalization")

# General matrix-unit check of the new calibration contraction (all 9x9 H).
# Indices k,l,a,r are pairs; verify the coefficient of each H[a,r].
coords=list(product(range(3),repeat=2))
for (i,b),(j,c),(w,z),(u,v) in product(coords,repeat=4):
 lhs=sum(eps(u,x,i)*eps(v,y,b)*eps(w,x,j)*eps(z,y,c)
         for x,y in coords)
 rhs=(int(u==w and i==j)-int(u==j and i==w))*(int(v==z and b==c)-int(v==c and b==z))
 assert lhs==rhs
 # Four terms: trace, two partial traces, identity map on H.
 assert rhs==(int(u==w and v==z and i==j and b==c)
             -int(u==j and i==w and v==z and b==c)
             -int(u==w and i==j and v==c and b==z)
             +int(u==j and i==w and v==c and b==z))
print("General calibration contraction: 6561 exact matrix-unit coefficients passed")
