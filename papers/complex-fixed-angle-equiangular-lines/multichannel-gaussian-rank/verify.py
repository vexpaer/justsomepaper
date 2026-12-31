"""Exact arithmetic checks of explicit Gram constructions; SymPy required."""
import sympy as s
from itertools import product
from fractions import Fraction as F
ncheck=0
def check(x):
    global ncheck
    assert bool(x)
    ncheck+=1
J2=s.Matrix([[0,1],[-1,0]])
def J(n): return s.diag(*[J2]*n)
def symplectic(S):
    n=S.rows//2
    check(S.T*J(n)*S==J(n))
    R=S*S.T
    check(R*J(n)*R==J(n))
    return R
def shake(c,t,v):
    n=len(v)+1
    Z=s.diag(1,-1); I=s.eye(2)
    S=s.eye(2*n)
    S[:2,:2]=c*I; S[2:4,2:4]=c*I
    S[:2,2:4]=t*Z; S[2:4,:2]=t*Z
    w=s.eye(n-1)[:,0]-s.Matrix(v)
    O=s.eye(n-1) if w==s.zeros(n-1,1) else s.eye(n-1)-2*w*w.T/(w.T*w)[0]
    P=s.diag(s.eye(2),s.kronecker_product(O,I))
    return symplectic(P*S)
def gram(R,ls,load=None,aux=False):
    M=len(ls)-1  # final block is purely real
    L=max(ls)
    C=s.zeros(2*M+sum(ls),L)
    rows=2*M
    for i,l in enumerate(ls):
        axes=list(range(L))
        if load is not None and i==load[0]: axes.remove(0)
        for a in axes[:l]:
            C[rows,a]=1; rows+=1
    if load is not None:C[2*load[0],0]=load[1]
    H=s.diag(R[:2*M,:2*M]+s.I*J(M),s.zeros(sum(ls)))+C*C.T
    check(H==H.conjugate().T)
    # Exact PSD certificate: core pure symplectic Gram (or principal restriction)
    # plus C C^T. Rank checked independently via exact elimination.
    check(H.rank()==M+L+int(aux))
    rows=2*M
    blocks=[]
    for i,l in enumerate(ls):
        ids=([2*i,2*i+1] if i<M else [])+list(range(rows,rows+l))
        rows+=l; blocks.append(ids)
        if i<M:
            check(H.extract(ids[:2],ids[:2])[0,1]==s.I)
            check(H.extract(ids[:2],ids[2:])==s.zeros(2,l))
        check(H.extract(ids[-l:],ids[-l:])==s.eye(l) if l else True)
    for i,ii in enumerate(blocks):
        for jj in blocks[i+1:]:
            check(H.extract(ii,jj).applyfunc(s.im)==s.zeros(len(ii),len(jj)))
    return H
q=s.Rational
for c,t in [(q(5,3),q(4,3)),(q(13,5),q(12,5)),(q(17,8),q(15,8))]:
    nu=c*c+t*t
    R=shake(c,t,[q(3,5),q(4,5)])
    for i,w in enumerate([1,q(9,25),q(16,25)]):
        check(R[2*i:2*i+2,2*i:2*i+2]==(1+(nu-1)*w)*s.eye(2))
    for ls in [(0,0,0,0),(1,1,1,1),(0,1,2,2),(3,1,0,2)]:
        gram(R,ls)
    R=shake(c,t,[q(3,13),q(4,13),q(12,13)])
    for i,w in enumerate([1,q(9,169),q(16,169),q(144,169)]):
        check(R[2*i:2*i+2,2*i:2*i+2]==(1+(nu-1)*w)*s.eye(2))
    for ls in [(0,0,0,0),(1,1,1,1),(2,1,0,2)]:
        gram(R,ls,aux=True)
    R=shake(c,t,[1])
    # Local scaling and absorption; choose scaling ratio r>1.
    for r in [q(5,3),q(13,5)]:
        S=s.diag(1/r,r,1,1)
        check(S.T*J(2)*S==J(2))
        R2=S*R*S.T
        N=nu*r*r
        a=s.sqrt(N-nu/(r*r))
        for ls in [(0,1,1),(1,2,2),(0,0,2)]:
            H=gram(R2,ls,load=(0,a))
            check(s.simplify(H[0,0]-N)==0)
            check(H[1,1]==N)
            check(H[2,2]==nu and H[3,3]==nu)
# Strict polygon: covariance with every local determinant 3/2.
X=s.eye(3)+s.ones(3); R=s.diag(X,X.inv())
perm=[0,3,1,4,2,5]; R=R.extract(perm,perm)
check(R*J(3)*R==J(3))
for i in range(3):check(R[2*i:2*i+2,2*i:2*i+2].det()==q(3,2))
gram(R,(1,1,1,1))
# Sufficient polygon transformations for arbitrary rational deficits.
for m in range(1,5):
    for b in product([F(0),F(1,7),F(1,2),F(2),F(5)],repeat=m):
        offenders=[i for i,x in enumerate(b) if 2*x>sum(b)]
        check(len(offenders)<=1)
        if offenders:
            j=offenders[0]; a=2*b[j]-sum(b)
            extended=(*b,a)
            check(all(2*x<=sum(extended) for x in extended))
            reduced=list(b); reduced[j]-=a
            check(all(x>=0 and 2*x<=sum(reduced) for x in reduced))
            check(reduced[j]==sum(reduced)-reduced[j])
print(f"{ncheck:,} exact assertions passed")
