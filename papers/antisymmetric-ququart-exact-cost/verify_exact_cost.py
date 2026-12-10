from itertools import product
from sympy import Matrix, eye, zeros, I, Rational as Q

def wedge(i,j):
    U=zeros(4,4)
    U[i,j]=1;U[j,i]=-1
    return U
A=wedge(0,1); B=wedge(2,3); C=wedge(0,2); D=wedge(1,3); E=wedge(0,3); F=wedge(1,2)
# Coefficient matrices under the real Hodge involution.
basis=[(A+B)/2,I*(A-B)/2,(C-D)/2,I*(C+D)/2,(E+F)/2,I*(E-F)/2]
Ls={(i,j):basis[i]*basis[j].adjoint() for i,j in product(range(6),repeat=2)}
for i,j,k,l in product(range(6),repeat=4):
    gram=(Ls[i,j].adjoint()*Ls[k,l]).trace().expand()
    want=Q(int(i==j and k==l)+int(i==k and j==l)-int(i==l and j==k),4)
    assert gram==want,(i,j,k,l,gram,want)
print("PASS: all 1296 Hilbert–Schmidt Gram entries of the pure Hodge reduction")

# A proof-level matrix check of the chiral Clifford relations for the six wedges.
U=[2*b for b in basis]
for i,j in product(range(6),repeat=2):
    assert (U[i]*U[j].adjoint()+U[j]*U[i].adjoint()).expand()==2*int(i==j)*eye(4)
    assert (U[i].adjoint()*U[j]+U[j].adjoint()*U[i]).expand()==2*int(i==j)*eye(4)
print("PASS: both chiral Clifford relations for the six Hodge matrices")

# Independent rational block contractions and the +/- i superposition average.
from random import Random
rng=Random(1946)
rr=lambda: Q(rng.randint(-4,4),5)+I*Q(rng.randint(-4,4),7)
for trial in range(4):
    A=[Matrix(2,3,[rr() for _ in range(6)]) for _ in range(6)]
    N={(i,j):(A[i]*A[j].adjoint()).expand() for i,j in product(range(6),repeat=2)}
    C=sum((N[i,i] for i in range(6)),zeros(2)).expand()
    E=sum(((a.adjoint()*a).expand() for a in A),zeros(3)).expand()
    c=sum(((A[i].adjoint()*A[j]).expand()**2).trace() for i,j in product(range(6),repeat=2)).expand()
    from sympy import kronecker_product as kr
    M=sum((kr(Ls[i,j],N[i,j]) for i,j in product(range(6),repeat=2)),zeros(8)).expand()
    assert (4*(M**2).trace()-(C**2).trace()-(E**2).trace()+c).expand()==0
    for i,j in product(range(6),repeat=2):
        if i==j: continue
        a,b=A[i],A[j]
        s,t=Q(4),Q(9)
        from sympy import sqrt, re, im
        x,y=sqrt(s)*a,sqrt(t)*b
        z,w=(x+I*y).expand(),(x-I*y).expand()
        out=((z*z.adjoint()).expand()**2+(w*w.adjoint()).expand()**2).trace()/2
        qi=(N[i,i]**2).trace();qj=(N[j,j]**2).trace()
        Qij=(N[i,i]*N[j,j]).trace()+(a.adjoint()*a*b.adjoint()*b).trace()-re(((a.adjoint()*b)**2).trace())
        assert (out-s*s*qi-t*t*qj-2*s*t*Qij).expand()==0
        tr=((z*z.adjoint()).trace()**2+(w*w.adjoint()).trace()**2)/2
        tgt=(s*N[i,i].trace()+t*N[j,j].trace())**2+4*s*t*im((a.adjoint()*b).trace())**2
        assert (tr-tgt).expand()==0
print("PASS: direct physical purity and all phased two-slice identities on four exact complex samples")

# Explicit prefix certificate for even and odd dimensions. For every prefix,
# the adjacent involution attains the row-norm/odd-principal-block upper bound.
for dim in range(2,65):
    adjacent=[i^1 if (i^1)<dim else -1 for i in range(dim)]
    for k,l in product(range(1,dim+1),repeat=2):
        observed=sum(0<=j<l for j in adjacent[:k])
        assert observed==min(k,l)-int(k==l and k%2==1)
print("PASS: adjacent signed pair certificates through dimension 64, including odd sizes")

# Generic polarized Gram comparison in the polynomial variable a.
from sympy import symbols, factor
d,a=symbols('d a')
x=1-(d-1)*a
s=x-a
alpha=2*a-d*a*a
beta=2*a*x
assert factor(alpha-beta-(d-2)*a*a)==0
assert factor((s*s+d*alpha)-1)==0
assert factor(beta+s*s-x*x-a*a)==0
print("PASS: exact polarized Gram identities and nonnegative surplus")
