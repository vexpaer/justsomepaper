"""Exact coefficient/regime and covariance identities; no floating-point tests."""
from itertools import product
from random import Random
from fractions import Fraction as F
rng=Random(1418)
for a in product(range(1,16),repeat=3):
    A=sum(a); m=min(a); k=[x*(A-x) for x in a]; cap=m*(A-m)
    assert min(k)==cap
    assert A*(A-2*m)*A*(A+m)>=4*cap**2
    for i,j,l in [(0,1,2),(0,2,1),(1,2,0)]:
        u,v,w=a[i]*a[j],a[i]*a[l],a[j]*a[l]
        assert 2*k[i]*k[j]+4*u*u-6*cap*u>=0
        assert 4*k[i]*w+8*u*v==4*a[0]*a[1]*a[2]*(A+a[i])
for _ in range(1200):
    a=[rng.randrange(1,15) for _ in range(3)]; A=sum(a);m=min(a);cap=m*(A-m)
    U=[(F(1-t*t,1+t*t),F(2*t,1+t*t)) for t in
       [F(rng.randrange(-10,11),rng.randrange(1,31)) for _ in range(3)]]
    R=[sum(ai*u[j] for ai,u in zip(a,U)) for j in range(2)]
    S=[[sum(ai*u[i]*u[j] for ai,u in zip(a,U)) for j in range(2)] for i in range(2)]
    det=lambda m:m[0][0]*m[1][1]-m[0][1]*m[1][0]
    p=det(S)
    C0=det([[S[i][j]-R[i]*R[j]/A for j in range(2)] for i in range(2)])
    c2=sum(x*x for x in R)
    q=sum(R[i]*S[i][j]*R[j] for i in range(2) for j in range(2))
    assert p+q/A==c2+C0
    area=(U[1][0]-U[0][0])*(U[2][1]-U[0][1])-(U[1][1]-U[0][1])*(U[2][0]-U[0][0])
    assert C0==F(a[0]*a[1]*a[2],A)*area**2
    E=A*A-c2; p0=E-E*E/(4*cap)
    assert p>=p0+F(A*(A+m),4*cap)*C0
    if A*(A-2*m)<=c2<A*A:
        assert p*c2>=p0*(c2+C0)
print('PASS: 3375 mass triples, 1200 exact rational covariance/regime checks.')
