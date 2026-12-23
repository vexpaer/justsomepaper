"""Exact integer/rational regression for the supplemental algebra.
No numerical test is a substitute for the proof in the manuscript."""
from fractions import Fraction as F
from random import Random
from math import prod
rng = Random(20261224)

# Gaussian integers represented as (real, imaginary).
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def norm(a): return a[0]**2+a[1]**2
def sm(xs):
    z=(0,0)
    for x in xs: z=add(z,x)
    return z
def adj(A): return [[conj(x) for x in row] for row in zip(*A)]
def mm(A,B):
    return [[sm(mul(x,y) for x,y in zip(a,b)) for b in zip(*B)] for a in A]
def tr(A): return sm(A[i][i] for i in range(len(A)))
def tr2(A): return tr(mm(A,A))
def purity(A): return tr2(mm(A,adj(A)))[0]
def randmat(n,m): return [[(rng.randrange(-3,4),rng.randrange(-3,4)) for _ in range(m)] for _ in range(n)]
negative=0
for _ in range(2000):
    n,m=rng.randrange(1,6),rng.randrange(1,6)
    X,Y=randmat(n,m),randmat(n,m)
    C=mm(Y,adj(X)); E=mm(adj(X),Y)
    c=tr(mm(mm(X,adj(X)),mm(Y,adj(Y))))
    w=tr(mm(mm(adj(X),X),mm(adj(Y),Y)))
    M=tr2(C)
    assert M==tr2(E)
    assert c[1]==w[1]==0 and min(c[0],w[0])>=0
    assert norm(M)<=min(c[0],w[0])**2
    Z=lambda sign:[[add(x,mul((0,sign),y)) for x,y in zip(a,b)] for a,b in zip(X,Y)]
    assert purity(Z(1))+purity(Z(-1))==2*(purity(X)+purity(Y)+2*(c[0]+w[0]-M[0]))
    negative+=M[0]<0
assert negative>0
print('2000 Gaussian-integer rectangular cyclic/phase controls; negative real M:',negative)
for d in range(6,10001):
    R=F(10*(d-2)*(d-3),d*(d+1)); R2=F(5*(d-3),d+1)
    assert R>F(5,2)
    def L(p,q): return ((R+5)*p/2+(R-R2)*q/2-(R-F(5,2))*min(2*p,2*R2*q/15))/R
    a,b,c=L(F(1),F(0)),L(F(1),15/R2)/(1+15/R2),L(F(0),F(1))
    assert a==(R+5)/(2*R) and b==F(3,2*d) and c==F(d-4,4*(d-2))
    eta=min(b,c)
    assert 0<eta<=a
    p,q=F(rng.randrange(100),200),F(rng.randrange(100),200)
    assert L(p,q)>=eta*(p+q)
print('9995 dimensions: exact extreme-ray identities and positive deficit')
for r in range(2,7):
    for _ in range(1000):
        A,D=F(rng.randrange(100),100),F(rng.randrange(100),100)
        assert max(-(r-2)*A,A-D/2)>=-F(r-2,2*(r-1))*D
assert 14*3-6**2==6
print('5000 exact rank inequalities; stability matrix positive definite')
