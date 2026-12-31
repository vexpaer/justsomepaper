"""Independent direct matrix check in Q[sqrt(q),sqrt(-y^2)] at rational parameters.
Uses exact rational arithmetic, not floating-point eigenvalues.
"""
from fractions import Fraction as F
from itertools import permutations
import sympy as S
s,q=S.symbols('s q',positive=True)
# Explicit coefficients of determinant zero bounds, independently transcribed.
PP=[10,-4,-69,10,176,48,-233,-142,152,104,-24,-16]
MM=[2,-8,-2,21,8,-13,-10,-30,-16,34,24,8]
PC=[16,-28,-66,46,187,84,-232,-332,11,310,172,-56,-72,-16]
MC=[16,-12,-102,54,238,-27,-299,-89,193,132,-58,-78,10,32,8]
def poly(cs,x):
    a=F(0)
    for c in cs:a=a*x+c
    return a
def bounds(s):
    P=(s**3-s-2)**2*(2*s**3-3*s-2)*(8*s**6-18*s**5-19*s**4+28*s**3+23*s**2-10*s-8)/(s**6*(s*s-2)**2*(5*s**3-9*s-2)*(2*s**4-7*s*s+2*s+4))
    M=(s**3-s-2)**2*(2*s**4-7*s*s+2*s+4)*(8*s**5-10*s**4-11*s**3+12*s*s+s-6)/(s**6*(s+1)*(s*s-2)**2*(2*s**6-10*s**5+5*s**4+17*s**3-4*s*s-8*s-8))
    return P,M
def det(M):
    n=len(M);ans=E(0)
    for p in permutations(range(n)):
        v=E((-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n)))
        for i,j in enumerate(p):v=v*M[i][j]
        ans=ans+v
    return ans
class E:
    def __init__(self,x=0):
        self.a=x if isinstance(x,tuple) else (F(x),F(0),F(0),F(0))
    def __add__(self,b):
        if not isinstance(b,E):b=E(b)
        return E(tuple(x+y for x,y in zip(self.a,b.a)))
    __radd__=__add__
    def __neg__(self):return E(tuple(-x for x in self.a))
    def __sub__(self,b):return self+-E(b) if not isinstance(b,E) else self+-b
    def __mul__(self,b):
        if not isinstance(b,E):b=E(b)
        c=[F(0)]*4
        for i,x in enumerate(self.a):
            if x:
                for j,y in enumerate(b.a):
                    if y:c[i^j]+=x*y*(Q if i&j&1 else 1)*(-Y2 if i&j&2 else 1)
        return E(tuple(c))
    __rmul__=__mul__
    def real(self):
        assert self.a[1:]==(0,0,0),self.a
        return self.a[0]
    def positive(self):
        a,b,c,d=self.a
        assert c==d==0
        if a>=0 and b>=0:return a>0 or b>0 and Q>0
        if a<=0 and b<=0:return False
        return a*a>b*b*Q if a>0 else b*b*Q>a*a
    def conj(self):return E((self.a[0],self.a[1],-self.a[2],-self.a[3]))
def comp(A,B):return [[sum(B[i][j]*A[i][k]*B[k][l] for i in range(len(A)) for k in range(len(A))) for l in range(len(B[0]))] for j in range(len(B[0]))]
def matrix(s,q):
    global Q,Y2
    Q=q;t=2*(s**3-s-2)/(s*(s*s-2));c=t*(1-1/s**2);a=t/(2*s);Y2=a*(2-a)
    ga=E((0,1,0,0));iy=E((0,0,1,0))
    al=(t+c)/2;be=(2*t-c)/(2*(s*s+1))
    k2=(s-1)*(s+1)*(2*s*s-s-2)/((2*s*s-1)*(s**3-s-2))
    K=(1-k2)*al*be/(al*be+q)
    R=[[t,0,-a,-a],[0,t,-a,-a],[-a,-a,t,-c],[-a,-a,-c,t]]
    Y=[[0,0,1,-1],[0,0,1,-1],[-1,-1,0,2/s],[1,1,-2/s,0]]
    A=[[E(R[i][j])+iy*Y[i][j] for j in range(4)] for i in range(4)]
    l=[1,-1,0,0];z=[0,0,1,-1];v=[s,s,-1,-1]
    C=[[E(al*z[i]*z[j]+be*v[i]*v[j])+ga*(z[i]*v[j]-v[i]*z[j]) for j in range(4)] for i in range(4)]
    D=[[E((t*l[i]*l[j]/2)**2)+K*C[i][j]*C[i][j] for j in range(4)] for i in range(4)]
    p=[1,1,s,s]
    for i in range(4):
        assert sum(A[i][j]*p[j] for j in range(4)).a==(0,0,0,0)
        for j in range(4):
            if i!=j:assert ((A[i][j]+1)*(A[i][j]+1).conj()).real()==1
    sw=[0,1,3,2]
    for i in range(4):
        for j in range(4):
            assert A[sw[i]][sw[j]].a==A[i][j].conj().a
            assert D[sw[i]][sw[j]].a==D[j][i].a
    Ar=[[E(R[i][j]) for j in range(4)] for i in range(4)]
    plus=[[Ar[i][j]-D[i][sw[j]]*F(1,2) for j in range(4)] for i in range(4)]
    minus=[[Ar[i][j]+D[i][sw[j]]*F(1,2) for j in range(4)] for i in range(4)]
    B=[[1,0],[1,0],[-1,1],[-1,-1]];C=[[1,0,0],[1,0,0],[0,1,1],[0,1,-1]]
    P=comp(plus,B);N=comp(minus,C)
    d1=det(P).real();d2=det(N).real()
    bp,bm=bounds(s)
    # Signs of determinants exactly characterize the two scalar inequalities.
    assert (d1>0)==(q<bp);assert (d1<0)==(q>bp)
    assert (d2>0)==(q>bm);assert (d2<0)==(q<bm)
    if bm<q<bp:
        assert P[0][0].real()>0
        assert N[0][0].real()>0
        assert det([r[:2] for r in N[:2]]).real()>0
    # Verify direct five-dimensional group-space compression, including its determinant sign,
    # independent of the symmetry block diagonalization. Skip expensive determinant except selected points.
    if q==(bp+bm)/2 and bm<bp and s.denominator<=50:
        H=[[Ar[i][j] if i<4 and j<4 else Ar[i-4][j-4].conj() if i>=4 and j>=4 else -D[i][j-4]*F(1,2) if i<4 else -D[j][i-4]*F(1,2) for j in range(8)] for i in range(8)]
        G=[[1,0,0,0,0],[1,0,0,0,0],[0,1,0,0,0],[0,0,1,0,0],[0,0,0,1,0],[0,0,0,1,0],[0,0,0,0,1],[-2,-1,-1,-2,-1]]
        X=comp(H,G)
        for i in range(1,6):assert det([r[:i] for r in X[:i]]).positive()
    return 4+12+32+4+(3 if bm<q<bp else 0)
count=0; good=0; bad=0
for i in range(1,281):
    s=1+F(i,1000)
    bp,bm=bounds(s)
    for q in [bm/2,bm+F(1,10),max(F(0),bp+F(1,10)),max(F(0),(bp+bm)/2)]:
        count+=matrix(s,q);good+=int(bm<q<bp);bad+=int(not bm<q<bp)
for s in [F(12178925159,10**10),F(12178925160,10**10),F(6,5),F(11,10)]:
    bp,bm=bounds(s)
    count+=matrix(s,max(F(0),(bp+bm)/2));good+=int(bm<bp);bad+=int(not bm<bp)
print('exact matrix assertions',count,'strict-positive cases',good,'obstructed cases',bad)
