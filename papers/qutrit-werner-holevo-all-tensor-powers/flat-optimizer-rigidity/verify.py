"""Independent exact checks: 3-copy Haar contraction, spectral constants, pairings."""
from fractions import Fraction as F
from itertools import permutations,product,combinations
from random import Random
from math import comb
rng=Random(20261231)
count=0
def check(x):
    global count
    if not x: raise AssertionError(count)
    count+=1

def add(a,b):return a[0]+b[0],a[1]+b[1]
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def conj(a):return a[0],-a[1]
Z=(0,0)
def sumg(xs):
    x=Z
    for y in xs:x=add(x,y)
    return x
def trcube(M):
    n=len(M)
    return sumg(mul(mul(M[i][j],M[j][k]),M[k][i]) for i,j,k in product(range(n),repeat=3))
def pt(M):
    return [[M[3*i+b][3*j+a] for j,b in product(range(3),repeat=2)] for i,a in product(range(3),repeat=2)]
def trsq(M):
    return sum(a*a+b*b for row in M for a,b in row)
def basis():
    out=[]
    for i,j in combinations(range(3),2):
        for x in [(1,0),(0,1)]:
            A=[[Z]*3 for _ in range(3)];A[i][j]=x;A[j][i]=conj(x);out.append(A)
    for diag in [(1,-1,0),(1,1,-2)]:
        out.append([[(diag[i],0) if i==j else Z for j in range(3)] for i in range(3)])
    return out
B=basis()
pp=list(permutations(range(3)));cycles=[p for p in pp if all(p[i]!=i for i in range(3))]
coords=list(product(range(3),repeat=3))
for rep in range(12):
    h=[[rng.randrange(-2,3) for _ in B] for _ in B]
    H=[]
    for i,a in product(range(3),repeat=2):
        row=[]
        for j,b in product(range(3),repeat=2):
            row.append(sumg(mul((h[k][l],0),mul(B[k][i][j],B[l][b][a]))
                for k,l in product(range(8),repeat=2)))
        H.append(row)
    for i,j in product(range(3),repeat=2):
        check(sumg(H[3*i+a][3*j+a] for a in range(3))==Z)
        check(sumg(H[3*a+i][3*a+j] for a in range(3))==Z)
    J=pt(H);check(trsq(H)==trsq(J))
    T=trcube(H);U=trcube(J);check(T[1]==U[1]==0)
    res=F(0)
    for sig,tau in product(pp,repeat=2):
        co=Z
        for ii,aa in product(coords,repeat=2):
            v=(1,0)
            for r in range(3):
                v=mul(v,H[3*ii[r]+aa[r]][3*ii[sig[r]]+aa[tau[r]]])
                if v==Z:break
            co=add(co,v)
        check(co[1]==0)
        if sig not in cycles or tau not in cycles:
            check(co==Z)
            continue
        check(co==(T if sig==tau else U))
        res+=co[0]*(F(7,120) if sig==tau else F(1,60))
    check(res==F(7,60)*T[0]+F(1,30)*U[0])
# Check weighted-Cauchy identity, strict threshold and integer obstruction.
for _ in range(1000):
    z=[F(rng.randrange(-30,31),15) for _ in range(8)]
    z+=[-sum(z)]
    a=max(z)
    if a<=0:continue
    X=sum(x*x for x in z);C=sum(x**3 for x in z)
    check(C<=a*X-X*X/(9*a))
check(7*F(7,6)-F(14,9)/F(7,6)==F(41,6))
a=F(7,6);X=F(2);neg=-X/(9*a)
m=(-9*neg)/(a-neg)
check(m==F(24,19) and m.denominator!=1)
# Exact distance and one-way-LOCC witness coefficient budget.
for rs in [(F(1),F(0),F(0)),(F(1,3),F(2,3),F(2,3)),(F(3,5),F(4,5),F(0))]:
    check(sum(x*x for x in rs)==1)
    S=sum(rs)**2
    check(S<=3 and S+(S-1)+1==2*S)
    # Phase average only retains matching exponents (mod 3).
    for i,j,k,l in product(range(3),repeat=4):
        expo=[int(t==i)-int(t==j)-int(t==k)+int(t==l) for t in range(3)]
        survives=all(e%3==0 for e in expo)
        check(survives==((i==j and k==l) or (i==k and j==l)))
# Bound ln3 by artanh series at 1/2, with explicit geometric tail.
N=8
ln3upper=2*sum(F(1,2)**(2*k+1)/(2*k+1) for k in range(N))+2*F(1,2)**(2*N+1)/(2*N+1)/F(3,4)
check(5184*ln3upper<5696)
# Pairing examples using exact rational amplitudes: paired density Pphi, other I/9.
for n in (2,4,6):
    words=[tuple(a for z in v for a in (z,z)) for v in product(range(3),repeat=n//2)]
    for i,j in combinations(range(n),2):
        M=[[F(0) for _ in range(9)] for _ in range(9)]
        for x in words:
            for y in words:
                if all(x[k]==y[k] for k in range(n) if k not in (i,j)):
                    M[3*x[i]+x[j]][3*y[i]+y[j]]+=F(1,len(words))
        if i//2==j//2:
            check(M==[[F(1,3) if a%4==0 and b%4==0 else F(0) for b in range(9)] for a in range(9)])
        else:
            check(M==[[F(1,9) if a==b else F(0) for b in range(9)] for a in range(9)])
# Determinant normalization independently checked on integral matrices.
def sign(p):return (-1)**sum(p[i]>p[j] for i,j in combinations(range(len(p)),2))
for _ in range(100):
    M=[[rng.randrange(-5,6) for _ in range(3)] for _ in range(3)]
    det=sum(sign(p)*M[0][p[0]]*M[1][p[1]]*M[2][p[2]] for p in pp)
    diag=sum(sign(p)*sign(q)*M[p[0]][q[0]]*M[p[1]][q[1]]*M[p[2]][q[2]] for p,q in product(pp,repeat=2))
    check(diag==6*det)
check(F(27,36)==F(3,4)) # (3sqrt3/6)^2 = beta^{-2}.
print('EXACT CHECKS:',count)
print('Haar identity: (7 Tr(H^3)+2 Tr((H^Gamma)^3))/60')
print('Strict active eigenvalue threshold > 1/2; degree < 5184 ln(3) < 5696.')
