"""Exact auxiliary identities; the compactness/variational proof is analytic."""
import itertools as it
import random
from collections import Counter
from fractions import Fraction as F
import sympy as S

checks=Counter()
def ck(ok, kind):
    assert bool(ok), kind
    checks[kind]+=1
rng=random.Random(20270101)
def eps(a,b,c):
    if len({a,b,c})<3: return 0
    return (-1)**sum(i>j for i,j in ((a,b),(a,c),(b,c)))
E=list(it.product(range(3),repeat=2))
# Contract an arbitrary symmetric form on arbitrary v_{ia}, not just optimal data.
# All coefficient calculations independent of Gram stationarity.
for test in range(40):
    V=[tuple(rng.randint(-3,3) for _ in range(3)) for _ in E]
    coeff={t:rng.randint(-4,4) for t in it.combinations_with_replacement(range(3),3)}
    def A(x,y,z):
        return sum(coeff[tuple(sorted((i,j,k)))]*x[i]*y[j]*z[k]
                   for i,j,k in it.product(range(3),repeat=3))
    table=[[[A(x,y,z) for z in V] for y in V] for x in V]
    def Bat(i,j,l,c):
        return sum(eps(a,b,c)*table[3*i+a][3*j+b][l]
                   for a,b in it.product(range(3),repeat=2))
    M=[[sum(eps(i,j,k)*eps(a,b,c)*table[3*i+a][3*j+b][l]
             for (i,a),(j,b) in it.product(E,repeat=2))
        for l in range(9)] for k,c in E]
    for k,c in E:
        i,j=(k+1)%3,(k+2)%3
        for l in range(9):
            ck(M[3*k+c][l]==2*Bat(i,j,l,c),'calibration contraction')
    val=sum(Bat(0,1,6+c,c) for c in range(3))
    ck(sum(M[i][i] for i in range(9))==6*val,'scalar calibration')
# Cauchy--Schwarz error map E=2 R L in an exact rational basis,
# and trace square formula for the nonunital Choi/adjoint decomposition.
I=S.eye(3)
basis=[S.eye(3)]
D1=S.diag(1,-1,0); D2=S.diag(1,1,-2)
basis += [D1,D2]
for i,j in it.combinations(range(3),2):
    X=S.zeros(3); X[i,j]=X[j,i]=1
    Y=S.zeros(3); Y[i,j]=S.I;Y[j,i]=-S.I
    basis += [X,Y]
norm=[S.trace(x*x) for x in basis]
for i,j in it.product(range(9),repeat=2):
    ck(S.trace(basis[i]*basis[j])==(norm[i] if i==j else 0),'HS basis')
def choi(K):
    return S.Matrix(9,9,lambda r,s:sum(
        k[r%3,r//3]*S.conjugate(k[s%3,s//3]) for k in K)/3)
def ptrace_A(rho):
    return S.Matrix(3,3,lambda i,j:sum(rho[3*a+i,3*a+j] for a in range(3)))
for i in range(1,12):
    # Use rational Pythagorean nonunital amplitude damping.
    z=S.Rational(i,12); c=(1-z*z)/(1+z*z); s=2*z/(1+z*z)
    K0=S.diag(1,c,c)
    K1=S.zeros(3); K1[0,1]=s
    K2=S.zeros(3); K2[0,2]=s
    K=[K0,K1,K2]
    ck(sum((k.conjugate().T*k for k in K),S.zeros(3))==I,'trace preserving')
    rho=choi(K); rb=ptrace_A(rho)
    ck(rb!=I/3,'nonunital sample')
    H=3*rho.T-S.kronecker_product(I,rb.T)
    def phi(x): return sum((k*x*k.conjugate().T for k in K),S.zeros(3))
    adj2=sum(S.trace(basis[j]*phi(basis[i]))**2/(norm[i]*norm[j])
             for i,j in it.product(range(1,9),repeat=2))
    ck(S.trace(H*H)==adj2,'centered Gram adjoint norm')
    ck(adj2==9*S.trace(rho*rho)-3*S.trace(rb*rb) and 0<=adj2<=8,'Choi purity')
    # Explicit affine term does not alter composition on traceless inputs.
    for b in basis[1:]:
        ck(S.trace(phi(b))==0,'traceless channel')
        ck(phi(phi(b))==sum((S.trace(t*phi(b))/n*phi(t) for t,n in zip(basis[1:],norm[1:])),S.zeros(3)),
           'composition without affine term')
# Pair contraction at standard Bell: exact determinant coefficient identity.
for _ in range(40):
    X=S.Matrix(3,3,lambda i,j:rng.randint(-4,4))
    Y=S.Matrix(3,3,lambda i,j:rng.randint(-4,4))
    X=X-S.trace(X)*I/3;Y=Y-S.trace(Y)*I/3
    a,b=S.symbols('a b')
    poly=S.Poly((I+a*X+b*Y).det(),a,b)
    ck(poly.coeff_monomial(a*b)==-S.trace(X*Y),'Bell mixed determinant')
    ck(poly.coeff_monomial(a*a)==-S.trace(X*X)/2,'Bell square determinant')
    Z=X+S.I*(Y-Y.T)
    Z=(Z+Z.conjugate().T)/2
    ck(S.trace(Z)==0 and S.trace(Z*Z)==S.trace(Z.conjugate().T*Z),'normal Hermitian sign')
# Bell projectors on overlapping sites, P Q P=P/9.
def entry(i,j,a,b):
    t=list(it.product(range(3),repeat=3))
    u=t[i];v=t[j]; k=3-a-b
    return S.Rational(1,3) if u[a]==u[b] and v[a]==v[b] and u[k]==v[k] else 0
P=S.Matrix(27,27,lambda i,j:entry(i,j,0,1))
Q=S.Matrix(27,27,lambda i,j:entry(i,j,0,2))
for M in (P*P-P,Q*Q-Q,P*Q*P-P/9):
    for x in M: ck(x==0,'overlapping Bell projectors')
# Strict constants; no floating arithmetic or sampled inequalities used here.
cs=[
 F(87,100)**2>F(3,4),
 F(99,100)-12*F(1,100)==F(87,100),
 29**2>800,
 200+29+200+29+400==858,
 858+1<860,
 2*F(1,8)<F(3,4)**2/2, # 2 sqrt(1/8)<3/4
 F(1,4)>68*F(1,100000)+F(72,316),
 316**2<100000,
 F(3,4)>F(17,16*160)+F(18,25),
 F(25,2)**2<160,
 36**2>1280,
 950**2>F(8,9)*1000000,
 951**2<1000000,
 F(9,10)*2>F(4,3),
 F(1,9)+20*F(1,3000)<F(1,2),
 F(21,10000)**2>2*F(1,10**12)+4*F(1,10**6),
 F(199,200)+F(21,10000)+F(1,1000)<F(999,1000),
 F(32,15)*860<43**2,
 (20+43)**2==3969,
 200*F(1,1000)<F(4,3),
 8**2>50, # sqrt50<8
 648+200==848
]
for x in cs: ck(x,'rational constants')
for k,v in sorted(checks.items()): print(k,v)
print('TOTAL',sum(checks.values()))
