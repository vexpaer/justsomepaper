"""Exact linear-feasibility and independent algebra checks (SymPy)."""
from sympy import Matrix, diag, eye, zeros, I, sqrt, Rational, simplify
from sympy.solvers.simplex import linprog, InfeasibleLPError
from itertools import combinations
from random import Random
F=Rational
checks=0
def ck(x):
    global checks
    assert bool(x); checks+=1
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def make_lp(nu,ell,others,L,N,z,compact=True):
    r=len(nu);m=len(others);M=r+m;h=N-z-M;n=m+h
    if h<0 or z<L:return None
    # variables x_1..r, c_1..n, optionally t_1..n, and n*n slacks
    v=r+n+(n+n*n if compact else 0)
    A=[];B=[]
    def le(coeff,b):
        row=[F(0)]*v
        for i,a in coeff.items():row[i]+=a
        A.append(row);B.append(F(b))
    def lower(i,b):le({i:-1},-b)
    def upper(i,b):le({i:1},b)
    for j,x in enumerate(nu):
        lower(j,nu[j-(z-ell)] if j>=z-ell else 1);upper(j,x)
        if j<r-1:le({j:1,j+1:-1},0)
    for i,(nu_i,ell_i) in enumerate(others):
        lower(r+i,nu_i if z==ell_i else 1);upper(r+i,nu_i)
    for i in range(m,n):lower(r+i,1)
    if n==0:
        for j in range(r):upper(j,1)
        return A,B,v
    for j in range(max(0,r-n)):upper(j,1)
    ds=[None]*max(0,n-r)+list(range(max(0,r-n),r))
    ck(len(ds)==n)
    for k in range(1,n+1):
        # D_k = sum x_j over this prefix plus the unit entries, require smallest k locals >= D_k
        fixed=sum(j is None for j in ds[:k]);ids=[j for j in ds[:k] if j is not None]
        if compact:
            t=r+n+k-1
            for i in range(n):
                u=r+2*n+(k-1)*n+i
                le({t:1,r+i:-1,u:-1},0)
            row={t:-k,**{r+2*n+(k-1)*n+i:1 for i in range(n)},**{j:1 for j in ids}}
            le(row,-fixed)
        else:
            for S in combinations(range(n),k):
                le({**{r+i:-1 for i in S},**{j:1 for j in ids}},-fixed)
    for i in range(n):
        row={r+j:(1 if i==j else -1) for j in range(n)}
        for j in ds:
            if j is not None:row[j]=row.get(j,0)+1
        if ds[-1] is not None:row[ds[-1]]-=2
        fixed=sum(j is None for j in ds)
        le(row,2*int(ds[-1] is None)-fixed)
    return A,B,v
def feasible(lp):
    from scipy.optimize import linprog as propose
    from fractions import Fraction
    import numpy as np
    A,b,n=lp
    if n==0:return all(x>=0 for x in b)
    def solve(A,b,n):
        res=propose(np.zeros(n),A_ub=np.array(A,dtype=float),b_ub=np.array(b,dtype=float),bounds=(0,None),method='highs')
        if not res.success:return res.status,None
        for D in [10**3,10**5,10**7,10**9]:
            x=[F(Fraction(float(t)).limit_denominator(D)) for t in res.x]
            if all(y>=0 for y in x) and all(dot(a,x)<=q for a,q in zip(A,b)):return 0,x
        raise AssertionError("no exact rational recovery")
    status,x=solve(A,b,n)
    if x is not None:
        ck(all(y>=0 for y in x));ck(all(dot(a,x)<=q for a,q in zip(A,b)))
        return True
    ck(status==2)
    AT=[[-a[j] for a in A] for j in range(n)]
    _,y=solve(AT+[b],[0]*n+[-1],len(b))
    ck(y is not None);ck(all(u>=0 for u in y));ck(dot(y,b)<=-1)
    ck(all(dot([-a[j] for a in A],y)<=0 for j in range(n)))
    return False
def rank(nu,ell,others,L):
    M=len(nu)+len(others)
    for N in range(M+L,2*M+L+1):
        for z in range(L,N-M+1):
            lp=make_lp(nu,ell,others,L,N,z,True)
            ok=feasible(lp)
            # Independent exponential prefix formulation.
            ck(ok==feasible(make_lp(nu,ell,others,L,N,z,False)))
            if ok:return N,z
    raise AssertionError("trivial upper bound violated")
# Exact examples, including rank-two radical absorption vs two additional modes.
for nu,ell,others,L,want in [
 ([F(3),F(4)],0,[(F(1),2),(F(1),2)],2,6),
 ([F(3),F(4)],2,[(F(1),2),(F(1),2)],2,8),
 ([F(4),F(4)],0,[(F(2),0),(F(6),0)],0,5),
 ([F(41,9),F(41,9)],0,[(F(1)+F(32,9)*F(9,25),0),(F(41,9),0)],0,5),
 ([F(3),F(4)],1,[(F(1),2),(F(1),2)],2,7),
 ([F(2)],1,[(F(2),1)],1,3),
 ([F(4)],1,[(F(2),1)],1,4),
 ([F(4)],0,[(F(2),1)],1,3),
 ([F(2),F(3),F(4)],0,[],0,6),
]:
    actual,z=rank(nu,ell,others,L);ck(actual==want)
    print('case',nu,ell,others,L,'rank',actual,'z',z,flush=True)
rng=Random(20261231)
# direct comparison to previous single-mode closed formula, unequal radical dimensions.
for _ in range(18):
    m=rng.randint(1,3);xs=[F(rng.randint(1,6)) for _ in range(m+1)]
    es=[rng.randint(0,2) for _ in xs];L=max(es+[rng.randint(0,2)])
    b=[x-1 for x in xs]
    expected=len(xs)+L+int(any(es[j]==L and 2*b[j]>sum(b) for j in range(len(xs))))
    val,_=rank(xs[:1],es[0],list(zip(xs[1:],es[1:])),L);ck(val==expected)
# Closed no-radical ancillary criterion, independent from interval/downdate LP.
def closed(nu,others):
    r=len(nu);m=len(others);b=sorted(x-1 for x in others)
    a=sorted(x-1 for x in nu if x>1);q=len(a)
    B=[sum(b[:j]) for j in range(m+1)]
    R=2*max(a,default=0)-sum(a)
    for h in range(r+m+1):
        n=m+h
        if n<q:continue
        d=[F(0)]*(n-q)+a
        D=[sum(d[:j]) for j in range(n+1)]
        if any(B[j]<D[j] for j in range(m+1)):continue
        if h==0:
            ok=2*max(b,default=0)-B[m]<=R
        elif h==1:
            lo=max([F(0),2*max(b,default=0)-B[m]-R]+[D[j]-B[j-1] for j in range(1,n+1)])
            ok=lo<=B[m]+R
        else:ok=True
        if ok:return r+m+h
    raise AssertionError()
for _ in range(24):
    r=rng.randint(1,3);m=rng.randint(0,3)
    ns=sorted(F(rng.randint(1,6)) for _ in range(r));cs=[F(rng.randint(1,6)) for _ in range(m)]
    k=closed(ns,cs);v,_=rank(ns,0,[(c,0) for c in cs],0);ck(v==k)

# rank-one secular-residue downdate tests; independent exact characteristic polynomials.
from sympy import Symbol, prod
u=Symbol('u')
for _ in range(30):
    n=rng.randint(1,4)
    a=sorted(rng.sample(range(3,15),n))
    b=[F(rng.randint((a[j-1] if j else 1)*2,a[j]*2),2) for j in range(n)]
    # positive ordinary eigenvalues beta, all interlaced by generation.
    D=diag(*a)
    v=Matrix([sqrt(prod(F(ai)-bj for bj in b)/prod(F(ai)-aj for aj in a if aj!=ai)) for ai in a])
    H=D-v*v.T
    ck(H.charpoly(u).as_expr().expand()==prod(u-bj for bj in b).expand())
# Exact symplectic rank-one downdates with rational target spectra.
for _ in range(15):
    n=rng.randint(1,4);nu=sorted(F(q) for q in rng.sample(range(2,9),n))
    target=[F(rng.randint(int(nu[j-1])*2 if j else 2,int(nu[j])*2),2) for j in range(n)]
    a=[q*q for q in nu];b=[q*q for q in target]
    v=Matrix([sqrt(prod(F(ai)-bj for bj in b)/prod(F(ai)-aj for aj in a if aj!=ai)) for ai in a])
    Q=diag(*nu)-diag(*[1/sqrt(q) for q in nu])*v*v.T*diag(*[1/sqrt(q) for q in nu])
    D=diag(*nu);R=diag(Q,D);J=Matrix.vstack(Matrix.hstack(zeros(n),eye(n)),Matrix.hstack(-eye(n),zeros(n)))
    K=(diag(*nu)-Q).applyfunc(simplify);ck(K.rank()<=1)
    S=-R*J*R*J;ck(S.charpoly(u).as_expr().expand()==prod((u-bj)**2 for bj in b).expand())
# Explicit radical absorption with nu=(3,4), two pure single modes, common L=2.
N=6
e=eye(N)
cols=[]
for j,nu in enumerate([F(3),F(4)]):
    cols.extend([e[:,j]/sqrt(nu)+sqrt(nu-1/nu)*e[:,4+j],I*sqrt(nu)*e[:,j]])
for j in [2,3]:
    cols.extend([e[:,j],I*e[:,j],e[:,4],e[:,5]])
S=Matrix.hstack(*cols);G=(S.conjugate().T*S).applyfunc(simplify)
J2=Matrix([[0,1],[-1,0]])
ck(S.rank()==6);ck(G[:4,:4]==diag(F(3)*eye(2)+I*J2,F(4)*eye(2)+I*J2))
for ids in [list(range(4,8)),list(range(8,12))]:
    ck(G.extract(ids,ids)==diag(eye(2)+I*J2,eye(2)))
for a,b in [(range(4),range(4,12)),(range(4,8),range(8,12))]:ck(all(simplify(x-x.conjugate())==0 for x in G.extract(a,b)))
# Explicit independent pure covariance with two squeezed pairs and passive mixing of one partner into aux.
J=diag(*[J2]*5);S=eye(10);c=F(5,3);t=F(4,3);Z=diag(1,-1)
for a,b in [(0,2),(1,3)]:
    S[2*a:2*a+2,2*a:2*a+2]=c*eye(2);S[2*b:2*b+2,2*b:2*b+2]=c*eye(2)
    S[2*a:2*a+2,2*b:2*b+2]=t*Z;S[2*b:2*b+2,2*a:2*a+2]=t*Z
U=eye(10);U[4:6,4:6]=F(3,5)*eye(2);U[8:10,8:10]=F(3,5)*eye(2);U[4:6,8:10]=F(4,5)*eye(2);U[8:10,4:6]=-F(4,5)*eye(2)
T=U*S;R=T*T.T;ck(T.T*J*T==J);ck(R*J*R==J)
nu=F(41,9);ck(R[:4,:4]==nu*eye(4));ck(R[4:6,4:6]==(1+(nu-1)*F(9,25))*eye(2));ck(R[6:8,6:8]==nu*eye(2));ck((R[:8,:8]+I*J[:8,:8]).rank()==5)
print('exact assertions',checks)
