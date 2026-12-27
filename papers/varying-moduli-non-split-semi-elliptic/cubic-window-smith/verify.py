"""Exact verification of cubic sliding-window Smith decomposition."""
from itertools import product, combinations
from collections import Counter
from math import prod
import random
import sympy as sp
from sympy.matrices.normalforms import smith_normal_form
from sympy.polys.domains import ZZ
random.seed(20261227)
C=Counter()
def vp(x,p):
    x=sp.Rational(x); assert x
    def v(n):
        n=abs(int(n)); k=0
        while n%p==0:n//=p;k+=1
        return k
    return v(x.p)-v(x.q)
def primes(Xs):
    return sorted(set().union(*(set(sp.factorint(abs(int(x)))) for X in Xs for x in X if x)))
def snf(A):
    S=smith_normal_form(A,domain=ZZ)
    return [abs(int(S[i,i])) for i in range(min(S.shape))]
def local(A,p):
    # direct Gaussian Smith elimination over Z/p^M, with determinant valuation as safe precision
    n=A.rows; A=[[int(A[i,j]) for j in range(n)] for i in range(n)]
    det=1
    # exact pivots using rational p-local arithmetic, independent of gauge and DP
    A=[[sp.Rational(x) for x in row] for row in A];ans=[]
    for k in range(n):
        v,i,j=min((vp(A[i][j],p),i,j) for i in range(k,n) for j in range(k,n) if A[i][j])
        assert v>=0
        ans.append(v);A[k],A[i]=A[i],A[k]
        for row in A:row[k],row[j]=row[j],row[k]
        x=A[k][k]
        for i in range(k+1,n):
            if A[i][k]:
                t=A[i][k]/x;assert vp(t,p)>=0
                A[i][k]=0
                for j in range(k+1,n):A[i][j]-=t*A[k][j]
        C['local pivots']+=1
    assert ans==sorted(ans)
    return ans
def shift(k,s):
    X=sp.zeros(k); 
    for i in range(k):X[(i+1)%k,i]=s if i==k-1 else 1
    return X
def tensor_axes(ks,ss):
    return [sp.kronecker_product(*[shift(k,s) if j==i else sp.eye(k) for j,(k,s) in enumerate(zip(ks,ss))]) if len(ks)>1 else shift(ks[0],ss[0]) for i in range(len(ks))]
def diagblocks(B):return sp.diag(*B)
def monomial_col(A,z):
    a=[(i,A[i,z]) for i in range(A.rows) if A[i,z]]
    assert len(a)==1;return a[0]
def dp(a,b):
    # suffix/prefix min: dp[h][i] best cost using h disjoint intervals in [0,i)
    m=len(a); old=[0]*(m+1);res=[0]
    for h in range(1,m+1):
        new=[None]*(m+1);best=None
        for i in range(m):
            if old[i] is not None:
                x=old[i]-b[i];best=x if best is None else min(best,x)
            x=None if best is None else a[i]+best
            y=new[i]
            new[i+1]=y if x is None else x if y is None else min(x,y)
        res.append(new[m]);old=new
    return [res[i+1]-res[i] for i in range(m)]
def scalar_matrix(rho,sigma):
    m=len(rho);return sp.Matrix(m,m,lambda i,j:rho[i]/sigma[j] if i>=j else 0)
def verify_dp(rho,sigma,p,brute=False):
    a=[vp(x,p) for x in rho];b=[vp(x,p) for x in sigma];v=dp(a,b);m=len(a)
    assert v==sorted(v) and min(v)>=0
    d=[a[i]-b[i] for i in range(m)]
    crit=all(a[i]-b[j]>=min(d[j:i+1]) for i in range(m) for j in range(i+1))
    assert crit==(v==sorted(d));C['interval criteria']+=1
    S=scalar_matrix(rho,sigma)
    if brute:
        for h in range(1,m+1):
            z=[]
            for I in combinations(range(m),h):
                for J in combinations(range(m),h):
                    x=S.extract(I,J).det()
                    inter=all(J[l]<=I[l] and (l==h-1 or I[l]<J[l+1]) for l in range(h))
                    assert bool(x)==inter
                    if x:z.append(vp(x,p))
                    C['minor tests']+=1
            assert min(z)==sum(v[:h])
    assert v==[vp(x,p) for x in snf(S)];C['scalar Smith']+=1
    return v,crit
def core(X,B,Y,do_big=False,brute=False):
    m=len(X);N=X[0].rows;D=diagblocks(X)
    A=sp.zeros(m*N);Ai=sp.zeros(m*N)
    for i in range(m):
        A[i*N:(i+1)*N,i*N:(i+1)*N]=-X[i].inv()
        Ai[i*N:(i+1)*N,i*N:(i+1)*N]=-X[i]
        if i:A[i*N:(i+1)*N,(i-1)*N:i*N]=B[i-1]
        for j in range(i):
            T=X[i]
            for h in range(i,j,-1):T=T*B[h-1]*X[h-1]
            Ai[i*N:(i+1)*N,j*N:(j+1)*N]=-T
    assert A*Ai==sp.eye(m*N)
    YY=diagblocks([Y]*m)
    # independent direct inverse cube and row/column operations
    Cmat=-YY*D*Ai*D
    L=-Ai*D.inv();R=-D.inv()*Ai
    assert (YY*Ai**3)==-L*Cmat*R
    assert abs(L.det())==abs(R.det())==1
    G=[];prefix=sp.eye(N);bp=sp.eye(N)
    for i in range(m):
        if i:bp=B[i-1]*bp
        G.append(X[i].inv()*prefix*bp)
        prefix=prefix*X[i]
    all_rho=[];all_sigma=[];row=[];col=[]
    for z in range(N):
        rho=[];sigma=[]
        for i in range(m):
            q,w=monomial_col(G[i],z)
            t,u=monomial_col(Y*X[i]**3*G[i],z)
            rho.append(u);sigma.append(w);row.append(i*N+t);col.append(i*N+q)
        all_rho.append(rho);all_sigma.append(sigma)
    assert len(set(row))==len(set(col))==m*N
    blocks=[scalar_matrix(r,s) for r,s in zip(all_rho,all_sigma)]
    assert Cmat.extract(row,col)==diagblocks(blocks)
    C['gauge cases']+=1;C['gauge entries']+=(m*N)**2
    P=primes(X+B+[Y])
    for p in P:
        out=[];criteria=[]
        for r,s in zip(all_rho,all_sigma):
            v,crit=verify_dp(r,s,p,brute and N<=12)
            out+=v;criteria.append(crit)
        out.sort()
        diag=sorted(vp(x,p) for i in range(m) for x in snf(Y*X[i]**3))
        # strict deficit cannot cancel under a direct-sum union:
        assert all(criteria)==(diag==out)
        if do_big:
            assert out==local(YY*Ai**3,p)
            C['full modular cubes']+=1
        if m*N<=120:
            assert out==[vp(x,p) for x in snf(YY*Ai**3)]
            C['full integer cubes']+=1
    return blocks
def window(ks,ss,alpha=None):
    X=tensor_axes(ks,ss);N=X[0].rows;m=len(X);I=sp.eye(N)
    L=sp.eye(N)
    for x in X:L=L*x
    B=[I]*(m-1);blocks=core(X,B,L,do_big=(N*m<=70),brute=True)
    dim=(m+3)*N;M=sp.eye(dim)
    for j,x in enumerate(X):
        F=sp.Matrix(sp.kronecker_product(sp.eye(m+3),x))
        for i in range(j,j+3):F[i*N:(i+1)*N,(i+1)*N:(i+2)*N]=I
        M=M*F
    # compare actual full window Smith to direct sum of small-block primary factors, not just determinant.
    v_actual=snf(M)
    for p in primes(X):
        full=sorted([0]*(3*N)+[vp(t,p) for S in blocks for t in snf(S)])
        assert full==[vp(t,p) for t in v_actual];C['full window spectra']+=1
    C['actual windows']+=1
    if ks==(4,4) and ss==(2,2):print('Counterexample 80x80:',dict(Counter(v_actual)),flush=True)
    if max(ks)<=3:
        for p in primes(X):
            assert [vp(t,p) for t in v_actual]==sorted([0]*(3*N)+[vp(t,p) for i in range(m) for t in snf(L*X[i]**3)])
        C['degree <=3 windows']+=1
# Small independent companion axes, arbitrary signs, powers and multipliers.
for ks in [(2,2),(2,3),(3,2),(3,3),(2,4),(4,2),(3,4),(4,3),(4,4),(5,5),(2,2,2),(2,3,2),(3,3,3),(2,2,2,2)]:
    for t in range(2):
        ss=tuple(random.choice([2,-2,3,-3,4,6,9,-12]) for _ in ks)
        X=tensor_axes(ks,ss);N=X[0].rows
        al=tuple(random.randrange(0,2*k) for k in ks);Y=sp.eye(N)
        for x,a in zip(X,al):Y=Y*x**a
        core(X,[sp.eye(N)]*(len(X)-1),Y,do_big=N*len(X)<=50,brute=True)
        # universal residue theorem
        Y=sp.eye(N)
        for x,k in zip(X,ks):Y=Y*x**random.choice([k-2,k-1])
        S=core(X,[sp.eye(N)]*(len(X)-1),Y)
        for p in primes(X):
            assert sorted(vp(t,p) for s in S for t in snf(s))==sorted(vp(t,p) for x in X for t in snf(Y*x**3))
            C['residue theorem spectra']+=1
    if prod(ks)*(len(ks)+3)<=180:window(ks,tuple(random.choice([2,-3,4,6]) for _ in ks))
window((4,4),(2,2));window((2,4),(2,4));window((4,3),(4,2));window((3,3),(2,4))
# Shared graded axes, and genuinely noncommuting bidiagonal operators.
def perm_matrix(perm,weights):
    n=len(perm);A=sp.zeros(n)
    for j,i in enumerate(perm):A[i,j]=weights[j]
    return A
for t in range(9):
    k=random.choice([2,3]);U=shift(k,random.choice([2,-3,6]))
    X=[sp.kronecker_product(U**random.randrange(1,4),sp.eye(3))*random.choice([1,-1,2]) for _ in range(4)]
    # noncommuting monomial B's on second factor; independently random signs and weights
    B=[]
    for i in range(3):
        p=list(range(3));random.shuffle(p);T=perm_matrix(p,[random.choice([1,-1,2,3]) for _ in p])
        B.append(sp.kronecker_product(U**random.randrange(0,3),T))
    Y=sp.kronecker_product(U**random.randrange(0,3),sp.eye(3))
    core(X,B,Y,do_big=t<3,brute=True)
# independent combinatorial criterion and DP replay on arbitrary integer scalar interval arrays.
for _ in range(350):
    m=random.randint(2,9);b=[random.randrange(-3,7) for _ in range(m)]
    a=[max(b[:i+1])+random.randrange(7) for i in range(m)]
    rho=[sp.Rational(2)**x for x in a];sigma=[sp.Rational(2)**x for x in b]
    verify_dp(rho,sigma,2,brute=m<=5)

# Independent two-axis closed correction: use original indices, not gauge labels.
for k,l in product(range(2,10),repeat=2):
    for A,B in product(range(4),repeat=2):
        for alpha,beta in [(1,1),(0,0),(k-2,l-2),(k-1,l-1),(random.randrange(2*k),random.randrange(2*l))]:
            actual=[];diag=[];bad=[]
            for e,f in product(range(k),range(l)):
                c=A*((e+alpha+2)//k)+B*((f+beta+2)//l)
                d1=A*((e+alpha+3)//k)+B*((f+beta)//l)
                w=(e+2)%k;v=(f-1)%l
                d2=A*((w+alpha)//k)+B*((v+beta+3)//l)
                z=min(c,d1,d2);actual += [z,d1+d2-z];diag += [d1,d2]
                if z<min(d1,d2):bad.append((e,f))
            e0=(-alpha-3)%k
            t=(e0+2)//k
            delta=(beta+2)//l-beta//l
            expect=(A>B*delta and B>A*t)
            assert bad==([(e0,0)] if expect else [])
            assert expect==(sorted(actual)!=sorted(diag))
            if (alpha,beta)==(1,1):
                case=((k>=4 and l>=4 and min(A,B)>0) or
                      (k<=3<l and B>A>0) or (l<=3<k and A>B>0))
                assert expect==case
            C['two-axis closed corrections']+=1
# Independent integer formula for arbitrary many axes and admissible residues.
for _ in range(2400):
    m=random.randint(2,15);ks=[random.randint(2,12) for _ in range(m)]
    al=[random.choice([k-2,k-1])+k*random.randrange(4) for k in ks]
    z=[random.randrange(k) for k in ks];w=[random.randrange(7) for _ in ks]
    a=[];b=[]
    for i in range(m):
        g=[1 if l<i else -1 if l==i else 0 for l in range(m)]
        a.append(sum(w[l]*((z[l]+g[l]+al[l]+3*(l==i))//ks[l]) for l in range(m)))
        b.append(sum(w[l]*((z[l]+g[l])//ks[l]) for l in range(m)))
    assert all(a[i]+b[i]<=a[i+1]+b[i+1] for i in range(m-1))
    assert dp(a,b)==sorted(a[i]-b[i] for i in range(m))
    C['arbitrary-length residue checks']+=1
print('PASS',dict(C),flush=True)

