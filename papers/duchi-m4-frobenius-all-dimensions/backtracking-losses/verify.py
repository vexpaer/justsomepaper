from fractions import Fraction as F
from math import prod
from itertools import permutations

def xs(N,m):
    X=[F(1)]
    for k in range(2,m):
        X.append(1-X[-1]/(N-k+1))
    return X

def criterion(n,m,kappa):
    return (1-F(kappa,n))**(m-1)*prod(xs(F(n),m)) <= prod(F(n-j,n) for j in range(1,m))

count=0
# Exact optimization multipliers and feasible maximizing vector.
for n in range(2,70):
    for m in range(2,n+1):
        for N in (F(n),F(2*n+1,2),F(3*n)):
            x=xs(N,m)
            assert all(F(1,2)<=z<=1 for z in x)
            lam=[F(0)]*len(x)
            lam[-1]=1/x[-1]
            for i in range(len(x)-2,-1,-1):
                lam[i]=1/x[i]-lam[i+1]/(N-i-1)
            assert all(z>=0 for z in lam)
            if m>=3:
                assert prod(x)<= (N-2)*(N-m+2)/(N-1)**2
            count+=1

# Exact finite checks supplement the analytic large-n cutoffs.
for n in range(7,19): assert criterion(n,5,2)
for n in range(5,7): assert criterion(n,5,3)
for n in range(6,12): assert criterion(n,6,3)
# m=2h+1 cutoff and exact boundary checks, not claims of necessity.
for h in range(2,23):
    m=2*h+1
    # ceil( sum_{j=1}^{2h} j^2 / (2(h-1)) )
    B=m-1+(sum(j*j for j in range(1,m))+2*(h-1)-1)//(2*(h-1))
    for n in (B,B+1,2*B):
        assert criterion(n,m,h)
print("Exact ratio/multiplier and finite threshold checks:",count)

def eye(d):
    return tuple(tuple(int(i==j) for j in range(d)) for i in range(d))
def mul(A,B):
    d=len(A)
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(d)) for j in range(d)) for i in range(d))
def add(A,B):
    return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def scale(a,A):
    return tuple(tuple(a*x for x in row) for row in A)
def frob(A): return sum(x*x for row in A for x in row)
def tr(A): return sum(A[i][i] for i in range(len(A)))
def proj_basis(d,c,s,den,D):
    vecs=[(c,s)+((0,)*(d-2)),(-s,c)+((0,)*(d-2))]
    P=[tuple(tuple(D*u*v//(den*den) for v in x) for u in x) for x in vecs]
    for k in range(2,d):
        P.append(tuple(tuple(D*int(i==j==k) for j in range(d)) for i in range(d)))
    assert sum(tr(Q) for Q in P)==d*D
    for X in P: assert mul(X,X)==scale(D,X)
    return P

D=25*169
cases=[]
# Two distinct orthogonal bases, some projectors rank 2; arbitrary PSD shifts.
for d in (2,3):
    I=eye(d)
    for mode in (0,1):  # rank one, complement (in d=3 rank two)
        for params in (((0,1),(0,1)),((0,1),(0,2)),((1,2),(2,1)),((1,1),(0,2))):
            A=[]; gam=[]; bet=[]
            for (c,s,den),(a,b) in zip(((3,4,5),(5,12,13)),params):
                for Q in proj_basis(d,c,s,den,D):
                    if mode: Q=add(scale(D,I),scale(-1,Q))
                    A.append(add(scale(a*D,I),scale(b,Q)))
                    gam.append((a if a else b)**2*D**2)
                    bet.append((a+b)**2*D**2)
            cases.append((A,min(gam),sum(bet)))
            # perturb one term to get a non-tight family, keep certified spectra
            AA=A[:-1]+[scale(2,A[-1])]
            cases.append((AA,min(gam[:-1]+[4*gam[-1]]),sum(bet[:-1])+4*bet[-1]))
controls=0; words=0
for A,gamma,B in cases:
    n=len(A);d=len(A[0]);m=min(n,6)
    G=scale(0,eye(d))
    for X in A: G=add(G,mul(X,X))
    R=max(G[i][i]+sum(abs(G[i][j]) for j in range(d) if j!=i) for i in range(d))
    mu=max(0,min(G[i][i]-sum(abs(G[i][j]) for j in range(d) if j!=i) for i in range(d)))
    L=R-gamma
    S=[0]*(m+1)
    def visit(W,mask,k):
        global words
        if k:
            S[k]+=frob(W);words+=1
        if k<m:
            for j in range(n):
                if not (mask>>j)&1:visit(mul(W,A[j]),mask|(1<<j),k+1)
    visit(eye(d),0,0)
    assert S[1]==tr(G)
    M=eye(d)
    for k in range(1,m+1):
        T=scale(0,M)
        for X in A:T=add(T,mul(mul(X,M),X))
        M=T
        if k>=2:
            assert S[k]<=L*S[k-1]
            if mu>0:assert tr(M)>=S[1]*mu**(k-1)
        if k>=3:
            assert (B-(k-2)*gamma)*S[k-2]*S[k] <= (B-(k-2)*gamma)*L*S[k-2]*S[k-1]-gamma*S[k-1]**2
        if k>=2:
            bound=S[1]*L**(k-1)*prod(xs(F(B,gamma),k))
            assert S[k]<=bound
        controls+=1
print("Exact noncommuting PSD tuple tests:",len(cases),", distinct words:",words,", order controls:",controls)
