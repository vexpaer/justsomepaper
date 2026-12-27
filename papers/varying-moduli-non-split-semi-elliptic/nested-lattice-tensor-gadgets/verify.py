from itertools import product,combinations
from collections import Counter
from fractions import Fraction as F
from math import prod
from random import Random
import numpy as np
from sympy import Matrix,ZZ
from sympy.matrices.normalforms import smith_normal_form
def loc(id,p):
    P=p*p;D,u=divmod(id,P);return (D%p+p*(u%p),D//p+p*(u//p))
def crt(x,y,P,Q):return (x+P*((y-x)*pow(P,-1,Q)%Q))%(P*Q)

def valuation(n,p):
    e=0
    while n%p==0:n//=p;e+=1
    return p**e

def local_profile(C,p):
    R=Counter()
    for n,c in C.items():R[valuation(n,p)]+=c
    return R

def expected_snf(C,primes):
    lists=[]
    for p in primes:
        a=local_profile(C,p);lists.append([x for x,c in sorted(a.items()) for _ in range(c)])
    return Counter(prod(a) for a in zip(*lists))

def eliminate_sparse(rows,localvars,xvars,row):
    # Actual row operations via column incidence. All pivots must be literal units.
    cols={}
    for i,r in enumerate(rows):
        for k in r:cols.setdefault(k,set()).add(i)
    alive=set(range(len(rows)));pivots=0
    for k in localvars:
        j=next(i for i in cols[k] if abs(rows[i][k])==1)
        r=rows[j];c=r[k]
        for i in list(cols[k]-{j}):
            target=rows[i];m=target[k]*c
            for v,a in r.items():
                old=target.get(v,0);new=old-m*a
                if new:
                    target[v]=new
                    if not old:cols.setdefault(v,set()).add(i)
                else:
                    if old:cols[v].remove(i)
                    target.pop(v,None)
        for v in r:cols[v].remove(j)
        alive.remove(j);pivots+=1
    assert len(alive)==1
    r=rows[alive.pop()];got=[r.get(v,0) for v in xvars]
    assert got==row or got==[-a for a in row]
    assert set(r)<=set(xvars)
    return pivots


def replay(p,q,M,h=1,selected=None):
    P=p*p;Q=q*q;n=M.shape[0]
    assert n<=P and n*h<=Q and h<=P-1
    counts=Counter()
    for j in range(h):
        for s in (range(n) if selected is None else selected):
            F0=j*n+s;row=[int(x) for x in (M[s,:].toarray()[0] if hasattr(M[s,:], "toarray") else M[s,:])]
            rels=[];seen=set()
            localvars=[('L',i) for i in range(n)]+[('Y',i) for i in range(1,n)]
            xvars=[('X',i) for i in range(n)]
            for i,a in enumerate(row):
                for u,v in [(i,j if a==1 else P-1),((i+1)%n,j if a==-1 else P-1)]:
                    x=i*P+v;y=F0*Q+u
                    assert (x,y) not in seen;seen.add((x,y))
                    xx=loc(x,p);yy=loc(y,q);xy=tuple(crt(a,b,P,Q) for a,b in zip(xx,yy))
                    assert tuple(z%P for z in xy)==xx and tuple(z%Q for z in xy)==yy
                    D=xy[0]%p+p*(xy[1]%p);F1=xy[0]%q+q*(xy[1]%q)
                    assert D==i and F1==F0
                    z={('L',D):-1}
                    if u:z[('Y',u)]=1
                    if v==j:z[('X',D)]=1
                    rels.append(z);counts['points']+=1
            counts['pivots']+=eliminate_sparse(rels,localvars,xvars,row);counts['rows']+=1
    assert counts['points']==counts['pivots']+counts['rows']
    return counts


def cycle(n):
    A=np.eye(n,dtype=np.int64)
    for i in range(n-1):A[i,i+1]=1
    A[-1,0]=-1
    return A

def dense(n):
    A=np.ones((n,n),dtype=np.int64)
    for i in range(1,n):A[i,i]=-1
    return A

def block(n,groups,f):
    A=np.zeros((n,n),dtype=np.int64)
    for I in groups:A[np.ix_(I,I)]=f(len(I))
    return A

def base(m):
    n=2**m;X=[];Y=[]
    for i in range(m):
        G=[list(range(r,n,2**i))for r in range(2**i)]
        X.append(block(n,G,cycle));Y.append(block(n,G,dense))
    return X,Y

def snf(M):
    T=smith_normal_form(Matrix(M.tolist()),domain=ZZ)
    return Counter(abs(int(T[i,i])) for i in range(T.rows))

def construct(m,t,full=True):
    X,Y=base(m);d=len(X[0]);D=d**t;mod=2**t
    for i in range(m):
        X0=X[i];Y0=Y[i]
        for j in range(t-1):X[i]=np.kron(X[i],X0);Y[i]=np.kron(Y[i],Y0)
    assert all(abs(A).max()<=1 for A in X+Y)
    M=np.zeros(((m+1)*D,(m+1)*D),dtype=np.int64)
    M[:D,:D]=np.eye(D,dtype=np.int64);products=0
    for i in range(m):
        M[(i+1)*D:(i+2)*D,:D]=X[i];M[:D,(i+1)*D:(i+2)*D]=Y[i]
        for j in range(m):
            P=X[i]@Y[j];products+=D*D
            if i<j:
                assert abs(P).max()<=1
                M[(i+1)*D:(i+2)*D,(j+1)*D:(j+2)*D]=P
            else:assert np.all(P%mod==0)
            if i==j and full:assert abs(Matrix((P//mod).tolist()).det())==1
    assert abs(M).max()<=1
    S=M[D:,D:]-M[D:,:D]@M[:D,D:]
    assert np.all(S%mod==0)
    if full:assert snf(M)==Counter({1:D,mod:m*D})
    for i in range(m):
        for j in range(i+1,m):
            assert not np.any(S[i*D:(i+1)*D,j*D:(j+1)*D])
    print('gadget',m,t,'dimension',len(M),'unit',D,'nonunit',m*D,'scale modulus',mod,'product entries',products,'full Smith',full,flush=True)
    return M
M=construct(2,1);N=construct(2,2);construct(2,3,False);construct(3,1);construct(4,1);construct(5,1)
print('CRT base',replay(5,7,M),flush=True)
print('CRT tensor sample',replay(7,11,N,selected=[0,1,15,16,31,32,47]),flush=True)

# Exact determinant-valuation profiles of local factors and lattice budget.
checks=0
for m in range(2,7):
    X,Y=base(m);d=len(X[0])
    D=lambda A:abs(int(Matrix(A.tolist()).det()))
    val=lambda A:D(A).bit_length()-1
    lhs=d
    rhs=(d-val(Y[0]))+(d-val(X[-1]))
    for i in range(m-1):rhs+=d-val(X[i]@Y[i+1])
    assert lhs==rhs
    for i in range(m):
        assert D(X[i])*D(Y[i])==2**d
        checks+=1
print('length identity exact endpoint and adjacent checks',checks,flush=True)

# All small exponent-chain cases for s=2 and rank-budget cases for s=3.
for m in range(2,12):
    for d in range(1,9):
        if d<=8:
            k=0
            while 3**k<2*d+1:k+=1
            assert d<(m+1)*k
for d in (1,2,3):
    for m in range(2,12):
        # entropy determinant upper encoded with integer powers.
        if 2**(2*m)>d**(m+1):continue
        assert d==3
        exponents=[e for e in range(d+1)if (2**e)**2<=d**d and (2**(d-e))**2<=d**d]
        seq=[x for x in combinations(exponents,m)]
        if seq:assert seq==[(1,2)]
print('small two/three modulus checks PASS',flush=True)
