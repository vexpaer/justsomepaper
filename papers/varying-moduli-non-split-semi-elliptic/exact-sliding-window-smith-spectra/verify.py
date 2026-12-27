#!/usr/bin/env python3
"""Exact finite Smith spectra via integral similarity and scalar-square inverse."""
from collections import Counter
from itertools import product
from math import prod,comb
from sympy import Matrix,eye,zeros,kronecker_product,ZZ
from sympy.matrices.normalforms import smith_normal_form
import numpy as np
from scipy.sparse import csr_matrix,kron,bmat,eye as seye
from pathlib import Path
counts=Counter()

def val(x,p):
    assert x
    v=0
    while x%p==0:x//=p;v+=1
    return v

def padic(A,p,E):
    """Elimination over Z/p^(E+1), least valuation pivot, no floating arithmetic."""
    mod=p**(E+1); a=[[int(x)%mod for x in row] for row in A.tolist()] if hasattr(A,'tolist') else [[x%mod for x in row]for row in A]
    n=len(a); out=[]
    for k in range(n):
        v,i,j=min((val(a[i][j],p) if a[i][j] else E+1,i,j)for i in range(k,n)for j in range(k,n))
        assert v<=E
        out.append(v);a[k],a[i]=a[i],a[k]
        for row in a:row[k],row[j]=row[j],row[k]
        q=p**v;u=pow(a[k][k]//q,-1,mod)
        a[k]=[x*u%mod for x in a[k]]
        assert a[k][k]==q
        for i in range(k+1,n):
            assert a[i][k]%q==0
            t=a[i][k]//q
            for j in range(k,n):a[i][j]=(a[i][j]-t*a[k][j])%mod
            assert a[i][k]==0
    counts['local_pivots']+=n
    return Counter(out)

def window(C,b,m):
    a=C[0].rows;N=a**m;I=eye(N); M=eye(b*N)
    r=b-m
    for j in range(m):
        X=kronecker_product(*(C[j] if i==j else eye(a) for i in range(m))) if m>1 else C[0]
        T=zeros(b)
        for i in range(j,j+r):T[i,i+1]=1
        M=M*(kronecker_product(eye(b),X)+kronecker_product(T,I))
    return M

def small(p,a,e,b,m):
    C=[Matrix([[0,p**z],[p**(a-z),0]]) for z in e]
    return window(C,b,m)

def coeff(p,d):
    a=[1]
    for _ in range(d):
        b=[0]*(len(a)+p-1)
        for i,x in enumerate(a):
            for j in range(p):b[i+j]+=x
        a=b
    return a

def base(p,d):
    c=coeff(p,d)
    return Counter({d-1-s:c[(p-1)*s] for s in range(1,d)})

def spectrum(p,a,mu,b,m):
    E=a*(m+(b-m)//2);hist=Counter()
    for e in product(sorted(mu),repeat=m):
        A=small(p,a,e,b,m)
        h=padic(np.array(A.tolist(),dtype=object),p,E)
        for j,v in h.items():hist[j]+=v*prod(mu[z] for z in e)
        counts['small_blocks']+=1
    D=2*sum(mu.values());N=D**m
    t=mu[0]+mu[a]
    assert sum(hist.values())==b*N and hist[0]==(b-m)*N
    assert sum(j*v for j,v in hist.items())==b*m*N*a//2
    assert max(hist)==E
    top=m*t**m if (b-m)%2==0 else m*D*t**(m-1)
    assert hist[E]==top,(p,a,b,m,hist[E],top)
    # Closed formula: each of m residual blocks is L X_i^r.
    single=Counter({j:2*v for j,v in mu.items()});w=Counter({0:1})
    r=b-m;h=m-(r%2)
    for _ in range(h):
        nxt=Counter()
        for j,u in w.items():
            for k,v in single.items():nxt[j+k]+=u*v
        w=nxt
    expect=Counter({0:r*N})
    for j,v in w.items():expect[j+((r+1)//2)*a]+=m*v*(D if r%2 else 1)
    assert hist==expect,(p,a,b,m,hist,expect)
    assert all(hist[j]==hist[b*a-j] for j in hist if j>0)
    counts['closed_spectrum_checks']+=1
    return hist

# Exhaustive inverse path enumeration independent of matrix multiplication.
# Reverse factor order; each path advances k in [j,j+r], or stays.
for b in range(2,15):
    for m in range(1,b):
        r=b-m;t=r//2;D=m+t
        for i in range(b):
            states={(i,(0,)*m):1}
            for j in reversed(range(m)):
                nxt=Counter()
                for (pos,ks),v in states.items():
                    hi=j+r-pos if j<=pos<=j+r else 0
                    for k in range(hi+1):
                        z=list(ks);z[j]=k;nxt[(pos+k,tuple(z))]+=v
                states=nxt
            got=Counter()
            for (pos,ks),v in states.items():
                K=sum(ks);den=m+sum(k//2 for k in ks)
                assert K<=r and den<=D
                if den==D:got[(pos,tuple(k%2 for k in ks))]+=v*(-1)**K
                counts['inverse_paths']+=1
            exp=Counter()
            if not r%2:
                if i<m:exp[(i+r,(0,)*m)]=1
            else:
                if i<=m:exp[(i+r-1,(0,)*m)]=1 if i in (0,m) else t+1
                if i<m:exp[(i+r,tuple(int(j==i)for j in range(m)))]=-1
            assert got==exp,(b,m,i,got,exp)
            counts['inverse_block_rows']+=1
# Full physical signed scalar-square examples: independent ordinary integer Smith.
H=Matrix([[1,1],[1,-1]])
C=zeros(4);C[:2,2:]=H;C[2:,:2]=H
assert C*C==2*eye(4)
for b,m in [(2,1),(3,1),(4,1),(3,2),(4,2),(5,2),(6,2)]:
    M=window([C]*m,b,m);assert set(M)<={-1,0,1}
    S=smith_normal_form(M,domain=ZZ);h=Counter(val(abs(int(S[i,i])),2)for i in range(S.rows))
    g=spectrum(2,1,Counter({0:1,1:1}),b,m);assert h==g
    counts['full_integer_smith']+=1
    # Independent inverse by exact rational matrix inversion.
    E=m+(b-m)//2;J=M.inv()*2**E
    assert all(x.q==1 for x in J)
    assert max(h)==E and any(int(x)%2 for x in J)
    counts['full_inverse_entries']+=J.rows*J.cols
# Projective designs: verify known scalar square + full local Smith for two low-dimensional B.
def design(p,d):
    pts=[(0,)*j+(1,)+w for j in range(d)for w in product(range(p),repeat=d-j-1)]
    k=len(pts)-1;A=Matrix([[int(sum(x*y for x,y in zip(u,v))%p==0)for v in pts]for u in pts])
    B=Matrix(k,k,lambda i,j:A[i,j]-A[i,k]);assert B*B==p**(d-2)*eye(k)
    S=smith_normal_form(B,domain=ZZ)
    assert Counter(val(abs(int(S[i,i])),p)for i in range(k))==base(p,d)
    counts['design_entries']+=k*k
    return B
design(2,3);design(3,3);design(2,4)
# Exact large spectra without constructing huge tensor matrices.
for p,d,b,m in [(2,3,3,2),(2,4,4,3),(3,4,5,3),(2,8,4,3),(2,4,7,3),(2,4,8,3),(2,4,9,3),(3,3,7,2)]:
    h=spectrum(p,d-2,base(p,d),b,m)
    print('SPECTRUM',p,d,b,m,'size',sum(h.values()),'hist',dict(sorted(h.items())),flush=True)
print('PASS',dict(counts),flush=True)
