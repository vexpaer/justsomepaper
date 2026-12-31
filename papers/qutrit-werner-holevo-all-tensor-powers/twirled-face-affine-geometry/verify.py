from itertools import combinations
from math import comb
import numpy as np
P=1009
checks=0
def ck(x):
    global checks
    assert x
    checks+=1
def matches(v):
    if not v:
        yield ()
        return
    a=v[0]
    for j,b in enumerate(v[1:],1):
        for m in matches(v[1:j]+v[j+1:]):
            yield ((a,b),)+m
def rank(a):
    a=np.array(a,dtype=np.int64)%P
    rows,cols=a.shape
    r=0
    for c in range(cols):
        ii=np.flatnonzero(a[r:,c])
        if len(ii)==0:continue
        i=r+int(ii[0])
        if i!=r:a[[r,i]]=a[[i,r]]
        a[r,c:]=(a[r,c:]*pow(int(a[r,c]),-1,P))%P
        inds=np.flatnonzero(a[r+1:,c])+r+1
        if len(inds):
            a[inds,c:]=(a[inds,c:]-a[inds,c,None]*a[r,c:][None,:])%P
        r+=1
        if r==rows: break
    return r
def even_law(m,n):
    # weights scaled by 3^m
    out=np.zeros(2**n,dtype=np.int64)
    for s in range(2**n):
        z=1
        for i,j in m:
            a=(s>>i)&1;b=(s>>j)&1
            if a!=b:z=0;break
            z*=1 if a else 2
        out[s]=z
    return out
for n in range(2,11,2):
    M=list(matches(tuple(range(n))))
    ss=[sum(1<<i for i in s) for s in combinations(range(n),n//2) if 0 in s]
    A=[]; E=[]
    edges=list(combinations(range(n),2))
    for m in M:
        A.append([int(all(((s>>i)^(s>>j))&1 for i,j in m)) for s in ss])
        E.append([int(e in m) for e in edges])
    ck(rank(A)==comb(n,n//2)//2)
    ck(rank(np.column_stack([np.ones(len(M),dtype=np.int64),np.array(E)]))==1+(0 if n==2 else comb(n,2)-n))
    print('N',n,'vertices',len(M),'transversal span',len(ss),'edge affine dimension',0 if n==2 else comb(n,2)-n,flush=True)
    if n<=8:
        laws=np.array([even_law(m,n) for m in M])
        ck(rank(laws)==len(ss))
        odd=3*laws[:,:2**(n-1)]+6*laws[:,2**(n-1):] # 4 ell contraction
        ck(rank(odd)==len(ss))
        for k,m in enumerate(M):
            ck(laws[k].sum()==3**(n//2))
            ck(odd[k].sum()==4*3**(n//2))
            for i,j in edges:
                a=sum(laws[k,s] for s in range(2**n) if (s>>i)&1 and (s>>j)&1)
                ck(9*a==(3**(n//2))*(1+2*int((i,j) in m)))
            for i,j in combinations(range(n-1),2):
                z=odd[k]; den=4*3**(n//2)
                ai=sum(z[s] for s in range(2**(n-1)) if (s>>i)&1)
                aj=sum(z[s] for s in range(2**(n-1)) if (s>>j)&1)
                aij=sum(z[s] for s in range(2**(n-1)) if (s>>i)&1 and (s>>j)&1)
                ck(6*ai-2*den==den*int((i,n-1) in m))
                ck(2*(9*aij-den)-(6*(ai+aj)-4*den)==4*den*int((i,j) in m))
A=((0,1),(2,3));B=((0,2),(1,3));C=((4,5),(6,7));D=((4,6),(5,7))
delta=even_law(A+C,8)+even_law(B+D,8)-even_law(A+D,8)-even_law(B+C,8)
ck(np.any(delta))
for k in range(4):
    for s in combinations(range(8),k):
        for q in range(2**k):
            ck(sum(delta[i] for i in range(256) if all(((i>>j)&1)==((q>>l)&1) for l,j in enumerate(s)))==0)
odd=3*delta[:128]+6*delta[128:]
ck(np.any(odd))
for k in range(3):
    for s in combinations(range(7),k):
        for q in range(2**k):
            ck(sum(odd[i] for i in range(128) if all(((i>>j)&1)==((q>>l)&1) for l,j in enumerate(s)))==0)
print('PASS',checks,'exact integer/modular assertions')
