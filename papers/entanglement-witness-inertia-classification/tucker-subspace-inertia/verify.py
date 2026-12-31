"""Exhaustively check downset saturation and selected exact Jacobian ranks."""
import itertools as it
from math import prod
import numpy as np
P=1009
rng=np.random.default_rng(1907)
def grid(d): return list(it.product(*(range(x) for x in d)))
def ideals(d):
    if len(d)==1:
        return [frozenset((i,) for i in range(t)) for t in range(d[0]+1)]
    prev=ideals(d[1:])
    less={a:[b for b in prev if b<=a] for a in prev}
    def extend(parts):
        if len(parts)==d[0]:
            yield frozenset((j,)+v for j,S in enumerate(parts) for v in S)
        else:
            for b in prev if not parts else less[parts[-1]]:
                yield from extend(parts+[b])
    return list(extend([]))
def calc(I,k):
    core={x for x in I if all(a<b for a,b in zip(x,k))}
    counts={}
    for x in I:
        out=[i for i in range(len(k)) if x[i]>=k[i]]
        if len(out)==1:
            key=out[0],x[out[0]]
            counts[key]=counts.get(key,0)+1
    return len(core)+sum(min(k[i],v) for (i,a),v in counts.items()),core,counts
def sat(C,k,a):
    return sum(prod(a[i]+1 for i in range(len(k)) if x[i]==k[i]-1) for x in C)
def satrank(C,k,a):
    return len(C)+sum(a[i]*min(k[i],sum(x[i]==k[i]-1 for x in C)) for i in range(len(k)))
def jac(d,k):
    D=grid(d); K=grid(k); t=len(d)
    C=rng.integers(0,P,size=len(K),dtype=np.int64)
    U=[np.concatenate((np.eye(b,dtype=np.int64),rng.integers(0,P,size=(n-b,b),dtype=np.int64))) for n,b in zip(d,k)]
    pars=[(i,a,b) for i in range(t) for a in range(k[i],d[i]) for b in range(k[i])]
    J=np.zeros((len(D),len(K)+len(pars)),dtype=np.int64)
    for ix,x in enumerate(D):
        for j,v in enumerate(K):
            J[ix,j]=prod(int(U[i][x[i],v[i]]) for i in range(t))%P
        for j,(i,a,b) in enumerate(pars):
            if x[i]==a:
                J[ix,len(K)+j]=sum(int(C[h])*prod(int(U[l][x[l],v[l]]) for l in range(t) if l!=i) for h,v in enumerate(K) if v[i]==b)%P
    return D,J
def rank(A):
    A=A.copy()
    row=0
    for c in range(A.shape[1]):
        ix=np.flatnonzero(A[row:,c])
        if not len(ix): continue
        j=row+int(ix[0]);A[[j,row]]=A[[row,j]]
        A[row]=A[row]*pow(int(A[row,c]),-1,P)%P
        A[row+1:]=(A[row+1:]-A[row+1:,c,None]*A[row])%P
        row+=1
        if row==A.shape[0]:break
    return row
def audit(d,k):
    assert all(k[i]<=prod(k[j] for j in range(len(k)) if i!=j) for i in range(len(k)))
    N=prod(d); full=ideals(d); core=ideals(k)
    direct=[0]*(N+1); saturated=[0]*(N+1)
    D,J=jac(d,k);loc={x:i for i,x in enumerate(D)}
    nr=0; cert=0
    for I in full:
        r,C,h=calc(I,k); q=len(I)-r
        assert q>=0
        direct[r]=max(direct[r],q)
        a=tuple(sum(i==j and h[i,b]>=k[i] for i,b in h) for j in range(len(k)))
        rr=satrank(C,k,a);size=sat(C,k,a)
        assert rr<=r and size-rr>=q
        cert+=2
        if len(full)<=3000 or rng.integers(100)==0:
            # Try several independently drawn chart points if a minor vanishes mod P.
            rows=[loc[x] for x in I]
            rank1=rank(J[rows,:])
            for retry in range(4):
                if rank1==r:break
                _,J2=jac(d,k);rank1=max(rank1,rank(J2[rows,:]))
            assert rank1==r,(d,k,I,r,rank1)
            nr+=1
    for C in core:
        for a in it.product(*(range(n-b+1) for n,b in zip(d,k))):
            r=satrank(C,k,a);q=sat(C,k,a)-r
            saturated[r]=max(saturated[r],q)
            cert+=1
    for r in range(1,N+1):
        direct[r]=max(direct[r],direct[r-1])
        saturated[r]=max(saturated[r],saturated[r-1])
    assert direct==saturated,(d,k,direct,saturated)
    cert+=N+1
    print(d,k,len(full),len(core),"jacobian",nr,"checks",cert,"qmax",max(direct),flush=True)
    return nr,cert

if __name__=="__main__":
    cases=[((2,2),(1,1)),((3,4),(2,2)),((2,3,3),(1,1,1)),((2,3,3),(2,2,2)),((3,3,3),(2,2,2)),((3,3,3),(2,2,3)),((2,4,4),(2,2,2)),((2,4,4),(2,3,3)),((3,4,4),(2,2,2)),((2,2,2,2),(2,1,2,2)),((2,2,2,2),(1,1,1,1)),((2,2,3,3),(2,2,2,2))]
    rs=[audit(d,k) for d,k in cases]
    print("PASS",sum(x[0] for x in rs),"exact modular Jacobian ranks;",sum(x[1] for x in rs),"combinatorial saturation checks")
