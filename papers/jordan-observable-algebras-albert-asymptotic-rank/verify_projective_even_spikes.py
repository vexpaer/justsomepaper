"""Exact integer replay of oriented even-power spikes in PG(2,p)."""
from random import Random
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def fixture(p,m):
    V=[(1,a,b) for a in range(p) for b in range(p)]+[(0,1,b) for b in range(p)]+[(0,0,1)]
    ix={v:i for i,v in enumerate(V)}
    n=len(V)
    def norm(v):
        c=pow(next(a for a in v if a),-1,p)
        return tuple(c*a%p for a in v)
    def incidence(v):
        i=next(i for i in range(3) if v[i]); j,k=[z for z in range(3) if z!=i]
        for a,b in [(1,x) for x in range(p)]+[(0,1)]:
            w=[0]*3; w[j],w[k]=a,b; w[i]=-(v[j]*a+v[k]*b)*pow(v[i],-1,p)%p
            yield ix[norm(w)]
    A=[set(incidence(v)) for v in V]
    rng=Random(1101+p*100+m)
    f={}; used=set(); probes=[]; rules=[]
    def pick(S): return rng.choice(sorted(S))
    def reserve(x,l):
        assert x not in f and l not in used and l in A[x]
        f[x]=l; used.add(l)
        return x
    def fresh(exclude=set(), forbidden=set()):
        x=pick(set(range(n))-f.keys()-exclude)
        return reserve(x,pick(A[x]-used-forbidden))
    for flip in (0,1):
        # The observed incidence is (a,b). High oriented entry i->j.
        b=fresh(); a=pick(A[f[b]]-f.keys())
        reserve(a,pick(A[a]-used-A[b])) # exclude reverse incidence
        i,j=(b,a) if flip else (a,b)
        r=[i]
        for h in range(1,m):
            x=pick(set(range(n))-f.keys()-A[f[j]])
            reserve(x,pick(A[x]-used-A[r[-1]]))
            r.append(x)
        r.append(j)
        t=[j]
        for h in range(m):
            x=pick(set(range(n))-f.keys())
            reserve(x,pick(A[x]-used-A[t[-1]]))
            t.append(x)
        probes.append((a,b,flip))
        rules.extend(zip(r,r[1:])); rules.extend(zip(t,t[1:]))
    assert len(set(x for x,y in rules))==len(rules)
    assert len(set(y for x,y in rules))==len(rules)
    for x,y in rules:
        assert f[y] not in A[x]
    for x,y in rules:
        for a in sorted(A[f[y]]):
            l=next(iter(A[x]&A[a]))
            if a not in f and l not in used:
                f[a]=l; used.add(l)
    left=[x for x in range(n) if x not in f]; right=sorted(set(range(n))-used)
    ri={l:i for i,l in enumerate(right)}
    ptr=[0]; ind=[]
    for x in left:
        ind.extend(ri[l] for l in sorted(A[x]) if l in ri);ptr.append(len(ind))
    R=csr_matrix((np.ones(len(ind),dtype=np.int8),ind,ptr),shape=(len(left),len(right)))
    perm=maximum_bipartite_matching(R,perm_type="column"); assert min(perm)>=0
    for x,y in zip(left,perm): f[x]=right[y]
    assert len(f)==n and len(set(f.values()))==n and all(l in A[x] for x,l in f.items())
    P={l:x for x,l in f.items()}; ptr=[0]; ind=[]
    for x in range(n):
        ind.extend(P[l] for l in sorted(A[x])); ptr.append(len(ind))
    N=csr_matrix((np.ones(len(ind),dtype=np.int64),ind,ptr),shape=(n,n))
    losses=[p+1-sum(f[a] in A[x] for a in A[f[y]]) for x,y in rules]
    # A single chain step has squared Euclidean error 2*loss/p exactly.
    assert min(losses)>=0
    for a,b,flip in probes:
        Z=np.zeros((n,2),dtype=np.int64); Z[a,0]=Z[b,1]=1
        for h in range(1,2*m+1):
            Z=N@Z
            val=[n*int(Z[a,1])-(p+1)**h,n*int(Z[b,0])-(p+1)**h]
            # Exact squared bound from triangle inequality:
            # |U^h_ij-target| <= (m*sqrt(2*maxloss)+2)/sqrt(p).
            # Enlarge to integer error constant (2*m*m*maxloss etc).
            z=[v-(n-1)*p**m if h==2*m and k==flip else v for k,v in enumerate(val)]
            C=4*m*m*max(losses)+8
            assert all(v*v*p <= C*n*n*p**h for v in z)
        print(p,m,"reverse" if flip else "forward",int(Z[a,1]),int(Z[b,0]),"maximum loss",max(losses))
        assert val[flip]>val[1-flip]
if __name__=="__main__":
    for p,m in [(17,2),(23,2),(31,3),(43,3),(47,4),(59,4)]:
        fixture(p,m)
