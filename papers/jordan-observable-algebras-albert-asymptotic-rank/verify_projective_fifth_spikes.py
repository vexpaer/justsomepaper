"""Replay of simultaneous opposite fifth-power incidence spikes."""
from random import Random

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def fixture(s):
    q=s*s
    nr=next(a for a in range(2,s) if all(a!=x*x%s for x in range(s)))
    add=[[(a%s+b%s)%s+s*((a//s+b//s)%s) for b in range(q)] for a in range(q)]
    mul=[[(a%s*(b%s)+nr*(a//s)*(b//s))%s
          +s*((a%s*(b//s)+(a//s)*(b%s))%s) for b in range(q)] for a in range(q)]
    neg=[next(b for b in range(q) if add[a][b]==0) for a in range(q)]
    inv=[0]+[row.index(1) for row in mul[1:]]
    def norm(v):
        a=inv[next(a for a in v if a)]
        return tuple(mul[a][b] for b in v)
    vv=[(1,a,b) for a in range(q) for b in range(q)]+[(0,1,b) for b in range(q)]+[(0,0,1)]
    ix={v:i for i,v in enumerate(vv)}
    n=len(vv)
    def incident(v):
        i=next(i for i in range(3) if v[i])
        j,k=[j for j in range(3) if j!=i]
        for u,w in [(1,t) for t in range(q)]+[(0,1)]:
            t=[0]*3
            t[j],t[k]=u,w
            t[i]=neg[mul[inv[v[i]]][add[mul[v[j]][u]][mul[v[k]][w]]]]
            yield ix[norm(t)]
    A=[set(incident(v)) for v in vv]
    baer={i for i,v in enumerate(vv) if max(v)<s}
    rng=Random(101+s)
    def dot(x,y):
        return add[add[mul[x[0]][y[0]]][mul[x[1]][y[1]]]][mul[x[2]][y[2]]]
    def cross(x,y):
        return tuple(add[mul[x[(i+1)%3]][y[(i+2)%3]]]
                        [neg[mul[x[(i+2)%3]][y[(i+1)%3]]]] for i in range(3))
    def image(cols,v):
        return ix[norm(tuple(dot(row,v) for row in zip(*cols)))]
    for _ in range(30000):
        cols=[tuple(rng.randrange(q) for _ in range(3)) for _ in range(3)]
        dual=[cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
        if not dot(cols[0],dual[0]): continue
        Ps={image(cols,vv[k]) for k in baer}
        Ls={image(dual,vv[k]) for k in baer}
        if not Ps&baer and not Ls&baer: break
    else: raise AssertionError('no disjoint image found')
    PP=Ps|baer; LL=Ls|baer
    f={}; used=set(); packages=[]; flags=[]
    join=lambda x,y: next(iter(A[x]&A[y]))
    def choose(seq, excluded):
        return next(x for x in sorted(seq) if x not in excluded)
    for flip in (False,True):
        # Select the fifth probe on the forward or reverse direction
        # of the actual incidence, keeping the cubic splice forward.
        QP,QL=PP,LL
        BP,BL=(baer,baer) if not flip else (Ps,Ls)
        F=dict(f)
        U=set(F.values())
        Y=choose(range(n),QL|U)
        z=choose(A[Y],QP|F.keys())
        j=choose(A[Y],QP|F.keys()|{z})
        C=choose(A[z],QL|U|{Y})
        if flip:
            R=choose(A[j],QL|U|{Y,C})
            i=choose(A[R],QP|F.keys()|{z,j}|A[Y]|A[C])
        else:
            i=choose(A[Y],QP|F.keys()|{z,j})
            R=choose(A[i],QL|U|{Y,C})
        Z=choose(range(n),QL|U|{Y,C,R}|A[j])
        r=choose(A[Z],QP|F.keys()|{i,j,z})
        w=choose(range(n),QP|F.keys()|{i,j,z,r}|A[R])
        W=choose(A[w],QL|U|{Y,C,R,Z})
        new=[(z,C),(j,Y),(i,R),(r,Z),(w,W)]
        pairs=[(next(iter(A[t]&BP)),t) for t in A[z] if t not in BL]
        by=next(iter(A[Y]&BP))
        pairs += [(a,next(iter(A[a]&BL))) for a in A[Y] if a!=by]
        pairs += [(a,join(i,a)) for a in A[C]]
        pairs += [(a,join(j,a)) for a in A[Z]]
        pairs += [(a,join(w,a)) for a in A[R]]
        flags.append((j,i,1) if flip else (i,j,0))
        packages+=pairs
        for x,l in new:
            assert x not in f and l not in used and l in A[x]
            f[x]=l; used.add(l)
    for x,l in packages:
        if x not in f and l not in used:
            assert l in A[x]
            f[x]=l;used.add(l)
    left=[x for x in range(n) if x not in f]
    right=[l for l in range(n) if l not in used]
    ri={x:i for i,x in enumerate(right)}
    ptr=[0]; ind=[]
    for x in left:
        ind.extend(ri[l] for l in sorted(A[x]) if l in ri)
        ptr.append(len(ind))
    R=csr_matrix((np.ones(len(ind),dtype=np.int8),ind,ptr),shape=(len(left),len(right)))
    m=maximum_bipartite_matching(R,perm_type='column')
    assert min(m)>=0
    for x,v in zip(left,m): f[x]=right[v]
    P={l:x for x,l in f.items()}
    idx=[];pN=[0]
    for x in range(n):
        idx.extend(P[l] for l in A[x]);pN.append(len(idx))
    N=csr_matrix((np.ones(len(idx),dtype=np.int64),idx,pN),shape=(n,n))
    for i,j,rev in flags:
        assert f[j] in A[i]
        V=np.zeros((n,2),dtype=np.int64); V[i,0]=V[j,1]=1
        raw=[]
        for h in range(1,6):
            V=N@V
            C=n*V[[i,j]]-(q+1)**h
            vals=[int(C[0,1]),int(C[1,0])]
            if h<5:
                assert max(map(abs,vals))<=35*n*s**(h-1)
            else:
                assert abs(vals[rev]-n*s**5)<=35*n*s**4
                assert abs(vals[1-rev])<=35*n*s**4
                assert 5*vals[rev] >= 2*n*s**5, (s,rev,vals)
                assert 5*abs(vals[1-rev]) <= 2*n*s**5
                raw=tuple(int(x) for x in (V[i,1],V[j,0]))
        print(s, 'reverse' if rev else 'forward', raw)


if __name__=='__main__':
    for s in (7,11): fixture(s)
