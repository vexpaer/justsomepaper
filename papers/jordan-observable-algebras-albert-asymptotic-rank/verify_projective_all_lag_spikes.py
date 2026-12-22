"""Exact rational replay of the simultaneous lag construction.

Small fixtures test the matching, retained incidences and row-error
certificates; their finite entries need not yet be well separated.
The proposition is asymptotic for fixed H.
"""
from random import Random

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def fixture(s,H):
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
    # Disjoint Baer images, one for each oriented odd-lag probe.
    odd_count=2*len(range(3,H+1,2))
    planes=[(baer,baer)]
    PP=set(baer); LL=set(baer)
    while len(planes)<odd_count:
        for _ in range(30000):
            cols=[tuple(rng.randrange(q) for _ in range(3)) for _ in range(3)]
            dual=[cross(cols[(i+1)%3],cols[(i+2)%3]) for i in range(3)]
            if not dot(cols[0],dual[0]): continue
            Ps={image(cols,vv[k]) for k in baer}
            Ls={image(dual,vv[k]) for k in baer}
            if not Ps&PP and not Ls&LL: break
        else: raise AssertionError('no disjoint image found')
        planes.append((Ps,Ls));PP|=Ps;LL|=Ls
    f={}; used=set(); rules=[]; cubic=[]; probes=[]
    join=lambda x,y: next(iter(A[x]&A[y]))
    def reserve(x,l):
        assert x not in f and l not in used and l in A[x]
        assert x not in PP and l not in LL
        f[x]=l; used.add(l); return x
    def pick(S): return rng.choice(sorted(S))
    def fresh(predecessor=None,avoid=set()):
        x=pick(set(range(n))-f.keys()-PP-avoid)
        forbidden=set() if predecessor is None else A[predecessor]
        return reserve(x,pick(A[x]-used-LL-forbidden))
    plane_id=0
    for h in range(3,H+1):
        for rev in (0,1):
            a=fresh(); R=f[a]
            S=pick(A[a]-used-LL)
            candidates=A[S]-PP-f.keys()-A[R]
            # For the exceptional reverse cubic, its Baer line and
            # the Baer point of R must not be incident.
            if h==3 and rev:
                BP,BL=planes[plane_id]
                bR=next(iter(A[R]&BP))
                candidates={b for b in candidates if next(iter(A[b]&BL)) not in A[bR]}
            b=reserve(pick(candidates),S)
            i,j=(b,a) if rev else (a,b)
            if h%2==0:
                chain=[i]
                for _ in range(h//2-1):
                    chain.append(fresh(chain[-1],A[f[j]]))
                chain.append(j)
                rules.extend(zip(chain,chain[1:]))
            else:
                m=(h-3)//2
                BP,BL=planes[plane_id];plane_id+=1
                if m==0:
                    z=i
                else:
                    # Cubic splice is forward z -> j, while the
                    # original observed orientation is chosen above.
                    z=pick(A[f[j]]-PP-f.keys())
                    reserve(z,pick(A[z]-LL-used-A[i]))
                    chain=[i]
                    for _ in range(m-1):
                        chain.append(fresh(chain[-1],A[f[z]]))
                    chain.append(z)
                    rules.extend(zip(chain,chain[1:]))
                cubic.append((z,j,BP,BL))
            chain=[j]
            for _ in range(H//2):
                chain.append(fresh(chain[-1]))
            rules.extend(zip(chain,chain[1:]))
            probes.append((a,b,h,rev))
    assert len({x for x,y in rules}|{x for x,y,_,_ in cubic})==len(rules)+len(cubic)
    assert len({y for x,y in rules}|{y for x,y,_,_ in cubic})==len(rules)+len(cubic)
    packages=[]
    for x,y,BP,BL in cubic:
        by=next(iter(A[f[y]]&BP))
        lx=next(iter(A[x]&BL))
        assert lx not in A[by]
        packages.extend((next(iter(A[l]&BP)),l) for l in A[x] if l not in BL)
        packages.extend((a,next(iter(A[a]&BL))) for a in A[f[y]] if a!=by)
    for x,y in rules:
        assert f[y] not in A[x]
        packages.extend((a,join(x,a)) for a in A[f[y]])
    for x,l in packages:
        if x not in f and l not in used:
            assert l in A[x]
            f[x]=l; used.add(l)
    left=[x for x in range(n) if x not in f]
    right=sorted(set(range(n))-used)
    ri={x:i for i,x in enumerate(right)}
    ptr=[0]; ind=[]
    for x in left:
        ind.extend(ri[l] for l in sorted(A[x]) if l in ri)
        ptr.append(len(ind))
    R=csr_matrix((np.ones(len(ind),dtype=np.int8),ind,ptr),shape=(len(left),len(right)))
    m=maximum_bipartite_matching(R,perm_type='column')
    assert min(m)>=0
    for x,v in zip(left,m): f[x]=right[v]
    assert len(f)==n and len(set(f.values()))==n and all(l in A[x] for x,l in f.items())
    P={l:x for x,l in f.items()}
    idx=[];pN=[0]
    for x in range(n):
        idx.extend(P[l] for l in sorted(A[x]));pN.append(len(idx))
    N=csr_matrix((np.ones(len(idx),dtype=np.int64),idx,pN),shape=(n,n))
    assert (q+1)**H<2**63
    # Exact rational squared norm of every row-concentration error.
    from fractions import Fraction
    losses=[q+1-sum(f[a] in A[x] for a in A[f[y]]) for x,y in rules]
    assert all(0 <= lost <= 2*(len(rules)+len(cubic)+len(probes)*(H+2)) for lost in losses)
    e2=max(Fraction(2*l,q) for l in losses)
    c2=Fraction(0);cubic_defect=Fraction(0)
    for z,j,_,_ in cubic:
        v=np.zeros(n,dtype=np.int64);v[j]=1
        v=N@v; v=N@v
        # Directly count the two retained Baer subsets in the actual matching.
        BP,BL=next((bp,bl) for x,y,bp,bl in cubic if (x,y)==(z,j))
        first={P[l] for l in A[z]} & BP
        second={f[a] for a in A[f[j]]} & BL
        retained=sum(len(A[a]&second) for a in first)
        uzj2=Fraction(n*int(v[z])-(q+1)**2,n*q)
        c2=max(c2,uzj2**2)
        v=N@v
        assert int(v[z])>=retained
        assert retained>=(q+s+1)*(s+1)-((q+s+1-len(first))+(q+s+1-len(second)))*(s+1)
        uzj3=Fraction(n*int(v[z])-(q+1)**3,n*s**3)
        defect=2*(Fraction(n-1,n)-uzj3)
        assert defect>=0
        cubic_defect=max(cubic_defect,defect)
    # A row error is a sum of at most H individual projection,
    # cubic, or entrywise errors. Cauchy-Schwarz gives this
    # enlarged exact square bound on every isolated entry.
    tol2=(H+2)**2*max(e2,c2,cubic_defect,Fraction(1,q))
    min_spike=Fraction(1); max_other=Fraction(0)
    for a,b,h,rev in probes:
        assert f[b] in A[a]
        V=np.zeros((n,2),dtype=np.int64); V[a,0]=V[b,1]=1
        for ell in range(1,H+1):
            V=N@V
            entries=[Fraction(n*int(V[a,1])-(q+1)**ell,n*s**ell),
                     Fraction(n*int(V[b,0])-(q+1)**ell,n*s**ell)]
            for r,val in enumerate(entries):
                desired=Fraction(n-1,n) if ell==h and r==rev else 0
                assert (val-desired)**2<=tol2
                if ell==h and r==rev: min_spike=min(min_spike,val)
                else: max_other=max(max_other,abs(val))
    print(s,H,'probes',len(probes),'max projection loss',max(losses),
          'min spike',float(min_spike),'max other',float(max_other),
          'exact max cubic row defect',cubic_defect,flush=True)

if __name__=='__main__':
    for s,H in [(7,5),(11,5),(11,6),(13,7)]: fixture(s,H)
