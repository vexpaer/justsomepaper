"""Exact replay of absolute first-order fifth-lag blocks."""
from random import Random

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def pair(q, seed):
    rng=Random(seed)
    coords=np.array([(1,x,y) for x in range(q) for y in range(q)]
                    + [(0,1,x) for x in range(q)] + [(0,0,1)], dtype=np.int64)
    M=coords@coords.T%q==0
    n=len(M)
    pts=[np.flatnonzero(M[:,a]).tolist() for a in range(n)]
    lns=[np.flatnonzero(M[a]).tolist() for a in range(n)]
    join=lambda x,y: next(a for a in lns[x] if M[y,a])
    B,C=rng.sample(range(n),2)
    j=next(x for x in pts[B] if M[x,C])
    i=rng.choice([x for x in pts[B] if x!=j])
    z=rng.choice([x for x in pts[C] if x!=j])
    A=join(i,z); w=rng.choice([x for x in pts[A] if x not in (i,z)])
    D=join(j,w)
    E=rng.choice([l for l in range(n) if not M[[i,j,z,w],l].any()])
    zz=rng.choice([x for x in pts[E] if not M[x,[A,B,C,D]].any()])
    ww=rng.choice([x for x in range(n) if not M[x,[A,B,C,D,E]].any()])
    F=rng.choice([l for l in lns[ww] if not M[[i,j,z,w,zz],l].any()])
    f,used={},set()
    def add(x,l):
        if x in f or l in used:
            return
        assert M[x,l]
        f[x]=l; used.add(l)
    for x,l in [(i,A),(j,B),(z,C),(w,D),(zz,E),(ww,F)]:
        add(x,l)
    for x in pts[C]:
        if x!=z: add(x,join(i,x))
    for x in pts[B]:
        if x!=j: add(x,join(w,x))
    for x in pts[E]: add(x,join(j,x))
    for x in pts[A]: add(x,join(ww,x))
    for l in lns[j]:
        if l not in used:
            x=next(x for x in pts[l] if x not in f)
            add(x,l)
    for x in pts[A]:
        if x not in f:
            l=next(l for l in lns[x] if l not in used)
            add(x,l)
    tests={(z,D)}
    for p,L in [(i,C),(j,E)]:
        u={x for x,l in f.items() if M[p,l]}^set(pts[L])
        tests.update((x,l) for x in u for l in [D,F])
    for p,L in [(ww,A),(w,B)]:
        v={f[x] for x in pts[L]}^set(lns[p])
        tests.update((x,l) for x in [z,zz] for l in v)
    tests=sorted(tests)
    base=f.copy(); baseused=used.copy()
    results=[]
    for high in (0,1):
        f,used=base.copy(),baseused.copy()
        if high:
            for x in pts[D]: add(x,join(z,x))
        rows=[x for x in range(n) if x not in f]
        cols=[l for l in range(n) if l not in used]
        R=M[np.ix_(rows,cols)].copy()
        for p,L in tests:
            if high and (p,L)==(z,D): continue
            R &= ~((M[rows,L] & (np.array(rows)!=p))[:,None]
                    & (M[p,cols] & (np.array(cols)!=L))[None,:])
        match=maximum_bipartite_matching(csr_matrix(R),perm_type='column')
        assert min(match)>=0, (q, seed, high, len(tests))
        for x,k in zip(rows,match): add(x,cols[k])
        N=M[:,[f[x] for x in range(n)]].astype(np.int64)
        T=[int(sum(M[p,f[x]] for x in pts[L])) for p,L in tests]
        k=q+1
        v=np.eye(n,dtype=np.int64)[:,[i,j]]
        # Integer numerators with common denominator n q^(h/2).
        blocks=[]
        for h in range(1,6):
            v=N@v
            blocks.append(n*v[[i,j],:]-k**h)
        results.append((blocks, np.array(T)))
    (lo,tl),(hi,th)=results
    Tdelta=th-tl
    t=tests.index((z,D))
    assert abs(Tdelta[t]-q)<=10
    Tdelta[t]=0
    assert abs(Tdelta).max()<=12
    for h in range(3):
        assert np.array_equal(hi[h],lo[h])
    assert abs(hi[3]-lo[3]).max()<=40*n*q
    target=np.array([[1,-2],[0,1]],dtype=np.int64)
    # Absolute leading entries of both completions. Numerator of
    # U^h is n q^(h/2) times the centered entry.
    ident=np.eye(2,dtype=np.int64)
    first=np.array([[1,1],[0,1]],dtype=np.int64)
    assert abs(lo[0]-n*first).max()<=q+1
    for block,hh in [(lo,0),(hi,1)]:
        assert abs(block[1]).max()<=100*n
        assert abs(block[2]-n*q*ident).max()<=200*n
        assert abs(block[3]).max()<=400*n*q
        err=block[4]-hh*n*q*q*target
        assert (err.astype(object)**2<=10000*n*n*q**3).all()
        assert abs(block[2][0,1])<=200*n
    gap=hi[4]-lo[4]-n*q*q*target
    assert (gap.astype(object)**2<=3600*n*n*q**3).all()


if __name__=='__main__':
    k=0
    for q in (13,17,19,23,29,31,37):
        for seed in range(7):
            pair(q,seed)
            k+=1
    print(f'{k} exact pairs of complete matchings; absolute first, cubic, quartic and fifth blocks')
