"""Exact integer replay of the near-pencil fifth-power defect."""
from random import Random

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def check(q, seed):
    rng = Random(seed)
    points = np.array([(1,x,y) for x in range(q) for y in range(q)]
                      + [(0,1,x) for x in range(q)] + [(0,0,1)], dtype=np.int64)
    M = (points @ points.T) % q == 0
    n = len(M)
    p = lambda l: np.flatnonzero(M[:,l]).tolist()
    l = lambda x: np.flatnonzero(M[x]).tolist()
    join = lambda x,y: int(np.flatnonzero(M[x]&M[y])[0])
    B,C = rng.sample(range(n),2)
    j = int(np.flatnonzero(M[:,B]&M[:,C])[0])
    i = rng.choice([x for x in p(B) if x != j])
    z = rng.choice([x for x in p(C) if x != j])
    A = join(i,z)
    w = rng.choice([x for x in p(A) if x not in (i,z)])
    D = join(w,j)
    assert not M[z,D] and not M[w,B] and not M[i,C]
    for high in (False, True):
        f, used = {},set()
        def add(x,y):
            if x in f or y in used:
                return
            assert M[x,y]
            f[x]=y
            used.add(y)
        for x,y in [(i,A),(j,B),(z,C),(w,D)]:
            add(x,y)
        for x in p(C):
            if x != z:
                add(x,join(i,x))
        for x in p(B):
            if x != j:
                add(x,join(w,x))
        assert set(f[x] for x in p(B))==set(l(w))-{D}|{B}
        assert {x for x,y in f.items() if M[i,y]}==set(p(C))-{z}|{i}
        if high:
            for x in p(D):
                add(x,join(z,x))
        rows=[x for x in range(n) if x not in f]
        cols=[y for y in range(n) if y not in used]
        R=M[np.ix_(rows,cols)].copy()
        if not high:
            R &= ~(M[rows,D,None] & M[z,cols][None,:])
        h=maximum_bipartite_matching(csr_matrix(R),perm_type='column')
        assert min(h)>=0
        for x,v in zip(rows,h):
            add(x,cols[v])
        N=M[:,[f[x] for x in range(n)]].astype(np.int64)
        k=q+1
        ri=N[i]@N
        cj=N@N[:,j]
        assert np.array_equal(ri, np.ones(n,dtype=np.int64)+q*np.eye(1,n,z,dtype=np.int64)[0]+N[i]-N[z])
        assert np.array_equal(cj, np.ones(n,dtype=np.int64)+q*np.eye(1,n,w,dtype=np.int64)[0]+N[:,j]-N[:,w])
        walk3=int(ri@N[:,j])
        walk4=int(ri@cj)
        walk5=int((ri@N)@cj)
        signed2=int(N[z]@N[:,w])
        # Centered powers use n N^k - (q+1)^k, divided by n q^(k/2).
        assert abs(n*walk3-k**3)<=4*n
        assert abs(n*walk4-k**4)<=8*n*q
        assert signed2 >= q-10 if high else signed2 <= 5
        # Exact defect identity after clearing n q^(5/2); N[z,w]=0.
        u=N[i]-N[z]
        d=N[:,j]-N[:,w]
        correction=int(ri[w]+cj[z]-2*signed2)
        exact=-k*q*q+n*q*correction+n*int((u@N)@d)
        assert n*walk5-k**5 == exact
        target=-2 if high else 0
        # Integer O(q^-1/2) error on the coefficient s(U^5)[i,j].
        gap=n*walk5-k**5-target*n*q*q
        assert gap*gap <= 400*n*n*q**3


if __name__ == '__main__':
    count=0
    for q in (11,13,17,19,23,29,31,37):
        for seed in range(6):
            check(q,seed)
            count+=2
    print(f'{count} exact completed flag matchings, powers 2–5 checked')
