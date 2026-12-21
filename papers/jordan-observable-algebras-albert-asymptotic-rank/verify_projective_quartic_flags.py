from random import Random
from math import isqrt
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def verify(q,seed):
    rng=Random(seed)
    coords=[(1,x,y) for x in range(q) for y in range(q)]+[(0,1,x) for x in range(q)]+[(0,0,1)]
    A=np.array(coords,dtype=np.int64)
    M=(A@A.T)%q==0
    n=len(A)
    pts=[np.flatnonzero(M[:,r]).tolist() for r in range(n)]
    lns=[np.flatnonzero(M[x]).tolist() for x in range(n)]
    f={}; used=set()
    def add(x,y):
        if x not in f and y not in used:
            assert M[x,y];f[x]=y;used.add(y)
    p=[];l=[]
    for _ in range(3):
        side=rng.choice([y for y in range(n) if y not in used]);x,z=rng.sample([u for u in pts[side] if u not in f],2)
        row=rng.choice([y for y in lns[x] if y not in used and y!=side])
        add(x,row);add(z,side);p.extend([x,z]);l.extend([row,side])
    rslot=list(range(6));cslot=[6,0,3,7,8,9]
    inter=[]
    for t in range(10):
        lines=[y for y in range(n) if y not in used and all(not M[p[i],y] for i in range(6) if rslot[i]==t)]
        y=rng.choice(lines)
        x=rng.choice([u for u in pts[y] if u not in f and all(not M[u,l[j]] for j in range(6) if cslot[j]==t)])
        add(x,y);inter.append((x,y))
    for i in range(6):
        for x in pts[inter[rslot[i]][1]]:
            y=int(np.flatnonzero(M[p[i]] & M[x])[0]);add(x,y)
        for y in lns[inter[cslot[i]][0]]:
            x=int(np.flatnonzero(M[:,l[i]] & M[:,y])[0]);add(x,y)
    rows=[i for i in range(n) if i not in f];cols=[i for i in range(n) if i not in used]
    match=maximum_bipartite_matching(csr_matrix(M[np.ix_(rows,cols)]),perm_type='column')
    if np.any(match<0):return 0
    for x,i in zip(rows,match):add(x,cols[i])
    assert len(f)==n and len(used)==n
    N=M[:,[f[i] for i in range(n)]].astype(np.int64)
    r=(N[p]@N);c=(N@N[:,p])
    centers=[x for x,y in inter]
    b=2*16+2*11
    for i in range(6):
        assert r[i,centers[rslot[i]]] >=q+1-b
        assert c[centers[cslot[i]],i] >=q+1-b
    v=r@c
    # Rational quartic entries, scaled by n q².
    centered=n*v-(q+1)**4
    for i in range(6):
        for j in range(6):
            h=int(rslot[i]==cslot[j])
            delta=abs(int(centered[i,j])-h*n*q*q)
            assert delta<= 6*(b+2)*n*q,(i,j,delta)
    return 36

if __name__=='__main__':
    n=0;m=0
    for q in [17,19,23,29,31,37,41]:
        for seed in range(5):
            a=verify(q,seed);n+=a;m+=bool(a)
    assert m>=30
    print(m,'exact full matchings;',n,'quartic flag/diagonal entries')
