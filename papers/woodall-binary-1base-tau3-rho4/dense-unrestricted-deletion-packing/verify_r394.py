"""Independent exact-integer checks for R394 corrected one-chain sunflower peel."""
from collections import Counter
from random import Random
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow
from itertools import combinations
R=Random(394)
def solve(edges,root,n):
    bal=[0]*n; coo={}
    for u,v,w,tau in edges:
        lo=w//tau; hi=(w+tau-1)//tau
        assert (u,v) not in coo
        coo[u,v]=hi-lo; bal[u]-=lo; bal[v]+=lo
    cap={k:v for k,v in coo.items() if v}
    for i,b in enumerate(bal):
        if b>0: cap[n,i]=b
        elif b<0: cap[i,n+1]=-b
    rows,cols=zip(*cap)
    mat=csr_matrix((list(cap.values()),(rows,cols)),shape=(n+2,n+2),dtype='int64')
    f=maximum_flow(mat,n,n+1)
    assert f.flow_value==sum(max(0,b) for b in bal)
    return [w//tau+int(f.flow[u,v]) for u,v,w,tau in edges]
def run(m):
    d=m+1;p=q=12*d+1
    delete={(0,0)}|{(i,j) for r in range(1,m+1) for i,j in ((0,r),(r,0),(r,r))}
    # singleton direct arcs, concentrated stars and nontrivial residue cases
    base=R.randint(2,20)
    w={(i,j):0 for i in range(p) for j in range(q) if (i,j) not in delete}
    for k in range(m+1,p): w[k,0]=base+R.randrange(base);w[0,k]=base+R.randrange(base)
    for r in range(1,m+1): w[r,1+r%m]=base+R.randrange(base)
    for _ in range(m): 
        i,j=R.choice(list(w)); w[i,j]+=R.randrange(base)
    petals=[(frozenset((0,r)),frozenset((0,r))) for r in range(1,m+1)]
    stars=[(frozenset((i,)),frozenset(j for a,j in delete if a==i)) for i in range(m+1)]+[(frozenset(i for i,b in delete if b==j),frozenset((j,))) for j in range(m+1)]
    cuts=petals+stars
    steps=0
    while True:
        O=Counter();N=Counter()
        for (i,j),v in w.items():O[i]+=v;N[j]+=v
        W=sum(O.values())
        C=lambda c: W-sum(O[i] for i in c[0])-sum(N[j] for j in c[1])
        tau=min(*O.values(),*N.values(),*(C(c) for c in cuts))
        if tau<=1: break
        low=sorted([c for c in petals if C(c)<(3*d+1)*tau],key=C)
        if len(low)<3:break
        J=frozenset.union(*(c[1] for c in low));I=frozenset.union(*(c[0] for c in low))
        chain=[stars[0],(frozenset((0,)),J),low[0],(I,frozenset((0,))),stars[m+1]]
        chain=list(dict.fromkeys(chain))
        E=[(i,p+j,v,tau) for (i,j),v in w.items() if v]
        orig_count=len(E); orig_keys=[(i,j) for (i,j),v in w.items() if v]
        h=p+q+len(chain)+1
        # source and sink routers coincide with individual vertices here;
        # initial hub receives complement of J and supplies I.
        lastI=frozenset();lastJ=frozenset(range(q))
        for k,c in enumerate(chain+[(frozenset(range(p)),frozenset())]):
            hub=p+q+k
            for j in lastJ-c[1]:E.append((p+j,hub,N[j],tau))
            for i in c[0]-lastI:E.append((hub,i,O[i],tau))
            if k<len(chain):E.append((hub,hub+1,C(c),tau))
            lastI,lastJ=c
        y=solve(E,None,h)
        oy=Counter();ny=Counter(); Y=0
        for (i,j),v in zip(orig_keys,y[:orig_count]):
            assert 0<=v<=w[i,j]
            oy[i]+=v;ny[j]+=v;Y+=v;w[i,j]-=v
        for i in range(p):assert 1<=oy[i]<=O[i]-tau+1
        for j in range(q):assert 1<=ny[j]<=N[j]-tau+1
        for c in cuts:assert 1<=Y-sum(oy[i] for i in c[0])-sum(ny[j] for j in c[1])<=C(c)-tau+1
        steps+=1
    return steps
if __name__=='__main__':
    trials=Counter(); checks=Counter()
    for m in range(3,7):
        for t in range(20):
            n=run(m);trials[m]+=1;checks[m]+=n
    print('cases',dict(trials),'peels',dict(checks),'total',sum(checks.values()),'PASS')
