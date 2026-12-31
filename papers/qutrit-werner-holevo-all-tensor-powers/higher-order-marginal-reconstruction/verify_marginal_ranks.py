"""Independent finite-field rank audit on the actual matching laws."""
from itertools import combinations
from math import comb
import numpy as np
P=1009

def matchings(vertices):
    if not vertices:
        yield ()
        return
    a,*rest=vertices
    for b in rest:
        for smaller in matchings([c for c in rest if c!=b]):
            yield ((a,b),)+smaller

def law_labels(n):
    if n%2==0:
        return [(M,None) for M in matchings(list(range(n)))]
    return [(M,u) for u in range(n)
            for M in matchings([i for i in range(n) if i!=u])]

def rank_formula(n,t):
    m=n//2
    return sum(comb(n,j)-(comb(n,j-1) if j else 0)
               for j in range(min(t,m)+1) if n%2 or j%2==0)

def audit(n):
    labels=law_labels(n)
    masks=np.array([[((1<<a)|(1<<b)) for a,b in M] for M,_ in labels],dtype=np.int64)
    dummy=np.array([0 if u is None else 1<<u for _,u in labels],dtype=np.int64)
    pivots={}
    inv3=pow(3,-1,P)
    inv2=pow(2,-1,P)
    powers=np.array([pow(inv3,k,P) for k in range(n+1)],dtype=np.int64)
    ranks=[]
    for t in range(n//2+1):
        for S in combinations(range(n),t):
            mask=sum(1<<i for i in S)
            e=np.sum((masks & mask)==masks,axis=1)
            u=((dummy&mask)!=0).astype(np.int64)
            row=powers[t-e-u]*np.where(u,inv2,1)%P
            # Incremental row reduction over the prime field.
            for p,r in pivots.items():
                if row[p]: row=(row-row[p]*r)%P
            nz=np.flatnonzero(row)
            if len(nz):
                p=int(nz[0]);pivots[p]=row*pow(int(row[p]),-1,P)%P
        expected=rank_formula(n,t)
        assert len(pivots)==expected,(n,t,len(pivots),expected)
        ranks.append(expected)
    print(n,len(labels),ranks,flush=True)
    return len(ranks)

if __name__=='__main__':
    print("n matching labels ranks of moments 0..floor(n/2)")
    count=sum(audit(n) for n in range(1,11))
    print(f"PASS {count} exact rank equalities modulo {P}")
