"""Exact raw projector vs copied-pair grouping for nonuniform states."""
import numpy as np
from fractions import Fraction as Q
from random import Random
from itertools import combinations

def apply(x,d,n):
    v=x.reshape([d]*(2*n))
    for i in range(n):v=v-v.swapaxes(i,n+i)
    return v.ravel()

def dot(a,b):
    return int(a.ravel()@b.ravel())

def pair(A,B,d,r):
    z=np.outer(A,B).ravel()
    return Q(dot(z,apply(z,d,r)),2**r)

def checked(d,r,rng,reps):
    D=d**r;L=d*d*D
    for _ in range(reps):
        # Integer residual vectors of a with common norm 25, and b with
        # integer slice norms; chosen with varying two-coordinate supports.
        def v(k):
            w=np.zeros(D,dtype=np.int64)
            x,y=rng.sample(range(D),2)
            w[x]=rng.choice([3,-3])*k;w[y]=rng.choice([4,-4])*k
            return w
        a=np.stack([v(1) for i in range(d)])
        norm=[rng.randint(1,8) for _ in range(d)]
        b=np.array([[v(rng.randint(0,5)) for j in range(d)] for i in range(d)])
        av=np.zeros((d,d,D),dtype=np.int64)
        for x in range(d):av[x,x]=a[x]*norm[x]
        af=np.diag(norm).ravel()
        bf=[int(round(np.linalg.norm(b[i,j]))) for i in range(d) for j in range(d)]
        assert all(x*x==dot(y,y) for x,y in zip(bf,b.reshape(d*d,D)))
        exact=pair(av.ravel(),b.ravel(),d,r+2)
        grouped=sum(norm[x]**2*pair(a[x],b[i,j],d,r) for i in range(d) for j in range(d) if i!=j
            for x in range(d) if x not in (i,j))
        for x,y in combinations(range(d),2):
            k=norm[x]*np.outer(a[x],b[y,y])+norm[y]*np.outer(a[y],b[x,x])
            grouped+=Q(dot(k,apply(k,d,r)),2**r)
        assert exact==grouped/4
        # With r=1 every residual fixed-tester norm is 1/2 after normalization.
        if r==1:assert exact<=Q(25,2)*pair(af,np.array(bf),d,2)
    return reps

if __name__=='__main__':
    rng=Random(1719)
    z=0
    for d in (2,3,4):
        for r in (1,2):
            z+=checked(d,r,rng,28)
    print(z,'exact nonuniform copied-pair decompositions')
