"""Exact small contractions for the arbitrary-degree star stationarity lemma."""
import numpy as np
from fractions import Fraction as Q
from itertools import product,permutations

def run(d,n,a,b):
    D=d**n
    assert a.shape==(D,) and b.shape==(D,) and a@b==0
    assert a@a==b@b
    a,b=3*a+4*b,-4*a+3*b  # nontrivial exactly orthogonal plane rotation
    norm=int(a@a)
    def apply(x,i,j):
        u=x.reshape([d]*x.ndim*n)
        for k in range(n):
            u=u-u.swapaxes(i*n+k,j*n+k)
        return u.reshape(x.shape)
    def ten(v):
        x=np.array(1,np.int64)
        for a in v:x=np.multiply.outer(x,a)
        return x
    def ip(x,y):return int(x.ravel()@y.ravel())
    f=Q(ip(ten((a,b)),apply(ten((a,b)),0,1)),norm**2 * 2**n)
    assert f>0
    k=0
    for labels in product((0,1),repeat=3):
        vec=ten((a,a,*(b if u else a for u in labels)))
        ea=vec.swapaxes(0,1)
        ref=Q(ip(vec,ea),norm**5)
        for ordering in permutations((2,3,4)):
            for cut in range(4):
                x,y=vec,vec
                for t in reversed(ordering[:cut]): x=apply(x,0,t)
                for t in ordering[cut:]: y=apply(y,0,t)
                val=Q(ip(x,y.swapaxes(0,1)),norm**5 * 2**(3*n))
                assert val==ref*(f**3 if all(labels) else 0),(d,n,labels,cut,ordering,val)
                k+=1
    return k,f

if __name__=='__main__':
    a=np.eye(4,dtype=np.int64)
    print('single site:',run(4,1,a[0],a[1]))
    pair=np.eye(2,dtype=np.int64).reshape(-1)
    b=np.eye(2,dtype=np.int64)
    print('Bell pair and singleton:',run(2,3,np.kron(pair,b[0]),np.kron(pair,b[1])))
