"""Exact finite contraction check for the four-replica marginal-pencil identity."""
from itertools import product
from fractions import Fraction as Q
import numpy as np

def verify(d,n,a,b,rank_one=False):
    # P is represented by a kernel with exact common denominator g.
    a,b=a.astype(object),b.astype(object);D=d**n; tau=int(a@a)
    assert a@b==0 and b@b==tau
    if rank_one:
        V=(np.outer(a,b)-np.outer(b,a)).ravel(); g=2*tau**2
        def P(x):
            sh=x.shape;X=x.reshape(D**2,-1)
            return np.outer(V,V@X).reshape(sh)
    else:
        g=2**n
        def P(x):
            z=x.reshape([d]*x.ndim*n)
            for k in range(n):z=z-z.swapaxes(k,n+k)
            return z.reshape(x.shape)
    def ten(v):
        y=np.array(1,dtype=object)
        for x in v:y=np.multiply.outer(y,x)
        return y
    def swap(x,i,leaf):return x.reshape([d]*x.ndim*n).swapaxes(i,leaf*n+i).reshape(x.shape)
    def red_vec(v,i):
        X=np.moveaxis(v.reshape([d]*n),i,0).reshape(d,-1)
        return X@X.T
    def apply_R(v,R,i):
        A=np.moveaxis(v.reshape([d]*n),i,0)
        X=(R@A.reshape(d,-1)).reshape(A.shape)
        return np.moveaxis(X,0,i).ravel()
    f=Q(sum((ten([a,b])*P(ten([a,b]))).ravel()),g*tau**2)
    D0=[[Q(0) for _ in range(2*n)]for _ in range(2*n)]
    lab=list(product(range(n),[a,b]))
    for s,(i,r) in enumerate(lab):
        for t,(j,w) in enumerate(lab):
            A=apply_R(a,red_vec(r,i),i);B=apply_R(a,red_vec(w,j),j)
            directly=f*Q(A@B,tau**3)-Q(sum((ten([A,b])*P(ten([B,b]))).ravel()),g*tau**4)
            z=ten([a,b,r,w])
            first=P(swap(swap(z,j,3),i,2))
            second=swap(P(swap(z,j,3)),i,2)
            by_trace=Q(sum((z*(first-second)).ravel()),g*tau**4)
            assert directly==by_trace,(d,n,i,j,directly,by_trace)
            D0[s][t]=by_trace
    assert D0==[list(l) for l in zip(*D0)]
    from verify_copy_tree_exact import psd
    assert psd(np.array(D0,dtype=object))
    if rank_one:assert any(D0[i][i]>0 for i in range(2*n))
    else:assert not any(map(any,D0))
    return len(D0)**2,f

if __name__=='__main__':
    e=np.eye(2,dtype=np.int64);bell=e.ravel()
    print('three-copy paired:',verify(2,3,np.kron(bell,e[0]),np.kron(bell,e[1])))
    a=np.zeros(8,dtype=np.int64);b=a.copy()
    a[0]=3;a[7]=4;b[2]=5
    print('nonzero general optimizer cap:',verify(2,3,a,b,True))
