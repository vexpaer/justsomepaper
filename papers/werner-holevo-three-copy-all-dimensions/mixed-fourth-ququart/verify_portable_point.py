"""Check an exact rational Gram witness in the portable d=3 pencil."""
from pathlib import Path
from fractions import Fraction
from math import lcm
import json,gzip,sys
import numpy as np
from flint import fmpq_mat, fmpq
from portable_pencil import Root,m
from portable_chart import COM
from verify_mixed5_aniso_limit import is_psd
assert __debug__
def rational_sum(X,y):
    a,b=y.numerator,y.denominator
    n=len(X)-1
    Z=np.zeros(X.shape[1:],dtype=object)
    for k,C in enumerate(X):
        if k and not a: break
        Z+=np.asarray(C,dtype=object)*(a**k*b**(n-k))
    return b**n,Z
def verify(path):
    r=json.loads(gzip.decompress(Path(path).read_bytes()))
    y=Fraction(r['y'])
    assert 0<=y<=Fraction(2,3)
    tbl={a[0] for a in json.loads((Root/'groups.json').read_text())}
    assert set(r['H'])<=tbl
    main=np.load(Root/'core.npy')
    N,V=rational_sum(main[:,0,:],y)
    expected=[fmpq(int(k),N)for k in V]
    out=[fmpq(0)]*m
    for name,a in r['H'].items():
        H=fmpq_mat([[fmpq(x)for x in row]for row in a])
        n=H.nrows()
        assert n>0 and H.ncols()==n and is_psd(H)
        p=np.load(Root/(name+'.npz'))['C']
        assert p.shape[1:]==(m,n,n)
        D,C=rational_sum(p,y)
        ij=[(i,j)for i in range(n)for j in range(i,n)]
        G=fmpq_mat([[int(w[i,j])for i,j in ij]for w in C])
        F0=fmpq_mat([[(2 if i!=j else 1)*H[i,j]/D]for i,j in ij])
        X=G*F0
        out=[x+X[i,0]for i,x in enumerate(out)]
    for j,w in r['E']:
        assert 0<=j<=m
        D,C=rational_sum(COM[j][None,:]if j<m else main[:,1,:],y)
        q=fmpq(w)/D
        out=[x+int(v)*q for x,v in zip(out,C)]
    assert expected==out
    print('Certified direct point',y,'b =',(2/y+1 if y else 'inf'),flush=True)
if __name__=='__main__':
    for p in sys.argv[1:]:verify(p)
