"""Independent exact replay of compact five-factor anisotropic certificates.

No search, optimizer, numerical eigenvalues, or numerical rank in this verifier.
The stored vector/column choices locate a certificate but prove nothing without
the exact identity and PSD checks. Requires NumPy and python-flint.
"""
import sys,json,gzip
from collections import defaultdict
from math import prod
import numpy as np
from flint import fmpq,fmpq_mat
from verify_mixed5_aniso_limit import (S, reps, ix, canon, compose, labels,
    m, ia, hist, get_trace, block, newton, is_psd)
if not __debug__: raise RuntimeError("Assertion checks must be enabled")

def dot_columns(V,Hpairs,g,ratio):
    """Exact row-wise selected Grams after compression by V."""
    n=V.ncols()
    pos=[(i,j) for i in range(n) for j in range(i,n)]
    X=fmpq_mat([[int(u[i,j]) for i,j in pos] for u in g])
    if ratio != 1:
        X = X*ratio
    C=[]
    for a,b in Hpairs:
        C.append([(V[a,i]*V[b,j]+V[a,j]*V[b,i]) if i!=j else V[a,i]*V[b,i]
                  for i,j in pos])
    return X*fmpq_mat(C).transpose()

def run(fn):
    cert=json.loads(gzip.decompress(open(fn,'rb').read()))
    b,b1,d,d1=cert['dimensions']
    assert b==b1 and d==d1 and d>=3 and (not b or d<b)
    dims=(0,b,b,d,d)
    L=prod(x*x for x in dims if x)
    Ts=tuple(get_trace(x)[1] if x else get_trace(3)[0]for x in dims)
    target=fmpq((b-1 if b else 1)*(d-1),8*(b or 1)*d)
    assert target==fmpq(cert['target'])
    # This bound prevents any int64 overflow in the histogram.
    assert 36*len(S)*L < 2**62
    norm=hist(np.prod([Ts[i][labels[:,i]]for i in range(5)],axis=0))
    obj=hist(np.prod([(Ts[i]-Ts[i][compose[ia]])[labels[:,i]]for i in range(5)],axis=0))
    rhs=[(target*int(c)-fmpq(int(y),32))/L for c,y in zip(norm,obj)]
    eig=hist(np.prod([Ts[i][compose[ia,labels[:,i]]]for i in range(5)],axis=0))
    eq=[]
    for j,v in cert['eq']:
        assert 0<=j<=m
        if j==m: vec=[int(x) for x in eig]
        else:
            h=reps[j];vec=[0]*m
            for r in range(6):
                vec[ix[canon(tuple(int(compose[r,p])for p in h))]]+=1
                vec[ix[canon(tuple(int(compose[p,r])for p in h))]]-=1
        eq.append((vec,int(v)))
    D=int(cert['scale'])
    assert D>0
    cols=cert['columns'];piv=cert['pivots'];n=len(cols)
    assert n==len(piv)>0 and len(set(piv))==n and all(0<=j<m for j in piv)
    assert len({tuple(col)for col in cols})==n
    selected=defaultdict(dict)
    result=[fmpq(0)]*m
    exact_columns=[None]*n
    for j,col in enumerate(cols):
        if col[0]=='e':exact_columns[j]=eq[col[1]][0]
        else:
            assert col[0]=='g'
            _,idx,a,c=col;selected[idx][a,c]=j
    for col,v in eq:
        if v:
            for i,u in enumerate(col):result[i]+=fmpq(v*u,D)
    gs=[]
    for idx,(kind,sub,coords,scale,dseed) in enumerate(cert['gram']):
        V=fmpq_mat(coords);k=V.nrows()
        assert k>0 and len(dseed)==k and int(scale)>0
        H=[[fmpq(0) for _ in range(k)]for _ in range(k)]
        for p,x in enumerate(dseed):
            H[p][p]=fmpq(int(x),D)
        tests=[(i,i) for i in range(k) if H[i][i]]+list(selected[idx])
        tests=list(dict.fromkeys(tests))
        assert all(0<=a<=b<k for a,b in tests)
        if kind=='newton':
            den,g=newton(dims,sub[0],tuple(sub[1:]))
            assert V.ncols()==1
            W=fmpq_mat([[((2 if a!=b else 1)*V[a,0]*V[b,0]*int(t))*fmpq(int(scale),den)
                          for a,b in tests]for t in g])
        else:
            den,g=block(dims,kind,tuple(sub))
            assert g.shape[1]==V.ncols()
            W=dot_columns(V,tests,g,fmpq(int(scale),den))
        for j,(i,l)in enumerate(tests):
            if H[i][l]:
                for p in range(m):result[p]+=W[p,j]*H[i][l]
            if (i,l) in selected[idx]:
                exact_columns[selected[idx][i,l]]=[W[p,j]for p in range(m)]
        gs.append(H)
        if idx%80==0:print("exact group reconstruction",idx,flush=True)
    assert all(v is not None for v in exact_columns)
    C=fmpq_mat([[col[p]for col in exact_columns]for p in range(m)])
    Cp=fmpq_mat([[col[p]for col in exact_columns]for p in piv])
    # Check all rows after the partial square solve. This is essential.
    X=Cp.solve(fmpq_mat([[rhs[p]-result[p]]for p in piv]))
    all_rows=C*X
    assert all(all_rows[i,0]+result[i]==rhs[i]for i in range(m))
    for j,col in enumerate(cols):
        if col[0]=='g':
            _,idx,a,c=col
            H=gs[idx]
            H[a][c]+=X[j,0]
            H[c][a]=H[a][c]
    for i,H in enumerate(gs):assert is_psd(fmpq_mat(H)),("negative Gram block",i)
    print("Compact anisotropic certificate: all 458 rows and all Gram PSD checks passed",b,d,flush=True)

if __name__=='__main__':
    for fn in sys.argv[1:]:run(fn)
