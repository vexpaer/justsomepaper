"""Exact integer row and support checks for the alternating-extension construction."""
import numpy as np,itertools,random
from fractions import Fraction as F
from math import isqrt
rng=random.Random(20261230)
def quad(p):
    g=next(i for i in range(2,p) if pow(i,(p-1)//2,p)==p-1)
    chi=np.array([0]+[1 if pow(i,(p-1)//2,p)==1 else -1 for i in range(1,p)],dtype=np.int64)
    return g,chi
def reps(p,N):
    rows=[]
    for j in range(N):
        rows.extend((0,)*j+(1,)+x for x in itertools.product(range(p),repeat=N-j-1))
    return np.array(rows,dtype=np.int64).reshape((-1,N//2,2))
def pair(p,g,z,U):
    a,b=z[:,0],z[:,1];c,d=U[:,:,0],U[:,:,1]
    r=len(a)//2
    re=(c[:,r:]@a[:r]+g*d[:,r:]@b[:r]-c[:,:r]@a[r:]-g*d[:,:r]@b[r:])%p
    im=(c[:,r:]@b[:r]+d[:,r:]@a[:r]-c[:,:r]@b[r:]-d[:,:r]@a[r:])%p
    return re,im
def test(p,N,nrows):
    g,ch=quad(p);U=reps(p,N);v=len(U);deg=(p**(N-1)-1)//(p-1)-1
    assert v==(p**N-1)//(p-1)
    rows=list(range(min(6,v)))+rng.sample(range(6,v),nrows-6)
    M=[]
    for i in rows:
        re,im=pair(p,g,U[i],U)
        off=ch[im]*(re==0)
        assert np.sum(off*off)==p**(N-2)
        assert np.count_nonzero(re==0)-1==deg
        assert np.count_nonzero((re==0)&(im==0))-1==deg-p**(N-2)
        assert off[i]==0
        M.append(off)
    M=np.array(M,dtype=np.int64)
    assert np.array_equal(M@M.T,p**(N-2)*np.eye(nrows,dtype=np.int64))
    assert np.array_equal(M[:,rows],M[:,rows].T)
    C=np.array([(1,i) for i in range(p)]+[(0,1)],dtype=np.int64)
    A=ch[(C[:,0,None]*C[None,:,1]-C[:,1,None]*C[None,:,0])%p]
    assert np.array_equal(A@A,p*np.eye(p+1,dtype=np.int64))
    print(f"PASS q={p} N={N} vertices={v} row pairs={nrows*nrows} support checks={nrows*v} conference={(p+1)**2}")
    return nrows*nrows+nrows*v+(p+1)**2
s=sum(test(*a) for a in [(5,4,156),(13,4,64),(17,4,64),(5,8,40)])
# Exact rational upper intervals for the uniform recursion inequality, not floating eigenvalues.
n=0
for q in range(5,1000,4):
    scale=10**6
    lo=F(isqrt(q*scale*scale),scale);hi=lo+F(1,scale)
    for N in [4,8,16,32]:
        if N==4:
            b=1+1/lo
        else:
            b=1+(1+hi)/q*F(q+2,q)+hi/F(q**((N-2)//2))
        assert b<2
        if q>=9:assert b<=1+2/hi
        else:assert b<F(193,100)
        n+=1
print("PASS total",s+n,"exact integer support/pair/conference and rational threshold checks")
