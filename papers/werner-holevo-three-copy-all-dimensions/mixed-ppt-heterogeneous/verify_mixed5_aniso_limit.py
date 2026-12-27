"""Independent exact integer/Fraction replay for (infinity,b,b,b,b).

Requires NumPy for bounded *integer* matrix products only. No LP solver or
floating-point operations enter the proof. The local probes are as derived in
the mixed three-factor manuscript and used by verify_mixed_three.py.
"""
import sys,json,gzip
from fractions import Fraction as F
from itertools import product
from functools import lru_cache
from math import prod,lcm
import numpy as np
from flint import fmpq,fmpq_mat
from verify_mixed_three import P,index,I,A,B,C,cyc,mul,inv,local

if not __debug__:raise RuntimeError('Assertions must be enabled')
S=tuple(product(range(6),repeat=5)); labels=np.array(S,dtype=np.int64)
compose=np.array([[index[mul(p,q)]for q in P]for p in P])
invert=tuple(index[inv(p)]for p in P)
ib,ia,ic=map(index.get,(B,A,C))
@lru_cache(None)
def canon(h):
    choices=[]
    for l,r,flip in product((0,ib),(0,ib),(False,True)):
        hs=tuple(int(compose[l,compose[invert[p] if flip else p,r]])for p in h)
        choices.append((hs[0],*sorted(hs[1:3]),*sorted(hs[3:])))
    return min(choices)
reps=sorted({canon(h)for h in S});ix={a:b for b,a in enumerate(reps)}
O=np.array([ix[canon(w)]for w in S]);m=len(reps)
assert m==458
routes=np.array([[ix[canon(tuple(int(compose[k,p])for p in h))]for h in S]
                 for k in range(6)])
def hist(v):
    assert v.dtype==np.dtype(np.int64)
    ans=np.zeros(m,dtype=np.int64)
    np.add.at(ans,O,v)
    return ans

def frac_array(data):
    d=lcm(*(x.denominator for M in data for row in M for x in row))
    return d,np.array([[[int(x*d)for x in row]for row in M]for M in data],dtype=np.int64)

def get_trace(b):
    return (np.array([1,0,0,0,0,0],dtype=np.int64),
            np.array([b**(cyc(p)-1)for p in P],dtype=np.int64))
@lru_cache(None)
def block(dims,kind,sel):
    assert kind in ('A','B','reg','LA') and len(sel)==5 and all(k in (0,1,2)for k in sel)
    table='A' if kind=='LA' else kind
    U=np.ones((len(S),1,1),dtype=np.int64)
    d=1; bound=1
    for i,k in enumerate(sel):
        scale,F0=frac_array([local(F(2,dims[i]-1)if dims[i] else F(0),table,k,p)for p in P])
        d*=scale
        step=max(abs(int(z))for z in F0.flat)
        bound*=step
        assert 40*len(S)*bound < 2**62
        V=F0[labels[:,i]]
        r,s=U.shape[1],V.shape[1]
        U=np.einsum('pij,pkl->pikjl',U,V).reshape(len(S),r*s,r*s)
    U=U+U.transpose(0,2,1)
    out=np.zeros((m,U.shape[1],U.shape[2]),dtype=np.int64)
    if kind=='LA':
        np.add.at(out,O,-2*U)
        for route in routes:np.add.at(out,route,3*U)
    else:np.add.at(out,O,U)
    return d*2,out
@lru_cache(None)
def newton(dims,probe,sel):
    assert probe in (1,3) and all(i in range(5)and i!=probe for i in sel)
    assert len(set(sel))==len(sel)
    Ts=tuple(get_trace(d)[1]if d else get_trace(3)[0] for d in dims)
    W=Ts[probe];b=dims[probe]
    out=np.zeros(m,np.int64)
    assert len(S)*36*(b+1)*prod(d*d for d in dims if d) < 2**62
    for p in range(6):
        z=compose[labels,p]
        q=z[:,probe]
        v=((b+1) if b else 1)*W[compose[q,ib]]-(W[q] if b else 0)-(b or 1)*W[compose[q,ic]]
        for i in range(5):
            if i==probe:continue
            W1=Ts[i]
            v*=sum(W1) if i in sel else W1[z[:,i]]
        out+=hist(v)
    return (b or 1)*prod(d*d for d in dims if d),out

def is_psd(M):
    assert M==M.transpose()
    A=M.tolist()
    for i in range(len(A)):
        a=A[i][i]
        if a<0:return False
        if not a:
            if any(A[i][j]for j in range(i+1,len(A))):return False
            continue
        for j in range(i+1,len(A)):
            u=A[i][j]/a
            for k in range(j,len(A)):A[j][k]-=u*A[i][k]
    return True
def run(path):
    data=json.loads(gzip.decompress(open(path,'rb').read()))
    b,b1,d,d1=data['dimensions']
    assert b==b1 and d==d1 and 3<=d and (not b or d<b)
    dims=(0,b,b,d,d)
    fac=fmpq(1,prod(x*x for x in dims if x))
    vec=tuple(get_trace(x)[1]if x else get_trace(3)[0] for x in dims)
    rows=[]
    for h in reps:
        a=[0]*m
        for s in range(6):
            a[ix[canon(tuple(int(compose[s,p])for p in h))]]+=1
            a[ix[canon(tuple(int(compose[p,s])for p in h))]]-=1
        rows.append(a)
    rows.append([int(x)*fac for x in hist(np.prod([vec[i][compose[ia,labels[:,i]]]for i in range(5)],axis=0))])
    f1=hist(np.prod([vec[i][labels[:,i]]for i in range(5)],axis=0))
    f2=hist(np.prod([(vec[i]-vec[i][compose[ia]])[labels[:,i]]for i in range(5)],axis=0))
    target=fmpq((b-1 if b else 1)*(d-1),8*(b or 1)*d)
    assert fmpq(data['target'])==target
    expected=[(target*int(x)-fmpq(int(y),32))*fac for x,y in zip(f1,f2)]
    combined=[fmpq(0)]*m
    for t,(kind,sel,coords,H) in enumerate(data['gram']):
        M=fmpq_mat([[fmpq(q)for q in r]for r in H])
        dim=len(coords)
        assert len(H)==dim and all(len(r)==dim for r in H)
        assert is_psd(M),(kind,sel)
        V=fmpq_mat(coords)
        Q=V.transpose()*M*V
        if kind=='newton':
            assert len(sel)>=1 and V.ncols()==1
            den,g=newton(dims,sel[0],tuple(sel[1:]))
            ray=[Q[0,0]*int(q)for q in g]
        else:
            den,g=block(dims,kind,tuple(sel))
            n=g.shape[1]
            assert V.ncols()==n
            ij=[(i,j)for i in range(n)for j in range(i,n)]
            H0=fmpq_mat([[(2 if i!=j else 1)*Q[i,j]for i,j in ij]])
            X=fmpq_mat([[int(u[i,j])for i,j in ij]for u in g])
            ray=(H0*X.transpose()).tolist()[0]
        for i,u in enumerate(ray):combined[i]+=u/den
        if t%30==0:print('exact Gram blocks verified',t,flush=True)
    for j,w in data['eq']:
        assert 0<=j<=m
        for i,u in enumerate(rows[j]):combined[i]+=fmpq(w)*u
    assert combined==expected
    print('Exact unequal two-group fifth-factor certificate independently verified for b,d=',b,d,flush=True)
if __name__=='__main__':
    for fn in sys.argv[1:]:run(fn)
