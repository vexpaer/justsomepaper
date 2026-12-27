"""Independent exact integer/Fraction replay for (infinity,b,b,b,b).

Requires NumPy for bounded integer matrix products and FLINT for exact
rational linear algebra. No LP solver or floating-point operations enter the proof. The local probes are as derived in
the mixed three-factor manuscript and used by verify_mixed_three.py.
"""
import sys,json
from fractions import Fraction as F
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"mixed-three"))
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
        choices.append((hs[0],*sorted(hs[1:])))
    return min(choices)
reps=sorted({canon(h)for h in S});ix={a:b for b,a in enumerate(reps)}
O=np.array([ix[canon(w)]for w in S]);m=len(reps)
assert m==144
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
def block(b,kind,sel):
    assert kind in ('A','B','reg','LA') and len(sel)==5 and all(k in (0,1,2)for k in sel)
    table='A' if kind=='LA' else kind
    U=np.ones((len(S),1,1),dtype=np.int64)
    d=1; bound=1
    for i,k in enumerate(sel):
        scale,F0=frac_array([local(F(2,b-1)if i else F(0),table,k,p)for p in P])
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
def newton(b,sel):
    assert all(i in (0,2,3,4)for i in sel) and len(set(sel))==len(sel)
    W0,W=get_trace(b)
    out=np.zeros(m,np.int64)
    assert len(S)*36*(b+1)*b**8 < 2**62
    for p in range(6):
        z=compose[labels,p]
        q=z[:,1]
        v=(b+1)*W[compose[q,ib]]-W[q]-b*W[compose[q,ic]]
        for i in (0,2,3,4):
            W1=W if i else W0
            v*=sum(W1) if i in sel else W1[z[:,i]]
        out+=hist(v)
    return b**9,out

def run(data):
    b=data['dimension']; assert type(b) is int and b>=3
    fac=F(1,b**8)
    W0,W=get_trace(b);vec=(W0,W,W,W,W)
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
    target=F(b-1,b)**2/8
    assert F(data['target'])==target
    expected=[(target*int(x)-F(int(y),32))*fac for x,y in zip(f1,f2)]
    span=[]
    for kind,sel,coords in data['proof']:
        if kind=='newton':
            assert coords==[1] or coords==[-1]
            den,g=newton(b,tuple(sel)); ray=[int(q)for q in g]
        else:
            den,g=block(b,kind,tuple(sel))
            assert len(coords)==g.shape[1] and all(type(x) is int for x in coords)
            v=[(i,x)for i,x in enumerate(coords)if x]
            ray=[sum(c*int(q[i,j])*s for (i,c),(j,s) in product(v,repeat=2))for q in g]
        # The column is the physical scalar ray multiplied by the
        # strictly positive integer local normalization denominator.
        span.append(ray)
    for j in data['eq']:
        assert type(j) is int and 0<=j<=m
        q=[F(x)*b**8 for x in rows[j]]
        assert all(x.denominator==1 for x in q)
        span.append(list(map(int,q)))
    # Only the supports are stored. Reconstruct all weights over Q by
    # solving the exact orbit identity and prove strict positivity.
    G=fmpq_mat(span); R,r=G.rref()
    assert r==m-2==len(span)
    pivot=[next(j for j in range(m) if R[i,j])for i in range(r)]
    A=fmpq_mat([[col[i]for col in span]for i in pivot])
    z=A.solve(fmpq_mat([[fmpq(str(expected[i]))]for i in pivot]))
    assert G.transpose()*z==fmpq_mat([[fmpq(str(x))]for x in expected])
    assert all(z[i,0]>0 for i in range(len(data['proof'])))
    print(f'Exact independent fifth-factor replay passed: largest arbitrary, four dimension-{b} factors; {len(data["proof"])} positive rays.')
if __name__ == "__main__":
    d=json.loads(Path(__file__).with_name('mixed5-fixed-certificate.json').read_text())
    assert sorted(o['dimension']for o in d)==[3,4,5,8,12,25]
    for o in d:run(o)
