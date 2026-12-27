"""Exact verification of the zero-run formula and inverse for A380971."""
from functools import lru_cache
from math import comb
from random import Random

def original_r(n):
    # Direct OEIS recurrence, processed digit by digit, coefficients in increasing degree.
    w=0
    p=[0]
    for d in bin(n)[2:] if n else '':
        if d=='1':
            w+=1
            p=[0]+p
        else:
            p=[0]+[i*p[i]+w*comb(w,i-1) for i in range(1,w+1)]
    return tuple(p[1:])
def runs(n):
    z=[]
    for d in bin(n)[2:] if n else '':
        if d=='1':z.append(0)
        else:z[-1]+=1
    return z

def geom(a,z):
    return z if a==1 else (a**z-1)//(a-1)

def closed(z):
    w=len(z)
    a=[]
    for j in range(w,0,-1):
        total=0
        suffix=1
        for s in range(w,j-1,-1):
            t=s+1-j
            total+=s*comb(s,j)*geom(t,z[s-1])*suffix
            suffix*=t**z[s-1]
        a.append(total)
    return tuple(a)

def recover(p):
    w=len(p)
    if not w or p[-1]<=0: raise ValueError('not a nonzero row')
    z=[0]*w
    for j in range(w,0,-1):
        total=0
        suffix=1
        for s in range(w,j,-1):
            t=s+1-j
            total+=s*comb(s,j)*geom(t,z[s-1])*suffix
            suffix*=t**z[s-1]
        d=p[w-j]-total
        v,r=divmod(d,j*suffix)
        if d<0 or r: raise ValueError('not a row')
        z[j-1]=v
    return z

def recover_binary(p):
    w=len(p);digits=[]
    while any(p):
        if p[0]==0:
            digits.append(1);p=p[1:];w-=1
        else:
            digits.append(0);a=[]
            for i,c in enumerate(p,1):
                d=c-w*comb(w,i-1);v,r=divmod(d,i)
                if d<0 or r:raise ValueError('not a row')
                a.append(v)
            p=tuple(a)
    n=2**w-1
    for d in reversed(digits):n=2*n+d
    return n

def n_from_runs(z):
    n=0
    for a in z: n=(2*n+1)<<a
    return n

if __name__=='__main__':
    seen=set()
    counts=0
    for n in range(1,200001):
        z=runs(n);r=original_r(n)
        assert closed(z)==r
        if not any(z):
            assert not any(r)
            continue
        assert r not in seen
        seen.add(r)
        assert n_from_runs(recover(r))==n and recover_binary(r)==n
        counts+=sum(1 for c in r if c>0)
        assert next(i+1 for i,c in enumerate(r) if c)==len(z)-max(i+1 for i,v in enumerate(z) if v)+1
    rng=Random(380971)
    for _ in range(1000):
        n=rng.getrandbits(rng.randrange(2,151))
        z=runs(n);r=original_r(n)
        assert closed(z)==r
        if any(z):assert n_from_runs(recover(r))==n and recover_binary(r)==n
    print('PASS 200000 sequential rows,',len(seen),'distinct nonzero rows,',counts,'positive coefficients; 1000 random up to 150 bits')
