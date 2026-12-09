"""Verify the eight-copy Werner--Holevo upper bound in exact arithmetic.

The program verifies only the supplied witness. It does not run optimization,
fit floating-point numbers, or use a numerical positivity test.
"""
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm, prod
from pathlib import Path
import gzip
import json
import sys
if hasattr(sys, "set_int_max_str_digits"):
    sys.set_int_max_str_digits(0)
from polyblocks import P, A, IX, cyc, index, mul, probes

N = 8
_, HIST, ORBITS, TAG = index(N,True)
assert len(ORBITS) == 57
KEYS, _, _, _ = index(N,True)
COUNTS = [(p, TAG[sum(KEYS[j] for j in p)],
           factorial(N)//prod(factorial(p.count(j)) for j in range(6)))
          for p in HIST]
SWAP = [IX[mul(A,p)] for p in P]

def psd(h):
    # In-place upper-triangular rational Schur complements.
    for i in range(len(h)):
        x = h[i][i]
        assert x >= 0, "negative Schur pivot"
        if x == 0:
            assert all(v == 0 for v in h[i][i+1:]), "nonzero row on zero pivot"
            continue
        for j in range(i+1,len(h)):
            for k in range(j,len(h)):
                h[j][k] -= h[i][j]*h[i][k]/x

def check():
    d=Path(__file__).resolve().parent
    paths=sorted(d.glob("certificate8.json.gz.part[0-9][0-9][0-9]"))
    assert paths, "certificate archive parts are missing"
    data=json.loads(gzip.decompress(b"".join(p.read_bytes() for p in paths)))
    degree=data["degree"]
    assert 0 <= degree <= 128
    common=lcm(*(Fraction(x).denominator for *_,hs in data["gram"] for h in hs for x in h))
    J=[]
    maxe=0
    for lab, sel, r, K, X, hs0 in data["gram"]:
        k=sel.count(2)
        assert len(sel)==N and all(i in range(3) for i in sel)
        assert lab in ("reg","A") and r in range(k//2+1)
        assert len(K)==len(X)>0
        assert all(len(u)==k-2*r+1 for u in K+X)
        assert all(e>=0 for er in X for e in er)
        maxe=max(maxe,max(e for er in X for e in er))
        sz=len(K)
        ij=[(i,j) for i in range(sz) for j in range(i,sz)]
        assert len(hs0)==degree+1 and all(len(h)==len(ij) for h in hs0)
        hs=[[int(Fraction(x)*common) for x in h] for h in hs0]
        for h in hs:
            m=[[Fraction(0)]*sz for _ in range(sz)]
            for v,(i,j) in zip(h,ij):m[i][j]=m[j][i]=Fraction(v)
            psd(m)
        J.append((lab,sel,r,K,X,hs,ij))
    # Deterministic degree bounds: local numerators are quadratic; each
    # congruence uses K(g) twice; the displayed identity has degree +4.
    max_degree=max(4*N+4,2*N+2*maxe+degree+4)
    for y in range(max_degree+1):
        g=1+y
        c=[(g+1)**cyc(p)*y**(3-cyc(p)) for p in P]
        f=[w-c[j] for w,j in zip(c,SWAP)]
        T=[0]*len(ORBITS); U=[0]*len(ORBITS)
        for a,t,w in COUNTS:
            T[t]+=w*prod(c[i] for i in a)
            U[t]+=w*prod(f[i] for i in a)
        getprobe=probes(N,g,True)
        b=[comb(degree,j)*y**j*(1-y)**(degree-j) for j in range(degree+1)]
        total=[0]*len(ORBITS)
        for lab,sel,r,K,X,hs,ij in J:
            M=getprobe(lab,sel,r)
            K=[[p*g**e for p,e in zip(p0,e0)] for p0,e0 in zip(K,X)]
            H=[sum(h*w for h,w in zip(e,b))*(2 if i!=j else 1)
                 for e,(i,j) in zip(zip(*hs),ij)]
            for oi,O in enumerate(M):
                assert all(O[i][j]==O[j][i] for i in range(len(O)) for j in range(i))
                Z=[[sum(x*v for x,v in zip(kr,row)) for row in O] for kr in K]
                total[oi]+=sum(h*sum(x*v for x,v in zip(Z[i],K[j]))
                               for (i,j),h in zip(ij,H))
        assert all(2**(4*N)*(g+1)**4*z
                 ==common*g**N*(2**N*t-(g+1)**4*u)
                 for z,t,u in zip(total,T,U)), ("identity",y)
    print(f"Eight-copy certificate: {len(ORBITS)} exact polynomial identities "
          f"and {len(J)*(degree+1)} positive-semidefinite rational Gram matrices verified.")

if __name__=="__main__":
    check()
