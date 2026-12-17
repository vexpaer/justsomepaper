#!/usr/bin/env python3
"""Exact finite replay: affine orbits, sampled Fourier aliasing, and odd/even symmetry."""
from math import gcd
from fractions import Fraction as F

pairs = aliases = fibers = parity = 0

def valuation(x, p, a):
    if not x:
        return a
    d = 0
    while x % p == 0:
        x //= p
        d += 1
    return d

for p, a in ((3, 1), (3, 2), (3, 3), (5, 1), (5, 2), (7, 1)):
    q = p**a
    units = [u for u in range(q) if gcd(u, q) == 1]
    for d in range(a + 1):
        x = p**d % q
        assert {u*x % q for u in units} == {y for y in range(q) if valuation(y,p,a)==d}
        pairs += 1
    parent_period = q//p
    for r in range(q):
        residue_classes = {(r+u*parent_period)%q for u in range(p)}
        assert len(residue_classes)==p and all(j%parent_period==r%parent_period for j in residue_classes)
        fibers += 1
    # Finite exponential orthogonality is encoded as counts of residues:
    # all residues in the generated cyclic subgroup occur equally often.
    for i in range(1,a+1):
        k=p**(a-i)
        assert 1<=k<=q//2 and valuation(k,p,a)==a-i
        for n in range(1, 3*q+1):
            for sgn in (1,-1):
                d=sgn*n-k
                counts=[0]*q
                for j in range(q):
                    counts[d*j%q]+=1
                g=gcd(d,q)
                assert all(v==(g if t%g==0 else 0) for t,v in enumerate(counts))
                assert (g==q)==(n%q==(sgn*k)%q)
                aliases += 1
        for l in range(4):
            n=k+l*q
            assert F(n-k,q)==l
            n=q-k+l*q
            assert F(n)*(1-F(1,q))-F(k,q)==q-k-1+l*(q-1)
            aliases += 2
    for j in range(q):
        j1,j2=(-j)%q,(-1)%q
        assert j2!=1 and (j1*pow(j2,-1,q))%q==j
        parity+=1
print(f"PASS: {pairs} affine orbits, {fibers} fiber checks, {aliases} Fourier aliases, {parity} parity checks")

# A supplementary numerical comparison: take the DFT of a direct cotangent
# and sine evaluation and compare with the independently aliased sums.
try:
    import mpmath as mp
except ImportError:
    mp = None
if mp:
    mp.mp.dps = 65
    err = mp.mpf(0)
    numeric = 0
    for tau in (mp.mpc('0.17','0.91'), mp.mpc('-0.41','1.32'), mp.mpc('0.31','0.44')):
        T = mp.exp(2*mp.pi*mp.j*tau)
        for q in (5,9,17,27):
            values = []
            for j in range(q):
                w=(tau+j)/q
                s=mp.fsum([T**n*mp.sin(2*mp.pi*n*w)/(1-T**n) for n in range(1,101)])
                values.append((mp.pi*mp.cot(mp.pi*w)+4*mp.pi*s+2*mp.pi*mp.j/q)/(-2*mp.pi*mp.j))
            for k in range(q//2+1):
                direct=mp.fsum([values[j]*mp.exp(-2*mp.pi*mp.j*k*j/q) for j in range(q)])/q
                if k:
                    direct/=mp.exp(2*mp.pi*mp.j*tau*k/q)
                    predicted=mp.fsum([T**l/(1-T**(k+l*q))-
                        T**(q-k-1+l*(q-1))/(1-T**(q-k+l*q)) for l in range(100)])
                else:
                    predicted=F(1,2)-F(1,q)
                    predicted=mp.mpf(predicted.numerator)/predicted.denominator+mp.fsum([
                        (T**l-T**(l*(q-1)))/(1-T**(l*q)) for l in range(1,101)])
                err=max(err,abs(direct-predicted))
                numeric+=1
    assert err < mp.mpf('1e-55')
    print(f"PASS: {numeric} numerical alias comparisons, max absolute error {mp.nstr(err, 4)}")
