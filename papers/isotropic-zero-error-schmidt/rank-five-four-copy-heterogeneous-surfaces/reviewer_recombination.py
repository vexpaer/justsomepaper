"""Exact independent recheck of Physics Commons' PC-91399 reviewer finding.
Uses previously published cert.json; derives only a recombination, not Cao's block seed.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
from math import comb
import json

def solve(A,b):
    a=[[Q(x) for x in r]+[Q(y)] for r,y in zip(A,b)]
    n=len(a)
    for j in range(n):
        k=next(k for k in range(j,n) if a[k][j])
        a[j],a[k]=a[k],a[j]
        v=a[j][j];a[j]=[x/v for x in a[j]]
        for i in range(n):
            if i!=j:
                v=a[i][j];a[i]=[x-v*y for x,y in zip(a[i],a[j])]
    return [r[-1] for r in a]

def moments(X):
    # Nonsingular Gram X^T X establishes rank 5.
    G=[[sum(r[i]*r[j] for r in X) for j in range(5)] for i in range(5)]
    solve(G,[1,0,0,0,0])
    P=[[sum(x*y for x,y in zip(a,b)) for b in X] for a in X]
    D=sum(x*x for row in P for x in row)
    tr=[]
    for u in range(16):
        A=[[0]*16 for _ in range(16)]
        for i in range(16):
            for j in range(16):
                if (i&u)==(j&u):A[i&~u][j&~u]+=P[i][j]
        tr.append(sum(x*x for row in A for x in row))
    R=[Q(sum((-1)**((s^u).bit_count())*tr[u] for u in range(16) if u&s==u),D) for s in range(16)]
    # Independent full Pauli-word evaluation (Y phases represented mod 4).
    sectors=[0]*16
    for w in product(range(4),repeat=4):
        mask=sum((op!=0)<<k for k,op in enumerate(w))
        re=im=0
        for i in range(16):
            j=i;phase=0
            for k,op in enumerate(w):
                b=(i>>k)&1
                if op==1:j^=1<<k
                elif op==2:j^=1<<k;phase+=1+2*b
                elif op==3:phase+=2*b
            a=P[i][j]
            if phase%4==0:re+=a
            elif phase%4==1:im+=a
            elif phase%4==2:re-=a
            else:im-=a
        sectors[mask]+=re*re+im*im
    assert sum(sectors)==16*D
    assert R==[Q(sum((-1)**((s&t).bit_count())*sectors[t] for t in range(16)),16*D) for s in range(16)]
    return [sum(R[s] for s in range(16) if s.bit_count()==k)/comb(4,k) for k in range(5)]

fs=json.loads(Path(__file__).with_name('cert.json').read_text())['factors']
ids=[49,51,58,59] # zero-based
columns=[moments(fs[i]) for i in ids]+[[Q(-1,2)**k for k in range(5)]]
A=list(map(list,zip(*columns)))
for f in [Q('0.747363352'),Q('0.747363352581466195')]:
    b=[(2*f-1)**k for k in range(5)]
    weight=solve(A,b)
    assert all(w>0 for w in weight) and sum(weight)==1
    assert [sum(a*w for a,w in zip(r,weight)) for r in A]==b
    assert f**4>Q(4,16)
    print('f =',f,'weights =',[float(w) for w in weight])
    print('exact_weights', [str(w) for w in weight])
print('PASS rank-five, 4×256 Pauli words, all 5 exact symmetrised moment equations for both targets')
