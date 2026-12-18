#!/usr/bin/env python3
"""Exact replay of the all-order local laws. Requires numpy, no solver."""
from fractions import Fraction
from itertools import product
from math import comb, perm
from random import Random
import numpy as np

def coeffs(A, B, m, d):
    n, dim = len(B), len(A)
    eye = np.eye(dim, dtype=object)
    zero = np.zeros((dim, dim), dtype=object)
    def step(arr, i):
        ret = [zero.copy() for _ in range(d+1)]
        for j, mat in enumerate(arr):
            ret[j] += A @ mat @ A
            if j+1 <= d:
                ret[j+1] += A @ mat @ B[i] + B[i] @ mat @ A
            if j+2 <= d:
                ret[j+2] += B[i] @ mat @ B[i]
        return ret
    def accumulate(lhs, rhs):
        for i in range(d+1):
            lhs[i] += rhs[i]
    wr = [eye.copy()] + [zero.copy() for _ in range(d)]
    wor = {0: [mat.copy() for mat in wr]}
    for _ in range(m):
        nex = [zero.copy() for _ in range(d+1)]
        nn = {}
        for i in range(n):
            accumulate(nex, step(wr,i))
            for mask, mats in wor.items():
                if mask >> i & 1:
                    continue
                mask2 = mask | (1 << i)
                if mask2 not in nn:
                    nn[mask2] = [zero.copy() for _ in range(d+1)]
                accumulate(nn[mask2], step(mats,i))
        wr, wor = nex, nn
    total = [zero.copy() for _ in range(d+1)]
    for mats in wor.values():
        accumulate(total,mats)
    return [Fraction(int(np.trace(x)),n**m)-Fraction(int(np.trace(y)),perm(n,m))
            for x,y in zip(wr,total)]

def K(m,a,b):
    return sum((m-int(r%2==0))*a**r*b**(2*m-2-r) for r in range(2*m-1))

def check_hessian_and_quartic():
    rng=Random(20261218)
    checked=0
    for n,m in [(3,2),(3,3),(4,3),(4,4),(5,3),(5,5),(6,4),(6,6)]:
        for trial in range(12):
            flat=trial<8
            a=[2,-2,3,-3] if flat else [3,2,-2,0]
            A=np.diag(np.array(a,dtype=object))
            B=[]
            for _ in range(n-1):
                X=np.zeros((4,4),dtype=object)
                for j in range(4):
                    for k in range(j+1):
                        if not flat or a[k]+a[j]==0:
                            X[j,k]=X[k,j]=rng.randint(-3,3)
                B.append(X)
            B.append(-sum(B))
            p=coeffs(A,B,m,5)
            h=Fraction(sum(int(X[j,k])**2*K(m,a[j],a[k]) for X in B
                           for j,k in product(range(4),repeat=2)),n*(n-1))
            assert p[:3]==[0,0,h]
            if flat:
                expected=Fraction(0)
                for ids,r in [([0,1],2),([2,3],3)]:
                    C=[X[np.ix_(ids,ids)] for X in B]
                    S=[X@X for X in C]
                    G=sum(S)
                    var=n*sum(int(np.trace(X@X)) for X in S)-int(np.trace(G@G))
                    expected+=Fraction(comb(m,2)*r**(2*m-4)*var,n*n*(n-1))
                assert p==[0,0,0,0,expected,0]
            checked+=1
    for m in range(2,31):
        for a,b in product(range(-12,13),repeat=2):
            assert (K(m,a,b)==0 if a==-b else K(m,a,b)>0)
    return checked,29*25**2

def count_walks(n,m):
    dist={((v,0),v):1 for v in range(n)}
    # Keep counts by start, current vertex, and used labels.
    for step in range(m):
        nex={}
        for ((v,mask),start), val in dist.items():
            for edge,dest in [(v,(v+1)%n),((v-1)%n,(v-1)%n)]:
                if mask>>edge&1:
                    continue
                key=((dest,mask|1<<edge),start)
                nex[key]=nex.get(key,0)+val
        dist=nex
    return sum(dist.values())

def check_cycles():
    checked=0
    for n in range(3,24):
        for m in range(3,n+1):
            assert count_walks(n,m)==2*n
            r=Fraction(2**(m-1)*perm(n,m), n**m)
            if n==m or (n==m+1 and m>=9):
                assert r<1
            checked+=1
    assert Fraction(2**4*perm(5,5),5**5)==Fraction(384,625)
    assert Fraction(2**8*perm(10,9),10**9)<1
    return checked

def check_radius():
    rng=Random(61418)
    count=0
    for m in range(2,7):
        n=m+1
        M=100*m
        A=M*np.eye(3,dtype=object)
        for _ in range(5):
            B=[]
            for i in range(n-1):
                X=np.zeros((3,3),dtype=object)
                for j in range(3):
                    for k in range(j+1):
                        X[j,k]=X[k,j]=rng.randint(-1,1)
                B.append(X)
            B.append(-sum(B))
            # Frobenius/operator upper via max row sum of real symmetric B.
            L=max(int(sum(abs(v) for v in row)) for mat in B for row in mat)
            x=Fraction(L,M)
            assert x<=Fraction(1,5*m)
            assert (2+x)**2*(1+x)**(2*m-4)-4 <= Fraction(2*n,n-1)
            p=coeffs(A,B,m,2*m)
            assert sum(p)>0
            count+=1
    return count

if __name__=="__main__":
    q,k=check_hessian_and_quartic()
    print(f"Exact trace-polynomial recurrences: {q}; scalar Hessian kernel grids: {k}")
    print(f"Cycle walk recurrence: {check_cycles()}; certified small tuples: {check_radius()}")
