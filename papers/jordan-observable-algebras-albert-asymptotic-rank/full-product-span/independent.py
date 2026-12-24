#!/usr/bin/env python3
"""Independent integral core determinant and structural star products."""
from itertools import product

def bareiss(A):
    A=[r[:] for r in A]; n=len(A); sign=1; prev=1
    for k in range(n-1):
        pivot=next((i for i in range(k,n) if A[i][k]),None)
        if pivot is None:return 0
        if pivot!=k:A[k],A[pivot]=A[pivot],A[k];sign=-sign
        p=A[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                num=A[i][j]*p-A[i][k]*A[k][j]
                v,r=divmod(num,prev);assert r==0
                A[i][j]=v
            A[i][k]=0
        prev=p
    return sign*A[-1][-1]
def mul(A,B):
    return [sum(a*b for a,b in zip(row,col)) for row in A for col in zip(*B)]
def zero(n):return [[0]*n for _ in range(n)]
def mk_core():
    q=1; n=6; values=[]
    for _ in range(120):
        q=(1664525*q+1013904223)&0xffffffff
        values.append(q%7-3)
    it=iter(values); matrices=[]
    for k in range(12):
        M=zero(n)
        if k%6<5:
            i=k%6+1;M[i][0]=1;M[0][i]=-1
        for u in range(1,n):
            for v in range(u+1,n):
                M[u][v]=next(it);M[v][u]=-M[u][v]
        matrices.append(M)
    return matrices[:6],matrices[6:]
S,T=mk_core()
D=bareiss([mul(a,b) for a,b in product(S,T)])
assert D and D%1009
print("Integral core determinant:",D,"mod1009:",D%1009)
for n in [2,3,4,5,6,7,8,9]:
    for eps in [1,-1]:
        if eps==-1 and n%2==0:continue
        L=[]
        for i in range(1,n):
            M=zero(n);M[i][0]=1;M[0][i]=eps;L.append(M)
        J=zero(n)
        if eps==1:
            for i in range(1,n):J[i][i]=1
        else:
            for i in range(1,n,2):J[i][i+1]=1;J[i+1][i]=-1
        L.append(J)
        d=bareiss([mul(a,b) for a,b in product(L,L)])
        assert d
        print("star",n,eps,"nonzero determinant",d)
