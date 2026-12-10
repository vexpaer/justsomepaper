"""Exact rational checks of the signed-minor identity."""
from itertools import combinations
from fractions import Fraction as F

def det(A):
    A=[list(map(F,row)) for row in A]; n=len(A); p=F(1)
    for i in range(n):
        j=next((j for j in range(i,n) if A[j][i]),None)
        if j is None: return F(0)
        if j!=i: A[i],A[j]=A[j],A[i]; p=-p
        a=A[i][i]; p*=a
        for j in range(i+1,n):
            h=A[j][i]/a
            for k in range(i+1,n): A[j][k]-=h*A[i][k]
    return p

for d in range(3,9):
    for r in range(1,d):
        A=[[j**i for j in range(1,d+1)] for i in range(r)]
        G=[[sum(a*b for a,b in zip(x,y)) for y in A] for x in A]
        g=det(G)
        P=[[F(0)]*d for _ in range(d)]
        for S in combinations(range(d),r+1):
            v=[(-1)**j*det([[row[k] for k in S if k!=s] for row in A])
               for j,s in enumerate(S)]
            assert all(v)
            assert all(sum(row[j]*x for j,x in zip(S,v))==0 for row in A)
            for i,x in zip(S,v):
                for j,y in zip(S,v): P[i][j]+=x*y/g
        assert sum(P[i][i] for i in range(d))==d-r
        assert all(sum(P[i][k]*P[k][j] for k in range(d))==P[i][j]
                   for i in range(d) for j in range(d))
        assert all(not sum(row[k]*P[k][j] for k in range(d)) for row in A for j in range(d))
print("Signed-minor decomposition: 27 rational Vandermonde projectors, all exact.")

for r in range(1,21):
    d=4*r**3
    lam_lo=F(d,d-r)
    tv=F(1,2)*(r*F(1,d)+(d-r)*(F(1,d-r)-F(1,d)))
    assert tv==F(r,d) and lam_lo==1/(1-tv)
    m=d//(2*r)
    assert F(d,4*r)<=m<=F(d,2*r)
print("Fourier-complement examples: 20 exact distance/spectral checks.")
