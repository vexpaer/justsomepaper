#!/usr/bin/env python3
"""Independent exact matrix and path identity replay (integer-scaled)."""
from itertools import product, combinations
from fractions import Fraction as F
import random
from collections import Counter
rng=random.Random(121425)
# rational unit Bloch vectors with common norm 65 (Pythagorean pairs)
base=[(65,0,0),(0,65,0),(0,0,65),(39,52,0),(25,60,0),(33,56,0),(0,39,52)]
def matmul(A,B): return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def smith(n):
    V=[]
    for _ in range(n//2):
        v=list(rng.choice(base));rng.shuffle(v);v=tuple(v);V.extend([v,tuple(-x for x in v)])
    return V
checks=0; tests=0; path_count=0
for n in (6,8,10,12,14,16,18,20):
 for _ in range(5):
    V=smith(n);n=len(V)
    G=[[F(dot(a,b),65**2) for b in V] for a in V]
    C=[[F(1,2)*(1+G[i][j]) if i!=j else F(0) for j in range(n)] for i in range(n)]
    Q=[[x/F(n-2,2) for x in r]for r in C]; M=[[sum(F(v[i]*v[j],65**2) for v in V)for j in range(3)]for i in range(3)]
    I=[[F(int(i==j))for j in range(3)]for i in range(3)]
    ps=[None,Q]
    for g in range(2,7):ps.append(matmul(ps[-1],Q))
    q=F(2,n-2);Hs={}
    N=[[M[i][j]-2*I[i][j]for j in range(3)]for i in range(3)]
    Np=[I]
    for g in range(1,5):Np.append(matmul(Np[-1],N))
    for g in range(2,5):
        H=[[sum(Np[g-1-j][a][b]*(-2)**j for j in range(g))for b in range(3)]for a in range(3)]
        Hs[g]=H
        for i,j in product(range(n),repeat=2):
            k=sum(F(V[i][a]*V[j][b],65**2)*H[a][b] for a,b in product(range(3),repeat=2))
            assert ps[g][i][j]==F(1,n)+(-q)**g*(int(i==j)-F(1,n))+k/F((n-2)**g);checks+=1
        # Exact expansion of (1,1,g), retaining the trilinear term exactly.
        Hmat=[[sum(F(V[i][a]*V[j][b],65**2)*H[a][b]for a,b in product(range(3),repeat=2))for j in range(n)]for i in range(n)]
        FF=tr(matmul(M,M));J=tr(matmul(M,H));K=tr(matmul(matmul(M,M),H));A=(1-(-q)**g)*F((n-2)**g,n)
        extra=sum(G[i][j]**2*Hmat[i][j]for i,j in product(range(n),repeat=2))
        num=A*(n*n+FF-4*n)+2*K+extra-4*J
        exact=sum(Q[i][j]**2*ps[g][i][j]for i,j in product(range(n),repeat=2))
        assert num==exact*(n-2)**(g+2);checks+=1
    for a,b in [(2,2),(2,3)]:
        Ha,Hb=Hs[a],Hs[b];A=(1-(-q)**a)*F((n-2)**a,n);B=(1-(-q)**b)*F((n-2)**b,n)
        def h(i,j,H):return sum(F(V[i][k]*V[j][l],65**2)*H[k][l]for k,l in product(range(3),repeat=2))
        ma=[[h(i,j,Ha)for j in range(n)]for i in range(n)]
        mb=[[h(i,j,Hb)for j in range(n)]for i in range(n)]
        extra=sum(G[i][j]*ma[i][j]*mb[i][j]for i,j in product(range(n),repeat=2))
        num=A*B*n*n+A*tr(matmul(matmul(M,M),Hb))+B*tr(matmul(matmul(M,M),Ha))+tr(matmul(matmul(matmul(M,M),Ha),Hb))+extra-2*sum((A+ma[i][i])*(B+mb[i][i])for i in range(n))
        exact=sum(Q[i][j]*ps[a][i][j]*ps[b][i][j]for i,j in product(range(n),repeat=2))
        assert num==exact*(n-2)**(a+b+1);checks+=1
    tests+=1
# Independent path enumeration of all first and second collision probabilities on a loop-free weighted cycle.
n=5
C=[[int((i-j)%n in (1,n-1))for j in range(n)]for i in range(n)]
Q=[[F(c,2)for c in row]for row in C];P=[None,Q]
for j in range(2,7):P.append(matmul(P[-1],Q))
ev=list((a,b)for a in range(7)for b in range(a+2,7))
mom=[0,0];pairs=Counter()
for word in product(range(n),repeat=7):
    if any(not C[a][b]for a,b in zip(word,word[1:])):continue
    path_count+=1; active=[(a,b)for a,b in ev if word[a]==word[b]]
    mom[0]+=len(active);mom[1]+=len(active)*(len(active)-1)//2
    pairs.update(combinations(active,2))
assert path_count==5*2**6
assert F(mom[0],path_count)==sum((7-g)*tr(P[g])/n for g in range(2,7))
for (a,b),(x,y) in combinations(ev,2):
    ss=sorted({a,b,x,y})
    if len(ss)==3:
        A,B,D=ss;l,g=B-A,D-B;prob=sum(P[l][i][i]*P[g][i][i]for i in range(n))/n
    else:
        A,B,D,E=ss
        if b<x or y<a:
            l,g,s=B-A,E-D,D-B;prob=sum(P[l][i][i]*P[s][i][j]*P[g][j][j]for i,j in product(range(n),repeat=2))/n
        elif (a,b)==(A,E)or(x,y)==(A,E):
            l,g=B-A+E-D,D-B;prob=sum(P[l][i][i]*P[g][i][i]for i in range(n))/n
        else:
            l,g,s=B-A,D-B,E-D;prob=sum(P[l][i][j]*P[g][i][j]*P[s][i][j]for i,j in product(range(n),repeat=2))/n
    assert prob==F(pairs[( (a,b),(x,y) )],path_count);checks+=1
print(tests,"exact Bloch frames,",checks,"matrix/partition identities,",path_count,"cycle paths; all PASS")
