"""Exact finite audits for centroid profiles and the lifted moment identity.
The general argument is in paper.tex; modular examples are not used to prove it.
"""
from fractions import Fraction as F
from itertools import permutations, product
from collections import Counter
from math import prod

MOD=1009
def add(A,B):
    d=A[0];e=B[0]
    return d+e, A[1]|{tuple(i+d for i in x):v for x,v in B[1].items()}
def box(A,B):
    d,a=A;e,b=B
    return d*e,{tuple(i*e+j for i,j in zip(x,y)):u*v
           for x,u in a.items() for y,v in b.items()}
def ghz(n):return n,{(i,i,i):1 for i in range(n)}
def alt():
    return 3,{p:(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3))
              for p in permutations(range(3))}
def row_reduce(rows):
    piv={}
    for row in rows:
        row={i:v%MOD for i,v in row.items() if v%MOD}
        while row:
            i=min(row);v=row[i]
            if i not in piv:
                v=pow(v,-1,MOD)
                piv[i]={j:k*v%MOD for j,k in row.items()}
                break
            for j,k in piv[i].items():
                t=(row.get(j,0)-v*k)%MOD
                if t:row[j]=t
                elif j in row:del row[j]
    return len(piv)
def centroid(A):
    d,T=A
    rows=[]
    for x in product(range(d),repeat=3):
        for k in (1,2):
            R={}
            for j in range(d):
                a=list(x);a[0]=j
                b=list(x);b[k]=j
                R[x[0]*d+j]=T.get(tuple(a),0)
                R[k*d*d+x[k]*d+j]=-T.get(tuple(b),0)
            rows.append(R)
    return 3*d*d-row_reduce(rows)
for A,ca in [(alt(),1),(ghz(2),2),(add(alt(),ghz(1)),2),(add(ghz(1),ghz(2)),3)]:
    assert centroid(A)==ca
    for B,cb in [(ghz(2),2),(alt(),1)]:
        C=box(A,B)
        assert centroid(C)==ca*cb
print("Exact modular centroid ranks: 4 factors and 8 grouped test cases.")

# T = alternating cubic plus scalar, normalized with block sizes (3,1).
# Each term of alternating cubic has squared absolute coefficient 1/8;
# the unit block contributes 1/4.  The W catalyst has weight 1 under diag(1,-1).
T={p:F(1,8) for p in permutations(range(3))}
T[(3,3,3)]=F(1,4)
C={p:F(1,3) for p in [(1,0,0),(0,1,0),(0,0,1)]}
n=0
for k in range(3):
    for i,j in product(range(4),range(2)):
        a=sum(w for t,w in T.items() if t[k]==i)
        b=sum(w for t,w in C.items() if t[k]==j)
        c=sum(w*v for t,w in T.items() for s,v in C.items()
              if t[k]==i and s[k]==j)
        assert a==F(1,4) and c==a*b==F(1,8)+F(1-2*j,24)
        n+=1
assert {sum(1-2*j for j in s) for s in C}=={1}
print("Exact shifted marginal entries for reducible outer stabilizer:",n)

profile_checks=0
for k in range(3,320):
    D=9**k; ell=0
    while 9**ell<2*k:ell+=1
    J=max(0,k-1-ell)
    sizes=[9**j for j in range(1,J+1)]
    m=[D//(2*k*a) for a in sizes]
    assert sum(a*b for a,b in zip(sizes,m))<=D//2
    assert sum(a*b for a,b in zip(sizes,m))+D//9<D
    assert all((b+1)*(2*k*a)>=D for a,b in zip(sizes,m))
    profile_checks+=len(sizes)
for k in (4,5,6,7):
    profiles=set();D=9**k
    for a,b in product(range(7),repeat=2):
        v= D-D//9-9*a-81*b
        A=Counter({1:v,9:a,81:b,D//9:1})
        assert v>0 and sum(i*j for i,j in A.items())==D
        P=tuple(sorted((i,j) for i,j in A.items() if j))
        assert P not in profiles
        profiles.add(P)
        profile_checks+=1
print("Exact block-count/format checks:",profile_checks)
