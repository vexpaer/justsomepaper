#!/usr/bin/env python3
"""Exact finite checks for the revised triangulation and RVB manuscript."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import Counter
import sympy as sp

def psi(weights):
    z,y,x=sorted(weights)
    if (x+y)*z<=x*y:
        return x+y
    return F((x*y+y*z+x*z)**2,4*x*y*z)

def graph_icos():
    E=set()
    for i in range(1,6):
        j=i%5+1
        E.update(tuple(sorted(e)) for e in [(0,i),(i,j),(i,i+5),(i,j+5),(i+5,j+5),(11,i+5)])
    T=[t for t in combinations(range(12),3) if all(e in E for e in combinations(t,2))]
    return sorted(E),T

def geometry_checks():
    E,T=graph_icos()
    assert len(E)==30 and len(T)==20
    I=Counter(e for t in T for e in combinations(t,2))
    assert set(I)==set(E) and all(v==2 for v in I.values())
    maximum=0
    for mask in range(1,1<<11):
        f=lambda v:(mask>>v)&1
        e=sum(f(i)!=f(j) for i,j in E)
        t=sum(len({f(i) for i in h})==2 for h in T)
        assert e==t
        maximum=max(maximum,e)
    assert maximum==20
    profiles={}
    maxcut=0;graphexp=0
    for c0 in product(range(3),repeat=11):
        c=(0,)+c0
        t=sum(len({c[i] for i in h})==3 for h in T)
        e=[0,0,0];b=[0,0,0]
        for i,j in E:
            if c[i]!=c[j]:
                e[c[i]+c[j]-1]+=1
        for h in T:
            s={c[i] for i in h}
            if len(s)==2:
                b[sum(s)-1]+=1
        assert all(2*x==2*y+t for x,y in zip(e,b))
        maxcut=max(maxcut,sum(e)); graphexp=max(graphexp,psi(e))
        if t:
            profiles.setdefault((tuple(sorted(e)),t),c)
    assert maxcut==27 and graphexp==F(81,4) and len(profiles)==303
    explicit=(0,0,1,2,1,2,1,2,0,1,0,2)
    assert profiles[(9,9,9),14]==explicit
    # Proper 4-coloring certificate.
    four=list(range(12))
    four[0]=0
    adj={i:{b if i==a else a for a,b in E if i in (a,b)} for i in range(12)}
    def color(i):
        if i==12:return True
        for p in range(4):
            if all(four[j]!=p for j in adj[i] if j<i):
                four[i]=p
                if color(i+1):return True
        return False
    assert color(1) and all(four[i]!=four[j] for i,j in E)
    equality=[]
    for (weights,t) in profiles:
        a=F(14,81*t)
        if a>=F(1,max(weights)):continue
        cert=psi([1-a*w for w in weights])
        assert cert<=2
        if cert==2:equality.append((weights,t))
    assert equality==[((9,9,9),14)]
    print("Icosahedron: 2047 cuts, 177147 partitions, 303 exact positive-rainbow profiles: PASS")

def exact_formula_checks():
    a=(2-sp.sqrt(3))/4
    x=1-a;y=1-2*a
    assert sp.simplify((2*x+y)**2/(4*x)-2)==0
    assert sp.simplify(1/(1-a)-(8-4*sp.sqrt(3)))==0
    assert 97**2>3*56**2
    # Ceiling comparison margins at endpoints, raised to integer powers.
    assert 5**9>35**4 and 3**9>11**4
    # Both live for larger D by the stronger elementary gap inequalities:
    # 5^(1/4) > 1.48, sqrt(2) < 1.42; 3^(1/4) > 1.31, 2^(1/6) < 1.13.
    assert F(148,100)**4<5 and F(142,100)**2>2 and 25*F(6,100)>1
    assert F(131,100)**4<3 and F(113,100)**6>2 and 9*F(18,100)>1
    print("Six-merge constant and finite ceiling comparisons: PASS")

def koszul_checks():
    t=sp.symbols("t",nonzero=True)
    M=[sp.Matrix(3,3,lambda j,k:sp.LeviCivita(i,j,k)+(t if i==j==k==2 else 0)) for i in range(3)]
    assert M[2].det()==t
    A,B=[M[2].inv()*M[i] for i in (0,1)]
    K=sp.diag(-1/t,-1/t,2/t)
    assert sp.simplify(A*B-B*A-K)==sp.zeros(3)
    assert K.det()==2/t**3
    # Direct finite exterior matrix for one copy; the proof handles all powers.
    W=sp.zeros(9)
    for i,j,k,u,v in product(range(3),repeat=5):
        W[3*v+j,3*u+k]+=M[i][j,k]*sp.LeviCivita(v,i,u)
    assert W.det()==2
    assert tuple((3**n)**2//(3**n-1)+1 for n in (2,6))==(11,731)
    print("RVB slice determinant, commutator, finite Koszul matrix: PASS")

if __name__=="__main__":
    geometry_checks()
    exact_formula_checks()
    koszul_checks()
