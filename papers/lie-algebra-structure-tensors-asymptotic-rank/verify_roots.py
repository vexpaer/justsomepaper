#!/usr/bin/env python3
"""Exact checks of the root occupancy witnesses and scalar comparison bounds."""
from fractions import Fraction as F
from itertools import combinations, permutations, product
from collections import Counter
from math import isqrt

def unit(n,i,s=1): return tuple(s*(i==j) for j in range(n))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def D(n,sc=1):
    return {add(unit(n,i,s*sc),unit(n,j,t*sc))
            for i,j in combinations(range(n),2) for s,t in product([-1,1],repeat=2)}
def axes(n,sc=1): return {unit(n,i,s*sc) for i in range(n) for s in (-1,1)}
def A(n): return {add(unit(n+1,i),unit(n+1,j,-1)) for i,j in permutations(range(n+1),2)}
def E8(): return D(8,2)|{v for v in product([-1,1],repeat=8) if v.count(-1)%2==0}
def norm(v): return sum(x*x for x in v)
def witness(name,R,count):
    assert len(R)==count
    zero=(0,)*len(next(iter(R)))
    root_lens=sorted(set(map(norm,R)))
    uniform=Counter({j:F(0) for j in R|{zero}})
    root_n=Counter(map(norm,R))
    def add_opposite(weight,roots):
        uniform[zero]+=weight/3
        for a in roots: uniform[a]+=weight*2/(3*len(roots))
    def add_triples(weight,lengths):
        if not weight: return
        occ=Counter()
        for a,b in product(R,repeat=2):
            c=neg(add(a,b))
            if c in R and tuple(sorted(map(norm,(a,b,c))))==lengths: occ[a]+=1
        assert occ
        den=sum(occ.values())
        for a,k in occ.items(): uniform[a]+=weight*k/den
    if name=='A1': add_opposite(F(1),R)
    elif name in ('B2','C2'):
        s,l=root_lens
        add_opposite(F(1,3),{v for v in R if norm(v)==l})
        add_triples(F(2,3),(s,s,l))
    else:
        z=F(3,count+1)
        add_opposite(z,R)
        if name[0] in ('B','C'):
            s,l=root_lens
            sf=F(root_n[s],count)
            mix=F(3,2)*sf if name[0]=='B' else 3*(1-sf)
            g=l if name[0]=='B' else s
            assert 0<=mix<=1
            add_triples((1-z)*mix,(s,s,l))
            add_triples((1-z)*(1-mix),(g,g,g))
        else:
            for g in root_lens: add_triples((1-z)*F(root_n[g],count),(g,g,g))
    assert set(uniform.values())=={F(1,count+1)}, (name,uniform)
    # Independent check of injective integer codes on this finite model.
    codec=lambda a:sum(t*11**i for i,t in enumerate(a))
    assert len(set(map(codec,R|{zero})))==count+1

systems={f'A{n}':(A(n),n*(n+1)) for n in range(1,13)}
for n in range(2,13):
    systems[f'B{n}']=(D(n)|axes(n),2*n*n)
    systems[f'C{n}']=(D(n)|axes(n,2),2*n*n)
    if n>=4: systems[f'D{n}']=(D(n),2*n*(n-1))
systems.update(G2=(set(permutations((1,-1,0)))|set(permutations((2,-1,-1)))|set(permutations((-2,1,1))),12),
               F4=(D(4,2)|axes(4,2)|set(product([-1,1],repeat=4)),48),
               E8=(E8(),240),E7=({a for a in E8() if a[6]+a[7]==0},126),
               E6=({a for a in E8() if a[6]+a[7]==a[5]+a[7]==0},72))
for name,(R,count) in systems.items():witness(name,R,count)
for b in range(4,10001): assert (b-1)**9>b**7
assert 3**4*F(9,64)**3 > F(2,3)**4  # equivalent to 3(9/64)^(3/4)>2/3
assert 2**13>3**2*5**4
for n in range(12,26):
    a=n//3; b=n-2*a
    assert 3**4*(a*a*b)**3>(n*(n-1)//2)**4
for m in range(10,16):
    a=(2*m+1)//3; b=m-a
    assert 3**4*(2*a*a*b)**3>(m*(2*m+1))**4
assert (3**4)*(F(26,3)*8*8)**3 > F(26**2,2)**4
assert F(1,3)**5 * 30**9 > (16*33)**4
D0=10**17
def bounds(x):
    z=isqrt(isqrt(x.numerator*D0**4//x.denominator))
    return F(z,D0),F(z+1,D0)
theta=F(7,32)
u0,u0h=bounds(theta**9); u1,u1h=bounds((1-theta)**9)
B3,_=bounds((theta*(1-theta)**2)**9)
assert 4*B3>((1-u0-u1)**2)*(u0h+u1h)*F('0.7714')**3
print(f'{len(systems)} exact root distributions, 9997 split inequalities, and 23 scalar bounds: PASS')
