#!/usr/bin/env python3
"""Exact finite regression tests, not a substitute for the unbounded proof."""
from itertools import product
from math import gcd
from collections import Counter

I=(1,0,0,1)
def mm(x,y,m):
    a,b,c,d=x; e,f,g,h=y
    return ((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
def power(x,k,m):
    r=I
    while k:
        if k&1:r=mm(r,x,m)
        x=mm(x,x,m); k//=2
    return r
def sl2(p,e):
    m=p**e
    # The first row is primitive. Solve the determinant equation using one unit.
    for a,b in product(range(m),repeat=2):
        if a%p:
            inv=pow(a,-1,m)
            for c in range(m):
                yield (a,b,c,((1+b*c)*inv)%m)
        elif b%p:
            inv=pow(b,-1,m)
            for d in range(m):
                yield (a,b,((a*d-1)*inv)%m,d)
def check_lifts():
    totals=Counter()
    for p,e in [(3,1),(3,2),(3,3),(5,1),(5,2),(7,1),(7,2),(11,1)]:
        m=p**e
        for g in sl2(p,e):
            if g==I or power(g,p,m)!=I:
                continue
            reduced=tuple(z%p for z in g)
            if reduced==I:
                assert e>=2
                assert all((z-i)%(p**(e-1))==0 for z,i in zip(g,I))
                totals['top']+=1
            else:
                if e>=2:
                    assert p==3 and (g[0]+g[3]+1)%m==0
                    a,b,c,d=g
                    fixed=sum((a*x+b*y-x)%m==0 and (c*x+d*y-y)%m==0
                              for x,y in product(range(m),repeat=2))
                    assert fixed==3
                    totals['nontrivial_mod_p_lifts']+=1
                else:
                    totals['prime_unipotent']+=1
    print("order-p matrix classification:",dict(totals))
    return sum(totals.values())

def character_norm_squared(points,k,l,p):
    # p=3: |c0+c1*w+c2*w^2|^2 exactly.
    assert p==3
    c=Counter((k*x+l*y)%p for x,y in points)
    a,b,d=[c[i] for i in range(3)]
    return a*a+b*b+d*d-a*b-a*d-b*d

def check_fibres():
    counts=Counter()
    for p in [3,5,7]:
        grid=list(product(range(p),repeat=2))
        for co in product(range(p),repeat=5):
            if not any(co): continue
            a,b,c,d,e=co
            fibres={i:[] for i in range(p)}
            for x,y in grid:
                fibres[(a*x*x+b*x*y+c*y*y+d*x+e*y)%p].append((x,y))
            for pts in fibres.values():
                assert len(pts)<=2*p
                counts[f'p={p}']+=1
                if p!=3: continue
                if len(pts)>5:
                    # Rank-one case, a nonzero character marginal has <=2 cells.
                    assert any(len({(u*x+v*y)%3 for x,y in pts})<=2
                               for u,v in grid if (u,v)!=(0,0))
                    counts['nine_marginal']+=1
                elif len(pts)==5:
                    # Equality forces uniform weights. Check an exact Fourier mismatch.
                    assert any(10*character_norm_squared(pts,u,v,3)!=25
                               for u,v in grid if (u,v)!=(0,0))
                    counts['nine_uniform']+=1
    print("quadratic level and boundary tests:",dict(counts))
    return counts

def check_group_arithmetic():
    checked=0
    for p in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97):
        for k in range(1,p,2):
            if (p-1)%k: continue
            # n odd, n=1 mod p, n|p^2-1 is a consequence of Sylow in SL2.
            for n in range(1,p*p,p):
                if not n%2 or (p*p-1)%n: continue
                h=n*p*k
                residual=h-2-n*(p-2)
                assert residual<h
                if n>1:
                    L=2+n*(p-2)
                    assert gcd(L,n)==1 and L>p*k and h%L!=0
                elif residual==0:
                    assert k==1
                checked+=1
    print("group-arithmetic cases:",checked)

if __name__=='__main__':
    check_lifts()
    check_fibres()
    check_group_arithmetic()
    print("PASS")
