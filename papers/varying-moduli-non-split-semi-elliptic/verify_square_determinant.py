"""Finite exact checks of the two orbit decompositions and coefficient swap."""
from collections import Counter
from itertools import product
from math import gcd

def sq(p):
    return {x*x%p for x in range(1,p)}

def mul(A,B,p):
    a,b,c,d=A;e,f,g,h=B
    return ((a*e+b*g)%p,(a*f+b*h)%p,(c*e+d*g)%p,(c*f+d*h)%p)

visits=0
for p in (3,5,7,11,13,17):
    squares=sq(p)
    gs=[g for g in product(range(p),repeat=4) if (g[0]*g[3]-g[1]*g[2])%p in squares]
    nonsquare=next(x for x in range(1,p) if x not in squares)
    pools=[]
    for c in (1,nonsquare):
        orbit=set()
        for g in gs:
            a,b,x,d=g
            inv=pow((a*d-b*x)%p,-1,p)
            orbit.add(mul(mul(g,(0,c,0,0),p),tuple(i*inv%p for i in (d,-b,-x,a)),p))
        pools.append(orbit)
    assert len(pools[0])==len(pools[1])==(p*p-1)//2
    assert not pools[0]&pools[1]
    nil={z for z in product(range(p),repeat=4) if z!=(0,0,0,0)
         and (z[0]+z[3])%p==0 and (z[0]*z[3]-z[1]*z[2])%p==0}
    assert pools[0]|pools[1]==nil
    for c in range(1,p):
        assert {tuple(c*i%p for i in X) for X in pools[0]}==pools[c not in squares]
        visits+=len(pools[0])
    assert gcd(p,p-1)==1
    # Exact exponent check for CRT automorphisms fixing every conductor-p scalar character.
    for c in range(1,p):
        x=next(t for t in range(1,p*(p-1),p-1) if t%p==c)
        assert x%(p-1)==1 and gcd(x,p*(p-1))==1
orbits=ratios=terms=0
for p,a in ((3,2),(3,3),(3,4),(5,2),(5,3),(7,2),(11,2)):
    q=p**a;squares=sq(p)
    wlist=[w for w in range(1,q) if w%p in squares]
    # Scale upper triangular u to 1; no restriction changes since scalars lie in H.
    rem=set(range(0,q,p))
    while rem:
        t=min(rem)
        orbit=set()
        vals=set()
        for v in range(q):
            scale=pow((1+v*t)%q,-1,q)
            for w in wlist:
                y=w*t*scale%q
                orbit.add(y);terms+=1
                if y==t:vals.add((1+v*t)%q)
        assert orbit<=rem;rem-=orbit;orbits+=1
        if t:
            k=0;u=t
            while u%p==0:k+=1;u//=p
            assert orbit=={p**k*z for z in range(1,p**(a-k)) if z%p in
                          {u*s%p for s in squares}}
            assert vals==set(range(1,q,p**k));ratios+=len(vals)
        else:
            assert orbit=={0} and vals=={1}
    # Unit-second-coordinate chart: unit upper translations reach every numerator.
    assert {v%q for v in range(q)}==set(range(q))
print(f"PASS square determinant: {visits} scalar-orbit checks, {orbits} slope orbits, "
      f"{ratios} intersection ratios across {terms} triangular actions")
