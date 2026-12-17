"""Exact finite arithmetic behind the dyadic square-determinant orbit proof."""
from itertools import product
from math import gcd
def I(j): return 2**(min(j,3)-1)
def val2(n): return (n&-n).bit_length()-1
def matmul(A,B,m):
    a,b,c,d=A;e,f,g,h=B
    return ((a*e+b*g)%m,(a*f+b*h)%m,(c*e+d*g)%m,(c*f+d*h)%m)
counts=0
for h in (1,2,3):
    m=2**h
    units=list(range(1,m,2))
    squares={u*u%m for u in units}
    subgroup=[(a,b,c,d) for a,b,c,d in product(range(m),repeat=4)
              if (a*d-b*c)%m in squares]
    prim={(a,b) for a,b in product(range(m),repeat=2) if (a|b)&1}
    expected={(a*x%m,a*y%m,b*x%m,b*y%m)
              for a,b in prim for x,y in prim if (a*x+b*y)%m==0}
    orbits=[]
    for x in units:
        orbit=set()
        for g in subgroup:
            a,b,c,d=g
            inv=pow((a*d-b*c)%m,-1,m)
            orbit.add(matmul(matmul(g,(0,x,0,0),m),
                             tuple(k*inv%m for k in (d,-b,-c,a)),m))
        assert not any(orb & orbit for orb in orbits)
        orbits.append(orbit)
    assert len(orbits)==I(h) and set.union(*orbits)==expected
    for j,v in enumerate(units):
        assert {tuple(v*y%m for y in e) for e in orbits[0]}==orbits[j]
        counts+=len(orbits[0])
print(counts,"rank-one nilpotent Fourier-orbit checks")

nactions=nratios=nchars=norbits=0
last={}
for a in range(5,10):
    q=2**a
    wlist=list(range(1,q,8))
    e=2**(a-2)
    mapexp={sig*pow(5,j,q)%q:(sig,j) for sig in (1,-1) for j in range(e)}
    assert len(mapexp)==q//2
    remain=set(range(2,q,2))
    tests=[]
    while remain:
        t=min(remain);k=val2(t)
        orbit=set();ratios=set()
        for v in range(q):
            f=(1+v*t)%q
            g=pow(f,-1,q)
            for w in wlist:
                y=w*t*g%q;orbit.add(y);nactions+=1
                if y==t:ratios.add(f)
        assert orbit<=remain;remain-=orbit
        assert orbit=={x for x in range(2,q,2) if val2(x)==k
                       and (x>>k)%(2**min(3,k,a-k))==(t>>k)%(2**min(3,k,a-k))}
        power=max(3,k)
        assert ratios==set(range(1,q,2**power))
        tests.append([mapexp[z] for z in ratios]);nratios+=len(ratios);norbits+=1
    vert=[mapexp[w] for w in wlist]
    def trivial(l,chars):return all((sign<0)*(e//2)+l*j==0 or
                                       ((sign<0)*(e//2)+l*j)%e==0 for sign,j in chars)
    cur={}
    for l in range(e):
        conductor=2 if not l else a-val2(l)
        assert 2<=conductor<=a
        got=1+trivial(l,vert)+sum(trivial(l,z) for z in tests)
        need=1+4*(conductor<=3)+sum(I(a-k) for k in range(max(3,conductor),a))
        assert got==need
        assert cur.get(conductor,got)==got;cur[conductor]=got
        nchars+=1
    for b,prior in last.items():
        assert cur[b]-prior==I(min(3,a-b))
    last=cur
print(f"PASS {norbits} slope orbits from {nactions} actions, {nratios} ratios, "
      f"{nchars} exact odd-character endomorphism counts")
