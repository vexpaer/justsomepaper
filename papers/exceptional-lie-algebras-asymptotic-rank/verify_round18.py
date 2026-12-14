#!/usr/bin/env python3
"""Exact root-orbit and rational-log certificates for the revised manuscript."""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import factorial, prod

def dot(x,y): return sum(a*b for a,b in zip(x,y))
def neg(x): return tuple(-a for a in x)
def scale(t,x): return tuple(t*a for a in x)
def plus(x,y): return tuple(a+b for a,b in zip(x,y))
def basis(n,i): return tuple(int(j==i) for j in range(n))
def pair_roots(n):
    return {plus(scale(2*s,basis(n,i)),scale(2*t,basis(n,j)))
            for i,j in combinations(range(n),2) for s,t in product((-1,1),repeat=2)}
def roots(name):
    if name=='G2':
        p=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
        return set(p)|{neg(x) for x in p}, lambda x:(x[0],), 2
    if name=='F4':
        r=pair_roots(4)|set(product((-1,1),repeat=4))|{scale(s*2,basis(4,i)) for i in range(4) for s in (-1,1)}
        a=(0,2,-2,0); rank=4
    else:
        r=pair_roots(8)|{v for v in product((-1,1),repeat=8) if prod(v)==1}
        rank=int(name[1]); a=(1,-1,-1,-1,-1,-1,-1,1)
        if rank<8: r={x for x in r if x[6]+x[7]==0}
        if rank<7: r={x for x in r if x[5]+x[7]==0}
    assert a in r and neg(a) in r
    return r,lambda x:plus(scale(dot(a,a),x),scale(-dot(x,a),a)),rank

def data(name):
    r,f,rank=roots(name); dim=len(r)+rank; z=f((0,)*len(next(iter(r))))
    g=defaultdict(set)
    for x in r:g[f(x)].add(x)
    assert len(g[z])==2
    s={t for t in g if t!=z and len(g[t])==1}
    d={t for t in g if t!=z and len(g[t])==2}
    assert g.keys()==s|d|{z}
    o=defaultdict(set)
    o['000'].add((z,z,z))
    for t in s|d: o['011' if t in s else '022'].add(tuple(sorted((z,t,neg(t)))))
    for x,y in product(r,repeat=2):
        v=neg(plus(x,y))
        if v not in r:continue
        e=tuple(sorted((f(x),f(y),f(v))))
        if z in e:continue
        n=sum(t in d for t in e)
        assert n in (0,2)
        o['111' if n==0 else '122'].add(e)
    assert all(t in g for es in o.values() for e in es for t in e)
    return dim,z,s,d,o

def log0(x, terms=24):
    assert 1<=x<=2
    t=(x-1)/(x+1)
    v=2*sum((t**(2*k+1)/F(2*k+1) for k in range(terms)),F(0))
    rem=2*t**(2*terms+1)/((2*terms+1)*(1-t*t))
    return v,v+rem
log2=log0(F(2))
def log(x):
    j=0
    while x<1:x*=2;j-=1
    while x>2:x/=2;j+=1
    a,b=log0(x)
    l,h=log2 if j>=0 else log2[::-1]
    return a+j*l,b+j*h

def certificate(v, w, threshold):
    dim,z,s,d,o=v
    total=sum(w.values()); P=defaultdict(F)
    exponent=F()
    for k,es in o.items():
        a=F(3,2) if k=='022' else F(3,4) if k=='122' else F()
        for e in es:
            q=w.get(e,F(0))/total
            exponent+=q*a
            for t in e:P[t]+=q/3
    assert sum(P.values())==1
    lower=exponent*log2[0]-sum((q*log(q)[1] for q in P.values() if q),F())
    assert lower>log(threshold)[1], (dim,threshold)
    return len(w),exponent

thresholds={'E6': F(767,10),'E7':F(1323,10),'E8':F(2504,10)}
weights={'E6':(100,87,226),'E7':(100,137,246),'E8':(10,18,29)}
counts={'G2':(14,2,4,0,4),'F4':(52,18,14,20,54),'E6':(78,30,20,40,90),
        'E7':(133,60,32,160,240),'E8':(248,126,56,672,756)}
for name, expected in counts.items():
    v=data(name); dim,z,s,d,o=v
    assert (dim,len(s),len(d),len(o['111']),len(o['122']))==expected
    if name in weights:
        a,b,c=weights[name]; f=lambda t:a if t==z else b if t in s else c
        w={e:F(6,prod(factorial(n) for n in Counter(e).values()))*prod(map(f,e))
           for es in o.values() for e in es}
        target=thresholds[name]
        assert sum(w.values())>0
    else:
        deg=Counter(t for e in o['122'] for t in e)
        b=F(7,10) if name=='G2' else F(1,4)
        e_mass=1-b
        w={e:e_mass/len(o['122']) for e in o['122']}
        assert len({deg[t] for t in s})==1
        for e in o['022']:
            u=next(t for t in e if t!=z)
            w[e]=F(2,len(d))-e_mass*deg[u]/len(o['122'])
        assert sum(w.values())==1 and min(w.values())>0
        target=F(1514,100) if name=='G2' else F(522,10)
    size,exponent=certificate(v,w,target)
    print(f'{name}: dim={dim}; orbit counts {expected[3:]}; {size} weighted orbits; exact certificate > {target}; wire exponent={exponent}')
