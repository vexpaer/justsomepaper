"""Exact lattice count and subset-injectivity spot checks for subcritical spreads."""
from fractions import Fraction as F
from bisect import bisect_left as lb, bisect_right as ub
from itertools import product

def powers(p,q,N):
    out=[]
    a=1
    while a<=N:
        w=a
        while w<=N:
            out.append(w)
            w*=p
        a*=q
    assert len(set(out))==len(out)
    return sorted(out)

def ceil_log(x,p):
    i=0;z=F(1)
    while z<x:
        z*=p;i+=1
    while z/p>=x:
        z/=p;i-=1
    return i

def strip(a,p,q,u,v):
    def idx(s):
        return (1,range(-s,0)) if s>=0 else (-1,range(-s))
    sign,ind=idx(u)
    vertical=sign*sum(max(0,ceil_log(F(a)/F(q)**i,p)+v) for i in ind)
    sign,ind=idx(v)
    horizontal=sign*sum(max(0,ceil_log(F(a)/F(p)**j,q)) for j in ind)
    return vertical+horizontal

T=[(3,2,1,0),(3,2,-2,2),(3,2,2,-1),(2,3,1,-1),
   (5,2,2,0),(5,3,-1,1),(9,4,-1,1),(7,4,1,0)]
cases=0
for p,q,u,v in T:
    C=F(q)**u*F(p)**v
    assert 1<C<p
    ws=powers(p,q,3000000)
    for a in ws:
        if C*a>ws[-1]: break
        lo,hi=lb(ws,a),lb(ws,C*a)
        assert hi-lo==strip(a,p,q,u,v)
        is_smooth=F(C*a).denominator==1 and ws[lb(ws,C*a)]==C*a
        assert (ub(ws,C*a)-hi)==is_smooth
        cases+=1
print('Signed lattice strip spot checks:',cases)

cases=0
for p,q,u,v in T:
    C=F(q)**u*F(p)**v
    ws=powers(p,q,100000)
    d=(1+F(p)/C)/2
    assert 1<d and C*d<p
    for a in ws[::19]:
        if C*d*a>ws[-1]: break
        support=ws[lb(ws,a):ub(ws,C*d*a)]
        if q**len(support)>200000: continue
        sums={sum(d*w for d,w in zip(digits,support))
              for digits in product(range(q),repeat=len(support))}
        assert len(sums)==q**len(support)
        cases+=1
print('Joint-window exact injectivity spot checks:',cases)

for a in powers(3,2,50000):
    c=ceil_log(F(2*a),3)
    assert 2**(c-1)==2**(strip(a,3,2,1,0)-1)
print('Width two: exact endpoint factor and phase convention checked')
