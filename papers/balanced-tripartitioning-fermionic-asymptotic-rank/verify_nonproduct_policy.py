#!/usr/bin/env python3
"""Exact directed replay. No optimization, floating-point judgments, or dependencies."""
from functools import lru_cache
from math import comb,prod
from pathlib import Path
import json
from verify_shape_conditioned import (
    SCALE, add, averaged, ceildiv, fmt, key, log2, ratio, shapes, sub, above,
)

POLICY=json.loads(Path(__file__).with_name('nonproduct_policy.json').read_text())

def symkey(x,u,r):
    v=tuple(sorted(zip(x,u)))
    return min(v,tuple(sorted((a,a-b) for a,b in v))) if 2*r==sum(x) else v

@lru_cache(None)
def val(x):
    s=sum(x)
    if x[0]==0:
        l,h=log2(comb(s,x[1]))
        return (l//12,ceildiv(h,12))
    r,ws,factors=POLICY[key(x)]
    assert 0<r<=s-r
    assert all(type(i) is int and i>0 for i in ws)
    assert all(type(i) is int and i>0 for i in factors.values())
    modes=[([0]*(a+1),[0]*(a+1)) for a in x]
    orbits={}
    reward=[]; reference=[]; arity=0
    for i in range(min(x[0],r)+1):
        for j in range(max(0,r-i-x[2]),min(x[1],r-i)+1):
            u=i,j,r-i-j
            z=symkey(x,u,r)
            if z not in orbits: orbits[z]=len(orbits)
            q=ws[orbits[z]]
            p=prod(comb(a,b) for a,b in zip(x,u))
            rr=p*prod(factors[f'{a}:{min(b,a-b) if 2*r==s else b}'] for a,b in zip(x,u))
            for b,(pp,qq) in zip(u,modes):
                pp[b]+=p; qq[b]+=q
            v=tuple(sorted(a-b for a,b in zip(x,u)))
            reward.append((q,add(val(tuple(sorted(u))),val(v))))
            reference.append((q,rr))
            arity+=1
    assert len(ws)==len(orbits)
    T=sum(q for q,_ in reference)
    R=sum(rr for _,rr in reference)
    P=comb(s,r)
    assert T==sum(q for q,_ in reward) and arity==len(reference)
    for a,(pp,qq) in zip(x,modes):
        assert sum(pp)==P and sum(qq)==T
        for j,p in enumerate(pp):
            assert p==(comb(a,j)*comb(s-a,r-j) if 0<=r-j<=s-a else 0)
    pm=averaged([(q,log2(q*P,T*p)) for pp,qq in modes for p,q in zip(pp,qq) if q],3*T)
    pc=averaged([(q,log2(q*R,T*rr)) for q,rr in reference],T)
    return sub(sub(averaged(reward,T),pm),pc)

def block(s):
    ans=[]
    for a,b,c in shapes(s):
        mult=1 if a==c else 3 if a==b or b==c else 6
        ans.append((mult*comb(s,a)*comb(s-a,b),val((a,b,c))))
    assert sum(w for w,_ in ans)==3**s
    return averaged(ans,s*3**s)

def witness_not_product():
    from fractions import Fraction
    x=(5,5,5)
    r,w,_=POLICY[key(x)]
    assert r==7
    poly={(0,0,0):1}
    def times(terms):
        out={}
        for u,c in poly.items():
            for axis,sgn in terms:
                v=list(u);v[axis]+=1;v=tuple(v)
                out[v]=out.get(v,0)+sgn*c
        return out
    for a,b in [(0,1),(1,2),(2,0)]*2:
        poly=times([(a,1),(b,-1)])
    poly=times([(j,1) for j in range(3)])
    assert all(not c or all(z<=5 for z in u) for u,c in poly.items())
    orbits={}
    prod_ratio=Fraction(1)
    for i in range(6):
        for j in range(max(0,r-i-5),min(5,r-i)+1):
            u=i,j,r-i-j
            z=symkey(x,u,r)
            if z not in orbits: orbits[z]=len(orbits)
            prod_ratio*=Fraction(w[orbits[z]],prod(comb(5,z) for z in u))**poly.get(u,0)
    assert 0<prod_ratio<1

def run():
    h=add(log2(3),(-ceildiv(2*SCALE,3),-(2*SCALE//3)))
    for d,num in {3:10551899534,4:10544171099,5:10527841149,
                  6:10517827200,7:10513595219,8:10512959022}.items():
        b=add((SCALE,SCALE),ratio(val((d,d,d)),log2(comb(3*d,d))))
        above(b,num,10**10)
        print('fixed',d,fmt(b))
    bb=block(16)
    coeff=add(h,bb)
    exp=add((SCALE,SCALE),ratio(bb,h))
    above(coeff,9608531114661,10**13)
    above(exp,104634375528,10**11)
    print('iid 16',fmt(coeff),fmt(exp))
    witness_not_product()
    print('non-product cross-ratio, all exact comparisons, and all hypergeometric marginals passed')
if __name__=='__main__':run()
