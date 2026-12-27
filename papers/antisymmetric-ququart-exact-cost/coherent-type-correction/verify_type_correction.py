#!/usr/bin/env python3
"""Exact, finite checks of the count-law algebra used in the proof."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb, factorial

def tv(a,b):
    return sum((abs(a.get(i,0)-b.get(i,0)) for i in set(a)|set(b)), F(0))/2

def shifted(a,u):
    return {tuple(x+y for x,y in zip(k,u)):v for k,v in a.items()}

def binom(n,p):
    return {(i,):comb(n,i)*p**i*(1-p)**(n-i) for i in range(n+1)}

def multinom(n,q):
    def types(m,r):
        if r==1:
            yield (m,)
        else:
            for i in range(m+1):
                for k in types(m-i,r-1):
                    yield (i,)+k
    out={}
    for k in types(n,len(q)):
        v=F(factorial(n))
        for i,p in zip(k,q): v*=p**i/factorial(i)
        out[k]=v
    return out

for n in range(51):
    for p in (F(1,5),F(1,2),F(4,7)):
        b=binom(n,p)
        assert tv(b,shifted(b,(1,)))==max(b.values())
print("153 exact one-step binomial identities")

for n in range(1,14):
    q=(F(1,3),F(1,4),F(5,12))
    b=multinom(n,q)
    u=(1,-1,0)
    expected=sum({k[0]: p for k,p in binom(n,q[0]+q[1]).items()}[m] *
                 max(binom(m,q[0]/(q[0]+q[1])).values())
                 for m in range(n+1))
    assert sum(b.values())==1
    assert tv(b,shifted(b,u))==expected
    assert tv(b,shifted(b,(3,-2,-1)))<=2*tv(b,shifted(b,u))+tv(b,shifted(b,(1,0,-1)))
print("13 exact three-sector shift and telescoping checks")

# A four-site seed with coherent all-0/all-1 sectors at probability 1/2
# has sector-count variance 4, twice the mean. Its parity mismatch with
# the iid target persists without correction. With exact estimated counts
# and no abort, type correction matches the independently sampled target.
r=12
y={(4*i,):p for (i,),p in binom(r,F(1,2)).items()}
target=binom(4*r,F(1,2))
assert tv(target,y)>=F(1,2)
m=sum(k[0]*p for k,p in y.items())
assert m==2*r and sum((k[0]-m)**2*p for k,p in y.items())==4*r
target=binom(8*r,F(1,2))
out=defaultdict(F)
abort=F(0)
for (k,),p in y.items():
    for (b,),w in target.items():
        s=b-k
        if 0<=s<=4*r:
            out[(k+s,)]+=p*w
        else:
            abort+=p*w
out[(0,)]+=abort
assert sum(out.values())==1
assert tv(target,out)<=abort and abort<F(1,100)
print("Exact correlated seed: excess variance and uncorrected parity gap; corrected distance at most abort")
