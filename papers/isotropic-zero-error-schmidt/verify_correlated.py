"""Exact arithmetic checks for the correlated-mask examples."""
from fractions import Fraction as F
from itertools import product
from math import prod

def endpoints(mask_weights, dimensions):
    masks=list(mask_weights)
    m=lambda s:prod(d for i,d in enumerate(dimensions) if s>>i&1)
    def avg(I):
        return sum(mask_weights[s]*m(s) for s in I)/sum(mask_weights[s] for s in I)
    def ideals():
        for b in product((0,1),repeat=len(masks)):
            I={masks[i] for i in range(len(masks)) if b[i]}
            if I and all(not t&s==t or t in I for s in I for t in masks):
                yield I
    lo=max(avg(I) for a in range(1<<len(dimensions))
           if (I:=[s for s in masks if a&s==s]))
    return lo,max(map(avg,ideals()))

assert endpoints({s:F(1,4) for s in (0,7,56,9)},[2]*6)==(F(21,4),F(17,3))
for b in range(2,13):
    p=F(1,2**b); Q=(1-p)*2+p*2**b
    assert Q==3-2*p and Q<3
    assert endpoints({1:1-p,2:p},[2,2**b])==(2**b,2**b)
    L=F(2**b+1,2)
    assert endpoints({0:p,1:1-2*p,2:p},[2,2**b])==(L,L)
    assert p+2*(1-2*p)+p*2**b==3-3*p
p0,p1=F(1,4),F(3,4); pi=(F(1,2),F(1,2))
P=((1-p0,p0),(1-p1,p1))
for n in range(1,10):
    brute=sum(pi[x[0]]*prod(P[a][b] for a,b in zip(x,x[1:]))*2**sum(x)
              for x in product((0,1),repeat=n))
    y=[F(1),F(1)]
    for _ in range(n-1):
        y=[sum(P[a][b]*2**b*y[b] for b in (0,1)) for a in (0,1)]
    assert brute==sum(pi[a]*2**a*y[a] for a in (0,1))
print("Correlated masks: exact nonmatching downset bounds and 11 antichain gaps.")
print("Stationary Markov transfer checked at block lengths 1 through 9.")
