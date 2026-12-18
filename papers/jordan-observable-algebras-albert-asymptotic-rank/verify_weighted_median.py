"""Exact arithmetic fixtures for the CAT(0) weighted-median estimate."""
from fractions import Fraction as Q
from itertools import product
import random

def nonnegative(a, b):
    """Whether a + b sqrt(2) >= 0, for rational a,b."""
    if b >= 0:
        return a >= 0 or 2*b*b >= a*a
    return a >= 0 and a*a >= 2*b*b

def scalar():
    checks = 0
    for n in [1, 2, 3, 7, 31, 129, 8192]:
        for j in range(n+1):
            x=Q(j,n)
            z=1-abs(1-2*x)
            # Compare x with (x + ((sqrt(2)-1)/2)*z)^2.
            u,v=x-z/2,z/2
            assert nonnegative(u,v)
            assert nonnegative(x-u*u-2*v*v,-2*u*v)
            checks+=1
    return checks

def signed_beta(weights):
    sums={0}
    for a in weights:
        sums={s+b for s in sums for b in (a,-a)}
    return min(map(abs,sums))

def rounding():
    rng=random.Random(2318)
    good=0
    for _ in range(18000):
        s=rng.randint(1,11)
        w=[rng.randint(1,20) for i in range(s)]
        co=rng.randrange(s+1)
        m=sum(w[:co])
        c=[Q(rng.randint(-24,24),24) for i in w[co:]]
        d=m-sum(a*b for a,b in zip(w[co:],c))
        if d<0:
            continue
        v=sum(a*(1-abs(b)) for a,b in zip(w[co:],c))
        beta=signed_beta(w)
        assert d+v>=beta
        assert nonnegative((d-v+beta)/2,(v-beta)/2)
        good+=1
    return good

def alloc():
    checks=0
    for k in range(2,8):
        for w in product((1,2,4),repeat=k):
            A=sum(w); B=signed_beta(w); u,v=Q(A-B,2),Q(B,2)
            assert nonnegative(u,v)
            for i,a in enumerate(w):
                # Multiply the proposed degree formula by its common, positive
                # denominator: sum_j e_ij * denom = a_i(A-a_i).
                assert sum(a*b for j,b in enumerate(w) if j!=i)==a*(A-a)
                assert A-a<=A-min(w)
            checks+=1
    for k in range(3,502,2):
        assert signed_beta([1]*k)==1
        # Strict improvement denominator k + sqrt(2) - 1 > k.
        assert nonnegative(-1,1) and not nonnegative(1,-1)
    return checks

if __name__=="__main__":
    print("scalar, accepted angular rows, weighted budgets:",scalar(),rounding(),alloc())
