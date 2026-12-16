#!/usr/bin/env python3
"""Exact interval replay of the uniform wire-stopping tree optimization."""

from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb

S = 1 << 144


def floor_div(a, b):
    return a // b


def ceil_div(a, b):
    return -((-a) // b)


def add(*xs):
    return sum(x[0] for x in xs), sum(x[1] for x in xs)


def sub(x, y):
    return x[0]-y[1], x[1]-y[0]


def scale(x, num, den=1):
    assert num >= 0 and den > 0
    return floor_div(x[0]*num, den), ceil_div(x[1]*num, den)


def positive_log_series(num, den):
    # ln((1+z)/(1-z)), z=num/den in [0,1/3].
    assert 0 <= 3*num <= den
    if num == 0:
        return (0, 0)
    nl, nh, np, dp = 0, 0, num, den
    for j in range(48):
        a, b = 2*S*np, (2*j+1)*dp
        nl += a//b
        nh += ceil_div(a, b)
        np *= num*num
        dp *= den*den
    # Bound the remaining series by first term times 9/8.
    return nl, nh + ceil_div(18*S*np, 8*97*dp)


LN2 = positive_log_series(1, 3)


@cache
def log2_i(n):
    k = n.bit_length()-1
    p = 1 << k
    lo, hi = positive_log_series(n-p, n+p)
    return (k*S + lo*S//LN2[1],
            k*S + ceil_div(hi*S, LN2[0]))


def binom(n, k):
    return comb(n,k) if 0 <= k <= n else 0


def entropy_counts(counts, total):
    assert sum(counts) == total and total > 0
    return sub(log2_i(total), scale(add(*(scale(log2_i(v), v)
                                           for v in counts if v)), 1, total))


def iid_reward(a,b):
    s = a+b
    h = add(H[a], H[b])
    return scale(sub(h,H[s]), 3*(2**s), 3**s)


def balanced_reward(d,a,b):
    s=a+b
    vals=[]
    for k in range(1,s):
        w=binom(d,k)*binom(d,s-k)
        if not w:
            continue
        counts=[binom(a,j)*binom(b,k-j) for j in range(k+1)]
        vals.append(scale(entropy_counts(counts,comb(s,k)),3*w,comb(3*d,s)))
    return add(*vals)


def tree_dp(n,reward):
    f=[(0,0)]*(n+1)
    arg=[0]*(n+1)
    checks=0
    for s in range(2,n+1):
        cand=[add(f[a],f[s-a],reward(a,s-a)) for a in range(1,s//2+1)]
        arg[s]=1+max(range(len(cand)),key=lambda j:cand[j][0])
        f[s]=max(t[0] for t in cand), max(t[1] for t in cand)
        checks+=len(cand)
    return f,arg,checks


def brute_counts(d,a,b):
    # Independent direct labelled-word enumeration with the fixed marginals.
    s=a+b
    freq={}
    total=0
    U=set(range(3*d))
    for x in combinations(range(3*d),d):
        rest=U.difference(x)
        for y in combinations(rest,d):
            total+=1
            k=sum(j<s for j in x)
            j=sum(h<a for h in x)
            if 0<k<s and not any(h<s for h in y):
                freq[k,j]=freq.get((k,j),0)+1
    for k in range(1,s):
        for j in range(k+1):
            m=3*freq.get((k,j),0)
            n=3*binom(d,k)*binom(d,s-k)*binom(a,j)*binom(b,k-j)
            assert Fraction(m,total)==Fraction(n,comb(3*d,s)*comb(s,k))
    return total


K=80
H=[entropy_counts([comb(n,k) for k in range(n+1)],2**n) for n in range(K+1)]
F,args,checks=tree_dp(K,iid_reward)
lower=max(scale(F[s],1,s)[0] for s in range(1,K+1))
upper=max(scale(F[s],1,s)[1] for s in range(1,K+1))
tail=ceil_div(9*S*2**(K+1),3**(K+1))
M=10**14
assert Fraction(49972357002049,M)<Fraction(lower,S)
assert Fraction(upper+tail,S)<Fraction(49972357002056,M)
h3=entropy_counts([1,2],3)
coeff=add(h3,scale((lower,upper+tail),1,12))
assert Fraction(coeff[0],S)>Fraction(95993946488952,M)
assert Fraction(coeff[1],S)<Fraction(95993946488955,M)
assert Fraction(h3[0]*12+lower,12*h3[1])>Fraction("1.0453488182028")
assert Fraction(h3[1]*12+upper+tail,12*h3[0])<Fraction("1.0453488182031")
# Complete dyadic witness, independent of whether the exact DP optimum is dyadic.
dyadic=(0,0)
for s in (2,4,8,16,32,64):
    dyadic=add(scale(dyadic,2),iid_reward(s//2,s//2))
assert Fraction(scale(dyadic,1,64)[0],S)>Fraction(49972357002049,M)
print("IID split checks:",checks)
print("C limit:", float(Fraction(lower,S)),float(Fraction(upper+tail,S)))
print("Coefficient and dimension exponent: > .95993946488952, > 1.0453488182028")
labels=sum(brute_counts(d,a,s-a) for d in (1,2,3)
           for s in range(2,3*d+1) for a in range(1,s//2+1))
print("Direct labelled partitions checked:",labels)
for d in (1,2,3,4,5,8,16,24,32):
    fd,arg,n=tree_dp(3*d,lambda a,b:balanced_reward(d,a,b))
    val=add(log2_i(comb(3*d,d)),scale(fd[-1],1,12))
    exponent=Fraction(val[0],log2_i(comb(3*d,d))[1])
    if d == 3:
        assert exponent > Fraction("1.05457674")
    print("d =", d,"root split",arg[-1],3*d-arg[-1],"checks",n,"lower",float(exponent))
