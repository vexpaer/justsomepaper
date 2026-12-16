#!/usr/bin/env python3
"""Exact small cases and rational enclosures for the fixed-size/cyclic bounds."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial

def series(x, n=25):
    a = (x - 1) / (x + 1)
    lo = 2 * sum(a ** (2*k+1) / (2*k+1) for k in range(n))
    hi = lo + 2 * a ** (2*n+1) / ((2*n+1) * (1-a*a))
    return lo, hi

L2, U2 = series(F(2))

def log2(x):
    x=F(x)
    assert x > 0
    k=0
    while x < 1:
        x *= 2
        k -= 1
    while x > 2:
        x /= 2
        k += 1
    lo, hi = series(x)
    return lo/U2+k, hi/L2+k

def entropy(ps):
    assert sum(ps) == 1
    return tuple(sum(p * log2(1/p)[i] for p in ps if p) for i in range(2))

def fixed_check(d):
    m = 3*d
    pairs = [frozenset(range(i,min(i+2,m))) for i in range(0,m,2)]
    def profile(A):
        return tuple(len(A & B) for B in pairs)
    def n1(a):
        return sum(x == 1 for x in a[:m//2])
    joint = Counter()
    vertices = set(range(m))
    for a in combinations(range(m),d):
        A=set(a)
        for b in combinations(sorted(vertices-A),d):
            B=set(b)
            joint[profile(A),profile(B),profile(vertices-A-B)] += 1
    assert sum(joint.values()) == factorial(m)//factorial(d)**3
    marginal = Counter()
    split_total = 0
    histogram = Counter()
    for words, count in joint.items():
        split = sum(map(n1,words))//2
        assert sum(map(n1,words)) == 2*split and count == 2**split
        assert all(sum(w)==d for w in words)
        assert tuple(map(sum,zip(*words))) == tuple(map(len,pairs))
        marginal[words[0]] += count
        histogram[split] += 1
        split_total += split*count
    total=sum(joint.values())
    assert all(F(v,total) == F(2**n1(a),comb(m,d)) for a,v in marginal.items())
    assert F(split_total,total) == F(2*d*(m//2),m-1)
    print(f"PASS fixed d={d}: {len(joint)} joint types, {total} labelled tripartitions")
    return histogram

for d in range(1,5):
    t = fixed_check(d)
    if d == 2:
        assert t == {0:6, 2:9, 3:6}

alpha = F(37,125)
p4,p31,p22 = (F(x,100000) for x in (834,5064,8517))
p211 = (1-3*p4-6*p31-3*p22)/3
assert p211 > 0
Pa = (2*p4+2*p31+p22, 2*p31+2*p211, 2*p22+p211, 2*p31,p4)
omega = F(9,4)
h_in = entropy((alpha/2,1-alpha,alpha/2))
h_out = entropy(Pa)
h13 = entropy((F(1,3),F(2,3)))
c4 = tuple((h_out[i]+p211*(h_in[i]+2)+omega*(4*p31+p22*log2(6)[i]+(2-alpha)*p211))/4 for i in range(2))
assert c4[0] > F("0.95878206")
assert c4[0]/h13[1] > F("1.04408843")
assert c4[0] > log2(F("1.94366833"))[1]
print(f"PASS cyclic s=4: {float(c4[0]):.12f} and exponent {float(c4[0]/h13[1]):.12f}")

lam = F(16,7)
weights = (F(6),9*lam**2,6*lam**3)
Z = sum(weights)
pa = (weights[0]+weights[1]/3)/Z
S = (2*weights[1]+3*weights[2])/Z
rate2 = entropy((pa/3,)*3+((1-pa)/3,)*3)[0]+omega*S/3
assert rate2/log2(15)[1] > F("1.05204")
print(f"PASS tilted d=2: dimension exponent > {float(rate2/log2(15)[1]):.9f}")

# Fixed d=2 via 3+3; exact enumerations independently audit both fibers.
counts = Counter()
lines = set(range(6))
for aa in combinations(range(6),2):
    A=set(aa)
    for bb in combinations(sorted(lines-A),2):
        B=set(bb)
        C=lines-A-B
        e=tuple(len(x & {0,1,2}) for x in (A,B,C))
        counts[e]+=1
assert counts[(1,1,1)]==36 and len(counts)==7
assert set(v for u,v in counts.items() if u!=(1,1,1))=={9}
alpha=F(363,1000)
nu=((1-alpha)/3,(1+2*alpha)/3,(1-alpha)/3)
logA=2*omega*log2(3)[0]/3
logB=2*(h13[0]+omega/3)
rate=entropy(nu)[0]+(1-alpha)*logA+alpha*logB
assert rate/log2(15)[1]>F("1.05809046")
assert F(64,6**3)<15
print(f"PASS fixed 3+3: dimension exponent > {float(rate/log2(15)[1]):.12f}")

# Ordered triples: direct enumeration of profiles and the induced labelled law.
def triple_check(d, u, v, claimed):
    P = [a for a in product(range(4), repeat=d) if sum(a) == d]
    hist = Counter()
    marginal = Counter()
    Z = Ysum = Zsum = labels = L21 = L111 = 0
    for a in P:
        for b in P:
            c = tuple(3-x-y for x,y in zip(a,b))
            if min(c) < 0:
                continue
            y = sum(2 in t for t in zip(a,b,c))
            z = sum(t == (1,1,1) for t in zip(a,b,c))
            assert sum(w.count(2) for w in (a,b,c)) == y
            assert sum(w.count(1) for w in (a,b,c)) == y+3*z
            w = u**y*v**z
            marginal[a] += w
            hist[y,z] += 1
            Z += w
            Ysum += y*w
            Zsum += z*w
            lab = 3**y*6**z
            labels += lab
            L21 += y*lab
            L111 += z*lab
    assert labels == factorial(3*d)//factorial(d)**3
    assert F(L21,labels*d) == F(6*d*(d-1),(3*d-1)*(3*d-2))
    assert F(L111,labels*d) == F(2*d*d,(3*d-1)*(3*d-2))
    lo = entropy(tuple(F(w,Z) for w in marginal.values()))[0]
    lo += F(Ysum,Z)*omega*log2(3)[0]/3 + F(Zsum,Z)*(h13[0]+omega/3)
    assert lo/log2(comb(3*d,d))[1] > F(claimed)
    print(f"PASS triple blocks d={d}: {sum(hist.values())} profiles, "
          f"dimension exponent > {float(lo/log2(comb(3*d,d))[1]):.12f}")
triple_check(3,F(4140,1000),F(7395,1000),"1.05287667")
triple_check(4,F(4077,1000),F(7194,1000),"1.05005590")
