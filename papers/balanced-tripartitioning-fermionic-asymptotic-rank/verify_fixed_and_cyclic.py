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

# Mixed blocks: labelled and tilted laws, with exact entropy enclosures.
types = {
    3: ((3,0,0),(2,1,0),(1,1,1)),
    4: ((4,0,0),(3,1,0),(2,2,0),(2,1,1)),
}
v211lo = (h_in[0]+2+omega*(2-F(37,125)))/3
lower = {
    3: (F(0), omega*log2(3)[0]/3, h13[0]+omega/3),
    4: (F(0), 2*omega/3, omega*log2(6)[0]/3, v211lo),
}
def mixed_check(d, sizes, weights, claimed, ntypes):
    marg = Counter()
    count = Z = value = labels = 0
    first_orbit = Counter()
    for a in product(*(range(s+1) for s in sizes)):
        if sum(a) != d:
            continue
        for b in product(*(range(s-x+1) for s,x in zip(sizes,a))):
            if sum(b) != d:
                continue
            idx = []
            w, lab, v = F(1), 1, F(0)
            for s,x,y in zip(sizes,a,b):
                t = tuple(sorted((x,y,s-x-y),reverse=True))
                i = types[s].index(t)
                idx.append(i)
                lab *= factorial(s)//(factorial(t[0])*factorial(t[1])*factorial(t[2]))
                w *= weights[s][i]
                v += lower[s][i]
            first_orbit[idx[0]] += lab
            labels += lab
            Z += w
            value += w*v
            marg[a] += w
            count += 1
    den = (3*d-1)*(3*d-2)
    assert count == ntypes
    assert labels == factorial(3*d)//factorial(d)**3 and sizes[0] == 4
    assert F(first_orbit[1],labels) == F(8*d*(d-2),3*den)
    assert F(first_orbit[2],labels) == F(2*d*(d-1),den)
    assert F(first_orbit[3],labels) == F(4*d*d,den)
    lb = entropy(tuple(F(w,Z) for w in marg.values()))[0] + value/Z
    assert lb/log2(comb(3*d,d))[1] > F(claimed)
    print(f"PASS mixed blocks d={d}: {count} profiles; exponent > "
          f"{float(lb/log2(comb(3*d,d))[1]):.12f}")
assert 3**3 < 2**5 and log2(3)[1] < F(5,3)
mixed_check(4,(4,4,4),{4:(F(1),F(6252,1000),F(10641,1000),F(18035,1000))},
            "1.05434296",120)
mixed_check(5,(4,4,4,3),{4:(F(1),F(6170,1000),F(10464,1000),F(17618,1000)),
            3:(F(1),F(4065,1000),F(7097,1000))},"1.05184045",993)

# Adaptive octets: use the full two-mode wire if a mode is absent;
# otherwise split into two quartets with exact conditional profiles.
from functools import lru_cache
from math import prod

def profiles(x, r):
    s = sum(x)
    return {u: F(prod(comb(i,j) for i,j in zip(x,u)),comb(s,r))
            for u in product(*(range(i+1) for i in x)) if sum(u)==r}

# Round logarithm enclosures outwards to avoid unrelated huge denominators.
scale = 10**21
@lru_cache(None)
def L(q):
    lo,hi = log2(q)
    return F(lo*scale//1,scale), F(-(-hi*scale//1),scale)

def base_lower(x):
    x = tuple(sorted(x,reverse=True))
    s = sum(x)
    if x[-1]==0:
        return omega*L(F(comb(s,x[0])))[0]/3
    return lower[s][types[s].index(x)]

def oct_lo(x):
    if min(x)==0:
        return base_lower(x)
    p = profiles(x,4)
    outer = sum(L(F(comb(8,i)))[0] for i in x)/3
    return outer+sum(w*(base_lower(u)+base_lower(v) -
            sum(L(F(comb(4,i)*comb(4,j)))[1]
                for i,j in zip(u,v))/3)
            for u,w in p.items() for v in [tuple(i-j for i,j in zip(x,u))])

oct_rate={}
for i in range(9):
    for j in range(9-i):
        x = (i,j,8-i-j)
        p = profiles(x,4)
        assert sum(p.values())==1
        for k in range(3):
            for a in range(max(0,x[k]-4),min(4,x[k])+1):
                assert sum(w for u,w in p.items() if u[k]==a)==F(
                    comb(4,a)*comb(4,x[k]-a),comb(8,x[k]))
        oct_rate[x]=oct_lo(x)
assert len(oct_rate)==45
assert entropy(tuple(F(comb(4,j)**2,70) for j in range(5)))[0]>F(14,10)
assert len(set([oct_rate[(2,3,3)],oct_rate[(3,2,3)],oct_rate[(3,3,2)]]))==1

def octet_check(d,sizes,factors,nprofiles,floor):
    marg = Counter()
    Z = V = cnt = labels = 0
    for a in product(*(range(s+1) for s in sizes)):
        if sum(a)!=d:
            continue
        for b in product(*(range(s-i+1) for s,i in zip(sizes,a))):
            if sum(b)!=d:
                continue
            w = F(1)
            lab = 1
            v = F(0)
            for s,i,j in zip(sizes,a,b):
                t=(i,j,s-i-j)
                w *= prod(F(factors[s][e],10000*factorial(e)) for e in t)
                lab *= factorial(s)//prod(factorial(e) for e in t)
                v += oct_rate[t] if s==8 else base_lower(t)
            cnt += 1
            Z += w
            V += w*v
            marg[a] += w
            labels += lab
    assert labels == factorial(3*d)//factorial(d)**3 and cnt==nprofiles
    exact_lower=(sum(w/Z*L(Z/w)[0] for w in marg.values())+V/Z)/L(F(comb(3*d,d)))[1]
    assert exact_lower>F(floor),(d,float(exact_lower),floor)
    print(f"PASS adaptive octets d={d}: {cnt} profiles; exponent > {float(exact_lower):.12f}")

o5 ={3:(10000,10000,11456,8448),4:(10000,10000,11894,12494,8099),
     8:(10000,10000,14402,21486,31411,42044,10000,10000,10000)}
o6 ={2:(10000,10000,8858),8:(10000,10000,14457,21706,31954,43171,49303,10000,10000)}
o7 ={1:(10000,10000),4:(10000,10000,12003,12769,8314),
     8:(10000,10000,14458,21725,32035,43450,49972,42936,10000)}
o8 ={8:(10000,10000,14468,21775,32184,43798,50603,43778,10061)}
octet_check(5,(8,4,3),o5,135,"1.05189512")
octet_check(6,(8,8,2),o6,177,"1.05043629")
octet_check(7,(8,8,4,1),o7,1245,"1.04879838")
octet_check(8,(8,8,8),o8,1035,"1.05086648")

# Conditional product tilting at a single positive octet shape.
@lru_cache(None)
def oct_tilt(x):
    if min(x)==0:
        return oct_rate[x]
    p = profiles(x,4)
    ms0 = [Counter() for _ in x]
    bonus = {}
    for u,w in p.items():
        v = tuple(xi-ui for xi,ui in zip(x,u))
        bonus[u] = (base_lower(u)+base_lower(v) -
               sum(L(F(comb(4,i)*comb(4,j)))[1] for i,j in zip(u,v))/3)
        for i in range(3):
            ms0[i][u[i]] += w
    outer = sum(L(F(comb(8,i)))[0] for i in x)/3
    best = oct_rate[x]
    for color in set(x):
        for side in range(color//2+1):
            for a in map(F,("2/3","3/4","4/5","9/10",
                            "11/10","6/5","4/3","3/2","5/3")):
                weights = {u:w*a**sum(xi==color and min(ui,xi-ui)==side
                                     for xi,ui in zip(x,u))
                           for u,w in p.items()}
                Z = sum(weights.values())
                ms = [Counter() for _ in x]
                for u,w in weights.items():
                    for i in range(3):
                        ms[i][u[i]] += w/Z
                penalty = sum(v*L(v/ms0[i][ui])[1] for i,mi in
                              enumerate(ms) for ui,v in mi.items())/3
                value = outer+sum(w/Z*bonus[u] for u,w in weights.items())-penalty
                best = max(best,value)
    return best

oct_uniform = oct_rate.copy()
oct_rate = {x:oct_tilt(tuple(sorted(x,reverse=True))) for x in oct_uniform}
assert all(oct_rate[x]>=oct_uniform[x] for x in oct_rate)
assert oct_rate[(6,1,1)]>oct_uniform[(6,1,1)]+F(1,600)
assert (F(4,3)**40)<2**17
for r in range(3,1001):
    p = F(r,2*r-1)
    pp = 4*p/(3+p)
    assert F(1,2)<=p<=F(3,5) and pp-p>=F(1,15)
    assert 2<=r*r//4
for d,sizes,weights,n,floor in (
    (5,(8,4,3),o5,135,"1.05201355"),
    (6,(8,8,2),o6,177,"1.05063393"),
    (7,(8,8,4,1),o7,1245,"1.04896617"),
    (8,(8,8,8),o8,1035,"1.05108600"),
):
    octet_check(d,sizes,weights,n,floor)
