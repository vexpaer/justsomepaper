"""The finite seed for the rigorous infinite tightness proof, independently replayed."""
from itertools import combinations
from fractions import Fraction as F
N=353515; a=16384; A=19683; b=59049; C=F(b,a)
seed=[16384,26244,34992,36864,39366,41472,46656,52488,59049]
seedmax=[19683,20736,24576,41472,52488,55296,65536,73728]
# Enumeration is deliberately independent of the polynomial carry optimizer.
def smooth(U):
    vals=set();z=1
    while z<=U:
        w=z
        while w<=U:
            assert w not in vals;vals.add(w);w*=2
        z*=3
    return sorted(vals)
def sums(U):
    a=1;exact={0}
    for w in U:
        a|=a<<w
        exact |= {s+w for s in exact}
    assert a.bit_count()==len(exact) and all(a>>s&1 for s in exact)
    return exact
SX=set(smooth(max(seedmax)))
assert sum(seed)==N and min(seed)==a and max(seed)==b and all(s in SX for s in seed)
assert sum(seedmax)==N and min(seedmax)==A and all(s in SX for s in seedmax)
S=smooth(b)
assert sum(s for s in S if s<=A)<N
M=sums([s for s in S if A<s<=b])
assert not any(t<=N and (t-N)%32768==0 for t in M)
assert min(t for t in M if (t-N)%32768==0)==386283
ncase=natt=0
for lower,upper,nmin in [(1,b,N),(a+1,(b*A-1)//a,0)]:
    S=smooth(upper);nc=0;na=0
    for x in S:
        if x<lower:continue
        T=sums([y for y in S if x<=y and y*a<x*b])
        assert not any(s>=nmin and (s-N)%A==0 for s in T)
        nc+=1;na+=len(T)
    ncase+=nc;natt+=na
    print('case',lower,upper,'windows',nc,'reachable-sum checks',na)
print('all finite claims passed',ncase,natt,'ceiling bound',sum(s for s in smooth(A)))
