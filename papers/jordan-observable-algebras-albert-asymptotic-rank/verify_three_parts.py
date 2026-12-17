#!/usr/bin/env python3
"""Exact checks for the three-part mixed trace lift (standard library only)."""
from fractions import Fraction as F
from itertools import product
from math import prod

def u(x):
    return 1-F(3,x*x)-F(2,x**3)

assert (3+u(26))**4 * u(78)**3 * 78 > 3**9
assert ((3+u(26))**4 * 26**9) > 6098**4
for x in range(3,1003):
    e=[x//3 + (i<x%3) for i in range(3)]
    assert 27*prod(e) == x**3 + (0, -3*x+2, -3*x-2)[x%3]
    assert F(27*prod(e),x**3) >= u(x)
    assert u(x+1)>u(x)

w=(1,10,100)
d={w[k]-w[i]:(k,i) for k,i in product(range(3),repeat=2) if i!=k}
s={w[i]+w[j]:(i,j) for i in range(3) for j in range(i,3)}
assert len(d)==len(s)==6
for q in (F(0),F(1,7),F(1,4),F(1,2)):
    L=[{}, {}, {}]
    for i,j,k in product(range(3),repeat=3):
        if i==k: continue
        grades=w[k]-w[i],w[i]+w[j],-w[j]-w[k]
        p=q/6 if i==j or j==k else (1-2*q)/6
        pairs=(d[grades[0]],s[grades[1]],s[-grades[2]])
        assert all(sum(row.count(l) for row in pairs)==2*(i==l)+2*(j==l)+2*(k==l)
                   for l in range(3))
        for table,g in zip(L,grades):table[g]=table.get(g,F(0))+p
    assert list(sorted(L[0].values()))==[F(1,6)]*6
    assert L[1]=={z:q/3 if pair[0]==pair[1] else (1-q)/3 for z,pair in s.items()}
    assert L[2]=={-z:p for z,p in L[1].items()}

# Direct contraction on small, unequal parts for both symmetry signs.
parts=((0,1),(2,3,4),(5,6,7,8))
def entries(i,j,sgn):
    if i==j:return {(i,i):1} if sgn==1 else {}
    return {(i,j):1,(j,i):sgn}
tests=0
for sgn,I,J,K in product((-1,1),range(3),range(3),range(3)):
    if I==K:continue
    for a,b,x,y,z,t in product(parts[K],parts[I],parts[I],parts[J],parts[J],parts[K]):
        S,T=entries(x,y,sgn),entries(z,t,sgn)
        if not S or not T:continue
        tr=sum(S.get((b,n),0)*T.get((n,a),0) for n in range(9))
        expect=0
        if y==z and b==x and a==t:expect+=1
        if I==J and x!=y and x==z and b==y and a==t:expect+=sgn
        if J==K and z!=t and y==t and b==x and a==z:expect+=sgn
        assert tr==expect
        tests+=1
print(f'PASS: 1000 balanced triples, 4 marginal laws, {tests} exact contractions; threshold 78 and bound 6098.')
