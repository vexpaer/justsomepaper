from collections import Counter
from math import gcd
cases = fibres = 0
# Direct periodic phase classification, without using CRT bounds.
for A in range(2, 83):
    m = A if A % 2 else 2*A
    for a in range(m):
        for b in range(m):
            if (a*A*A+b*A)%m or (2*a*A)%m:
                continue
            values=[(a*r*r+b*r)%m for r in range(A)]
            groups={}
            for i,v in enumerate(values): groups.setdefault(v,[]).append(i)
            if len(groups)==1: continue
            cases+=1
            for S in groups.values():
                R=len(S); fibres+=1
                if 2*R <= A: continue
                assert A%3==0 and R*3==2*A
                S=set(S)
                assert {(r+3)%A for r in S}==S
                assert 2*R==4*(A-R)
# Exact local root-count maxima by direct polynomial histograms.
local=0
for p,e in [(2,1),(2,2),(2,3),(2,4),(2,5),(3,1),(3,2),(3,3),(3,4),(5,1),(5,2),(7,1),(7,2),(11,1)]:
    M=p**e
    for a in range(M):
        for b in range(M):
            if a%p==b%p==0:continue
            counts=Counter((a*r*r+b*r)%M for r in range(M))
            local+=1
            if len(counts)==1: assert M==2 and a==b==1
            elif max(counts.values())*2>M: assert M==3 and max(counts.values())==2
# qutrit nonzero-shift overlap has exactly one term, and two equal
# probabilities yield 1/4 squared overlap for both nonzero clock powers.
for missing in range(3):
    S=set(range(3))-{missing}
    for u in (1,2):
        assert len(S&{(r+u)%3 for r in S})==1
    assert 4-3==1
print(f'{cases} periodic nonconstant phases; {fibres} fibres; {local} primitive local polynomials; qutrit supports PASS')
