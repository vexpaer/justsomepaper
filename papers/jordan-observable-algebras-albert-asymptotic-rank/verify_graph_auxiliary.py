"""Exact arithmetic audit of the three-leg graph-input budget formulas.

These finite checks corroborate the feasible common primal/dual allocations
and the sharp cosine inequality; the proof in paper.tex handles all reals.
"""
from itertools import product, permutations
from fractions import Fraction as Q

edges=((0,1),(0,2),(1,2))
def radii(d):
    x,y,z=d
    return ((x+y-z)/2,(x+z-y)/2,(y+z-x)/2)
def allocation(a,d):
    for i,j,k in permutations(range(3)):
        if a[i] >= a[j]+a[k]:
            p={tuple(sorted((i,j))):a[j],tuple(sorted((i,k))):a[k]}
            r=[0,0,0]
            for e, v in zip(edges,d):
                if i in e:
                    r[next(h for h in e if h!=i)]=v
            return tuple(p.get(e,0) for e in edges),r
    return tuple((a[i]+a[j]-a[3-i-j])/2 for i,j in edges),radii(d)

count=0
for a in product(map(Q,range(9)),repeat=3):
    for u in product(map(Q,range(6)),repeat=3):
        d=tuple(u[i]+u[j] for i,j in edges)
        e,r=allocation(a,d)
        assert min(e)>=0 and min(r)>=0
        assert all(sum(v for pair,v in zip(edges,e) if i in pair)<=a[i] for i in range(3))
        assert all(r[i]+r[j]>=v for (i,j),v in zip(edges,d))
        assert sum(x*y for x,y in zip(e,d))==sum(x*y for x,y in zip(a,r))
        count+=1

angles=0
for x,y,b2 in product(range(1,41),range(1,41),[Q(4,3),Q(7,5),Q(3,2),Q(2),Q(3)]):
    cos=(b2*(x*x+y*y)-(x+y)**2)/(2*b2*x*y)
    assert cos>=1-2/b2
    assert (cos==Q(-1,2))==(b2==Q(4,3) and x==y)
    angles+=1
print(f"{count:,} exact degree-budget primal/dual identities; {angles:,} cosine comparisons.")
