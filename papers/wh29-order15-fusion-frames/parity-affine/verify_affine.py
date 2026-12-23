"""Exact finite checks of the affine subgroup and Zak multiplicities."""
from collections import Counter
from itertools import product
p=3
d=p*p
pairs=list(product(range(p), repeat=2))
for a,b in pairs:
    if a or b:
        assert (a*a+b*b)%p
        # I+3(aA+bB) - I, translation 3b e1.
        fixed=[(x,y) for x,y in product(range(d),repeat=2)
               if (3*(a*x+b*y+b))%d==0 and (3*(b*x-a*y))%d==0]
        assert len(fixed)==9
assert not [(x,y) for x,y in product(range(d),repeat=2)
            if 3*x%d==3*y%d==0 and 3*(y+1)%d==3*x%d==0]
for t in [0,1]:
    m=Counter(((-q*k)%p,(2*(q*q-k*k)-t*k)%p) for q,k in pairs)
    assert sum(m.values())==9 and sum(v*v for v in m.values())==17
    assert sorted(m.values())==([1,2,2,2,2] if t==0 else [1,1,1,1,2,3])
    print('translation',t, 'multiplicities',sorted(m.values()), 'odd',sum(v%2 for v in m.values()))
# All -g-I invertible and every nonidentity g fixes 9 labels.
SG=sum(81 if a==b==0 else 9 for a,b in pairs)//9
Sneg=1
assert SG==17 and (SG+Sneg)//2-2-(2*(3-1)+2*(2-1))==1
# independent exact checks for equality and sharp inequality on parity pairs
for m in range(1,41):
    for mp in range(m+1):
        b=2*mp-m
        for r in range(m+1):
            a=m-2*r
            assert a*a+b*b>=2*abs(a)
            eq=(a*a+b*b==2*abs(a))
            assert eq==(abs(a)==abs(b)==1 if m%2 else a in [0,2,-2] and b==0)
print('all affine and parity arithmetic checks passed')
