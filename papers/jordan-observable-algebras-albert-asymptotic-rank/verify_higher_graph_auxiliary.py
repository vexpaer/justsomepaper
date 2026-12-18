"""Exact audit of even-order dual weights and odd midpoint-parity arithmetic."""
from fractions import Fraction as Q
from itertools import product, combinations
from math import comb

ev=0
for k in range(2,82,2):
    m=k//2
    p=Q(2*comb(k-2,m-1),comb(k,m))
    assert p==Q(k,2*(k-1))
    assert p*Q(k,2)>=1  # price coefficient when replacing GHZ by EPR.
    assert Q(m)/(p*Q(k,2))==Q(2*(k-1),k)
    assert Q(m)/(Q(m*m,k-1))==Q(2*(k-1),k)
    ev+=1
# All rational r in [-1,1] with denominator 4, for 3 and 5 sites.
# The rounding expression is a lower bound on k*eta used in the proof.
odd=0
values=[Q(i,4) for i in range(-4,5)]
for k in (3,5):
    for r in product(values,repeat=k):
        e=sum(1-abs(x) for x in r)
        assert abs(sum(r))+e>=1
        assert max(abs(sum(r)),e/4)>=Q(1,5)
        odd+=1
# The scaled parity estimate for each pair of distance d.
pair_count=0
for d in map(lambda j:Q(j,5),range(1,6)):
    for r in product(values,repeat=3):
        a=d*abs(sum(r))
        b=d*sum(1-abs(x) for x in r)
        assert max(a,d*b/4)>=d*d/(4+d)
        pair_count+=1
rect=0
for a in product(range(5),repeat=6):
    A=sum(a)
    if not A:
        continue
    if 2*max(a)>=A:
        p=[Q(int(i==a.index(max(a)))) for i in range(len(a))]
        c=Q(1)
    else:
        w=[Q(x,A-2*x) for x in a]
        p=[x/sum(w) for x in w]
        c=1+1/sum(w)
        support=sum(x>0 for x in a)
        assert c<=Q(2*(support-1),support)
    for i,x in enumerate(a):
        degree=sum(x*p[j]+a[j]*p[i] for j in range(len(a)) if i!=j)
        assert degree<=c*x
    rect+=1
print(f"{ev} even-order exact cut checks; {odd:,} odd-order parity certificates; {pair_count:,} scaled pair checks; {rect:,} rectangular allocations.")
