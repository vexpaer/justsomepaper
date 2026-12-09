"""Exact rational checks for the attaining separable instruments."""
from fractions import Fraction as Q
from itertools import product, combinations

def vecadd(*vs): return tuple(sum(x) for x in zip(*vs))
def mul(c,v): return tuple(c*x for x in v)

def sector_values(d,c):
    t=Q(2,d+1); s=1-t
    return c[0],s*c[0]+t*c[1],s*c[0]+t*c[1],s*s*c[0]+2*t*s*c[1]+t*t*c[2]

def covariant_failure(d):
    f=Q(2,d*(d-1))
    c=(f,-Q(1,d),Q(1))
    assert sector_values(d,c)==(f,0,0,Q(2,d*(d+1)))
    return c

def rank_two(d,c):
    f=Q(2,d*(d-1)); ax=Q(2,d-1)/c; dg=Q(1,(d-1)**2)/c
    low=Q(2*d-1,(d-1)**2)
    if c<=low:
        q=Q(0); a=ax/(ax+dg); b=dg/(ax+dg)
    else:
        if c>=Q(2,d-2):
            q=Q(1)
        else:
            q=(1-ax-dg)/(ax/d-dg+f)
        a=ax*(1+q/d); b=dg*(1-q)
    assert 0<=q<=1
    success=(a+b,Q(d-1,2)*c*a,(d-1)**2*c*b)
    complete=vecadd(success,mul(q,covariant_failure(d)))
    assert all(0<=x<=1 for x in complete)
    expected=min(1,Q(2*(d+1),d*(d-1))/c,
                 Q(d*(d+1),(d-1)*(d-2+2*(d-1)*c)))
    assert a+b==expected
    return a+b

for d in range(3,46):
    for c in [Q(j,50) for j in range(1,51)]:
        rank_two(d,c)
    if d>=4:
        for c in (Q(2*d-1,(d-1)**2),Q(2,d-2)):
            if c<=1: rank_two(d,c)
        assert rank_two(d,Q(1))==Q(2*(d+1),d*(d-1))
print("Exact arithmetic: all three rank-two branches and transition boundaries.")

# Enumerate the effects on each pair of grid basis strings, independently
# of the analytic count in the manuscript.
for d in range(3,9):
    grid=list(product(range(d),repeat=2))
    counts={(x,y):0 for x,y in product(grid,repeat=2)}
    for a,b in combinations(range(d),2):
        for i,j in combinations(range(d),2):
            R={(a,i),(a,j),(b,i),(b,j)}
            for v in R:
                w=(a+b-v[0],i+j-v[1])
                for x,y in product(R-{v},R-{w}):
                    counts[x,y]+=1
    assert all(counts[x,y]==[3,2*(d-1),2*(d-1)**2][sum(a==b for a,b in zip(x,y))]
               for x,y in counts)
    assert max(counts.values())==2*(d-1)**2
    assert Q(counts[grid[0],(1,1)],max(counts.values()))==Q(3,2*(d-1)**2)

assert vecadd((Q(2,3),Q(2,3),0),(Q(1,12),0,Q(1,3)),(Q(1,4),Q(1,3),Q(2,3)))==(1,1,1)
assert Q(2,3)+Q(1,12)==Q(3,4)
print("Exact arithmetic: rank-three rectangle counts and complete qutrit two-rank instrument.")
