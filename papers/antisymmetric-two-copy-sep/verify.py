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

def heterogeneous(d,e,c):
    D=min(d,e); K=(d-1)*(e-1)
    v=1-Q(2,D); B=Q(d+e,D)*D/K-Q(2,D*K); Z=Q(d*e-1,K)
    f=2*(1-Q(1,D))/K
    g=(f,-(1-Q(1,D))/(e-1),-(1-Q(1,D))/(d-1),Q(1))
    p0=Q(d+e-1,K)/c; p1=B/c
    if p0>=1:
        q=Q(0); scale=1/p0
    else:
        q=Q(1) if p1+f<=1 else (1-p0)/(v/(K*c)+f)
        scale=Q(1)
    assert 0<=q<=1 and 0<scale<=1
    a1=scale*(1-q*g[1])/((d-1)*c)
    a2=scale*(1-q*g[2])/((e-1)*c)
    b=scale*(1-q)/(K*c)
    p=a1+a2+b
    coverage=vecadd((p,(d-1)*c*a1,(e-1)*c*a2,K*c*b),mul(q,g))
    assert all(0<=x<=1 for x in coverage)
    assert p==min(1,B/c,(B+v*Z)/(v+(1+v)*c))
    return p

for d in range(3,19):
    for e in range(3,19):
        for j in range(1,35):
            heterogeneous(d,e,Q(j,34))
        if (d,e)==(3,3):
            continue
        D=min(d,e); K=(d-1)*(e-1)
        t=Q(4,5) if set((d,e))=={3,5} else Q(1)
        if set((d,e))=={3,4}: t=Q(3,5)
        b=max(Q(0),3*t-2-(4*t-2)/D)
        assert heterogeneous(d,e,Q(1))==1+t*(Q(d*e,K)-2)+b/K
print("Exact arithmetic: unequal-dimension rank-two curves and all Bell-yield cases.")

# Check the scalar full-pure construction, including both nonuniform ranks.
for d in range(3,29):
    K=(d-1)**2
    v=1-Q(2,d); B=Q(2*(d+1),d*(d-1)); Z=Q(d+1,d-1)
    f=Q(2,d*(d-1))
    for a in ((1,1,1,0),(1,1,1,1),(21,7,6,0),(7,5,4,2),(16,7,1,0),(21,3,2,1),
              (100,4,3,0),(100,7,3,2),(17,17,4,1),(169,40,39,0)):
        norm=sum(x*x for x in a)
        s=Q(sum(a)**2,norm)
        ell=Q(2*(a[0]*a[3]+a[1]*a[2]),norm)
        p=min(1,1/(K*ell),B/(s-1+v*ell),(Z+Q(1,K))/s,
              (B+v*Z)/((1+v)*s-1),Z/(s-1))
        x=max(ell*p,s*p-Z)
        assert x<=min(p,Q(1,K),(B-(s-1)*p)/v)
        q=min(1-K*x,(1-p)/f)
        coords=(p+q*f,Q(d-1,2)*(p*(s-1)-x)-q/d,K*x+q)
        assert q>=0 and all(c<=1 for c in coords)
        if a==(1,1,1,0): assert p==Q(3,2*K)
        if a==(1,1,1,1): assert p==Q(1,K)
print("Exact arithmetic: full-pure conversion region for ranks three and four.")
