#!/usr/bin/env python3
"""Exact certificates for alternating path and tight-frame order-seven/eight bounds."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
import sympy as sp

# Scaled pair variables 24 x_a x_b, where x is a probability vector on four labels.
edges=list(combinations(range(4),2))
rows=[]
for i in range(6):
    rows.append((tuple(-int(j==i) for j in range(6)),0))
for a in range(4):
    rows.append((tuple(int(a in e) for e in edges),6))
for a in range(1,4):
    rows.append((tuple(int((i in (0,a)) != (j in (0,a))) for i,j in edges),6))
for i in range(6):
    rows.append((tuple(int(j!=i) for j in range(6)),8))
rows.append(((1,)*6,9))
assert len(rows)==20

def solve(ids):
    # Fraction-free elimination of the 6 by 7 augmented matrix.
    a=[list(rows[i][0])+[rows[i][1]] for i in ids]
    prev=1
    for i in range(6):
        piv=next((j for j in range(i,6) if a[j][i]),None)
        if piv is None:return None
        a[i],a[piv]=a[piv],a[i]
        p=a[i][i]
        for j in range(i+1,6):
            for k in range(i+1,7):
                z=a[j][k]*p-a[j][i]*a[i][k]
                q,r=divmod(z,prev); assert r==0
                a[j][k]=q
            a[j][i]=0
        prev=p
    x=[F(0)]*6
    for i in range(5,-1,-1):
        x[i]=F(a[i][6]-sum(a[i][j]*x[j] for j in range(i+1,6)),a[i][i])
    if any(sum(c*v for c,v in zip(row,x))>rhs for row,rhs in rows):return None
    return tuple(x)

vertices={x for ids in combinations(range(20),6) if (x:=solve(ids)) is not None}
assert len(vertices)==39
assert all(x.denominator==1 for v in vertices for x in v)
vertices=[tuple(map(int,v)) for v in vertices]
terms=[]
for i,j,k in product(range(6),repeat=3):
    if len({i,j,k})<3:continue
    deg=[0]*4
    for e in (edges[i],edges[j],edges[k]):
        for u in e:deg[u]+=1
    if sorted(deg)==[1,1,2,2]:terms.append((i,j,k))
assert len(terms)==72
maxv=0
for u in vertices:
 for v in vertices:
    c=[0]*6
    for i,j,k in terms:c[k]+=u[i]*v[j]
    maxv=max(maxv,max(sum(a*b for a,b in zip(c,w)) for w in vertices))
assert maxv==288
assert F(2*maxv,24**3)==F(1,24)
print("Polytope: 38,760 active sets; 39 integral vertices; 59,319 triples; maximum 288.")

# Exact polynomial positivity via Bernstein coefficients on a compact rational interval.
t=sp.symbols('t')
def bernstein_nonnegative(poly, x, lo, hi, depth=0):
    p=sp.Poly(sp.expand(poly.subs(x,lo+(hi-lo)*t)),t); deg=p.degree()
    if p.is_zero:return 1
    coeff=[p.nth(i) for i in range(deg+1)]
    bern=[sum(coeff[j]*sp.Rational(comb(i,j),comb(deg,j)) for j in range(i+1)) for i in range(deg+1)]
    if min(bern)>=0:return 1
    assert depth<20,(poly,lo,hi,min(bern))
    mid=(lo+hi)/2
    return bernstein_nonnegative(poly,x,lo,mid,depth+1)+bernstein_nonnegative(poly,x,mid,hi,depth+1)

# Cut moment bound for each fixed triple E. Extreme complement projections have
# k copies +1, N-1-k copies -1, and one coordinate b=N-1-2k-a.
a=sp.symbols('a'); boxes=0
for n in range(7,11):
    N=n-3; c=sp.Rational(1,10) if n<10 else sp.Rational(7,100)
    breaks=sorted({0,3}|{N-2*k for k in range(N+1) if 0<N-2*k<3})
    for lo,hi in zip(breaks,breaks[1:]):
        k=int((N-(lo+hi)/2)//2); r=N-1-k;b=N-1-2*k-a
        g=0
        for h in (0,1):
            for j in range(5-h):
                l=4-h-j
                if j<=k and l<=r:
                    g+=comb(k,j)*comb(r,l)*(1+a*(j-l+h*b)/12)**6
        g=sp.expand(g/comb(N,4));h=sp.Poly(1-c*a*a-g,a)
        assert h.nth(0)==h.nth(1)==0
        p=sp.cancel(h.as_expr()/a**2)
        boxes+=bernstein_nonnegative(p,a,sp.Rational(lo),sp.Rational(hi))
    avg=1-c*sp.Rational(3*N,n-1)
    assert avg<sp.Rational(27,32)
    print("Qubit n",n,"normalized upper",avg,"<27/32")
print("Cut moment Bernstein boxes:",boxes)

# For d>=3, exact ordinary backtracking test beyond small n.
def falling(n,m):
    p=1
    for j in range(m):p*=n-j
    return p
def proj(n,m,h):
    x=F(1);p=F(1)
    for k in range(2,m):
        x=1-x/F(n-k+1);p*=x
    return (1-F(h,n))**(m-1)*p <= F(falling(n,m),n**m)
# general cutoff from original projection theorem, check finite ranges.
for m,h,start in [(7,3,9),(8,4,8)]:
    g=h*(m-1)+m-2-m*(m-1)//2
    cut=m-1+ (F((m-1)*m*(2*m-1),12*g).__ceil__())
    assert all(proj(n,m,h) for n in range(start,cut))
    print("Projection criterion",m,h,"finite start/cut",start,cut)
# Triple-partition bridge bound for dimension 3, n=7 and 8 and m=7; and n=8 m=8.
for n,m in [(7,7),(8,7),(8,8)]:
    L=F(n,3)-1
    bound=comb(n-m+2,2)*n*L**(m-1)/16
    assert bound<F(falling(n,m),3**(m-1))
    print("Triple bridge",n,m,bound)
# n=9,m=8, one bridge has exactly three steps: q(2-q)*[16/5-(2-q)/5-(2-q)^2/180].
bound=54*F(46,15)
assert bound<F(falling(9,8),3**7)
print("D3 n9 m8 bridge",bound)

# Charge pair intersections to an earlier equality; allow reversal to maximize the final gap.
def charge_counts(m,improved=False):
    ev=[(i,j) for i in range(m) for j in range(i+2,m)]
    c1=[0]*m;c2=[0]*m
    def rule(a,b,x,y):
        if b==y:return abs(a-x),b-max(a,x)
        if b<y:return b-a,y-max(b,x)
        return y-x,b-max(y,a)
    for (a,b),(x,y) in combinations(ev,2):
        p=list(range(m))
        def find(i):
            while p[i]!=i:i=p[i]
            return i
        p[find(a)]=find(b);p[find(x)]=find(y)
        if any(find(i)==find(i+1) for i in range(m-1)):continue
        z=rule(a,b,x,y)
        if improved:
            w=rule(m-1-b,m-1-a,m-1-y,m-1-x)
            z=max((z,w),key=lambda q:(q[1]>=2,q[0]))
        (c2 if improved and z[1]>=2 else c1)[z[0]]+=1
    return c1,c2
def tail(d,m,cut):
    n=sp.symbols('n');q=d/(n-d);a=(n-d*(d+1))/((d+1)*(n-d))
    c,_=charge_counts(m)
    assert cut>=2*d*(d+1)
    assert all((m-l)*(cut-d)>=d*c[l] for l in range(2,m))
    ub=1-sum(((m-l)-q*c[l])*(1+(d*d-1)*a**l+(n-d*d)*(-q)**l)/n for l in range(2,m))
    gap=sp.factor(sp.prod(n-j for j in range(m))/n**m-(1-d/n)**(m-1)*ub)
    num,den=sp.fraction(gap)
    assert all(v>=0 for v in sp.Poly(sp.expand(num.subs(n,t+cut)),t).all_coeffs())
    assert all(v>=0 for v in sp.Poly(sp.expand(den.subs(n,t+cut)),t).all_coeffs())
    print("Tail",d,m,cut,"counts",c,"shift numerator",sp.Poly(sp.expand(num.subs(n,t+cut)),t).all_coeffs())
tail(2,7,27)
tail(3,8,42)
# Sharper qubit tail for n=20..26: row-square max and spectral trace yields
# an exact polynomial lower bound on the gap on both sides of lambda=n-4.
c1,c2=charge_counts(7,True)
assert c1==[0,0,7,5,3,1,0] and c2==[0,0,31,27,11,0,0]
x=sp.symbols('x');boxes=0
for n in range(20,27):
    q=sp.Rational(2,n-2); aa=(x-2)/(n-2);bb=((n-x)/2-2)/(n-2);q2=(n+x-4)/(n-2)**2
    for l in range(2,7):
        assert (7-l-q*c1[l]-q2*c2[l]).subs(x,n)>=0
    for lo,hi,neg in [(sp.Rational(n,3),sp.Rational(n-4),False),(sp.Rational(n-4),sp.Rational(n),True)]:
        vals=[]
        for l in range(2,7):
            other=(-q)**l+(2*bb+q)**l if neg and l%2 else 2*bb**l
            vals.append((7-l-q*c1[l]-q2*c2[l])*(1+aa**l+(n-4)*(-q)**l+other)/n)
        ub=1-sum(vals);gap=sp.Rational(falling(n,7),n**7)-(1-q/(1+q))**6*ub
        boxes+=bernstein_nonnegative(sp.expand(gap),x,lo,hi)
    print("Qubit",n,"spectral row-square certificate PASS")
print("Spectral Bernstein boxes",boxes)


# Count intersection types in the refined two-collision certificate.
def exact_pair_types(m):
    from collections import Counter
    ev=[(i,j) for i in range(m) for j in range(i+2,m)]
    D=Counter();C=Counter()
    for (a,b),(x,y) in combinations(ev,2):
        p=list(range(m))
        def find(i):
            while p[i]!=i:i=p[i]
            return i
        p[find(a)]=find(b);p[find(x)]=find(y)
        if any(find(i)==find(i+1) for i in range(m-1)):continue
        s=sorted({a,b,x,y})
        if len(s)==3:
            l,g=sorted([s[1]-s[0],s[2]-s[1]]);D[l,g,0]+=1;continue
        A,B,E,J=s
        if b<x or y<a:
            l,g=sorted([B-A,J-E]);D[l,g,E-B]+=1
        elif (a,b)==(A,J) or (x,y)==(A,J):
            l,g=sorted([B-A+J-E,E-B]);D[l,g,0]+=1
        else:C[tuple(sorted([B-A,E-B,J-E]))]+=1
    return D,C
D,C=exact_pair_types(7)
assert dict(D)=={(2,2,0):12,(2,3,0):18,(2,4,0):10,(2,2,1):2,(2,3,1):2,(2,2,2):1,(3,3,0):5}
assert dict(C)=={(1,1,1):4,(1,1,2):9,(1,1,3):6,(1,1,4):3,(1,2,2):6,(1,2,3):6,(2,2,2):1}
print("Exact pair-type enumeration:",D,C)
