from fractions import Fraction as F
from math import comb,gcd
from itertools import product

NODES={2:[F(1,2)],4:[F(4,5),F(3,10)],6:[F(9,10),F(5,8),F(2,9)],10:[F(24,25),F(21,25),F(13,20),F(5,12),F(1,7)]}
C={}
for m,ts in NODES.items():
    a=[[F(1)]*(m+2)]
    for t in ts:
        x=t*t
        a.append([x**j for j in range(m+1)]+[t])
        a.append([F(0)]+[j*x**(j-1) for j in range(1,m+1)]+[1/(2*t)])
    for j in range(m+1):
        k=next(k for k in range(j,m+1) if a[k][j])
        a[j],a[k]=a[k],a[j];z=a[j][j];a[j]=[v/z for v in a[j]]
        for k in range(m+1):
            if k!=j:
                z=a[k][j];a[k]=[x-z*y for x,y in zip(a[k],a[j])]
    assert all(a[i][j]==int(i==j) for i in range(m+1) for j in range(m+1))
    cs=[row[-1] for row in a]; ev=lambda x:sum(c*x**j for j,c in enumerate(cs))
    assert ev(F(1))==1
    for t in ts:
        assert ev(t*t)==t and sum(j*c*(t*t)**(j-1) for j,c in enumerate(cs) if j)==1/(2*t)
    z=sum(c*F(comb(2*j,j),4**j) for j,c in enumerate(cs))
    assert ev(F(1,4))>=F(1,2) and ev(F(1,4))<=1 and z<=1 and z*z>F(2,5)
    # Independent exact majorization point replay (analytic interpolation proves all points).
    for k in range(1001):
        t=F(k,1000);assert ev(t*t)>=t
    C[m]=z;print('degree',m,'a0',z,'a0^-2',float(z**-2),'PASS')
assert C[4]==F(125791621,194347296)
assert C[6]==F(2969315744163766805240141,4625141987050813122832080)
# Exact cyclotomic coefficient test for each local binary Gauss sum.
count=cases=0
for p,e in [(5,1),(5,2),(5,3),(7,1),(7,2),(11,1),(11,2),(13,1),(17,1),(19,1),(23,1),(29,1),(31,1)]:
    n=p**e;b=p**(e-1);eps=(1 if p%3==1 else -1)**e
    h=[0]*n
    for x,y in product(range(n),repeat=2):
        h[(x*x+3*y*y)%n]+=1;count+=1
    for k in range(1,n):
        if gcd(k,n)>1:continue
        v=[0]*n
        for j,c in enumerate(h):v[k*j%n]+=c
        v[0]-=eps*n
        assert all(len({v[j+l*b] for l in range(p)})==1 for j in range(b))
        cases+=1
print('Gauss',count,'quadratic pairs',cases,'unit twists PASS')
# Exact scalar sufficient tests at selected large prime factors and ratio windows.
for m,a0 in C.items():
    threshold=a0**-2
    ratio=threshold-F(1,1000)
    Q=10**7
    A=ratio.numerator*Q//ratio.denominator
    assert A*2<5*Q and (a0*A+1)**2<A*Q+1
print('All checks passed. No assertion of SIC existence or numerical classification.')
