"""Exact rational spot checks of the constructive finite PPT certificates."""
from fractions import Fraction as F
from math import prod

def check_schur(c, v, m):
    n = len(v)
    ds = m*m-1
    q = [[m*abs(c[i][j])*v[j]/(v[i]*ds) if i != j else F(1,m+1)
          for j in range(n)] for i in range(n)]
    rows = [sum(row) for row in q]
    assert all(row <= 1 for row in rows)
    assert all(
        m-1 >= sum(abs(c[i][j])*v[j]/v[i] for j in range(n) if j != i)
        for i in range(n))
    for i in range(n):
        assert 1 <= (m+1)*q[i][i]
        assert -(m-1)*q[i][i] <= 1
        for j in range(i+1,n):
            for a,b in [(m-1,1),(m+1,-1)]:
                off = (b-F(a,ds))*c[i][j]
                assert a*a*q[i][j]*q[j][i] == off*off

# Nonconstant row sums, nonconstant Perron vector, negative phase.
for w in range(1,14):
    t = F(w,40)
    c = [[1,t,-2*t], [t,1,t], [-2*t,t,1]]
    # We also use a positive supervector with the same row upper bound.
    for v in ([F(1), F(1), F(1)], [F(3), F(2), F(3)]):
        for m in (2,3,7):
            check_schur(c,v,m)
# An integer-radius Schur block making the optimal partial-trace
# inequality tight, and its heterogeneous product.
a = [[1,1,1],[1,1,1],[1,1,1]]
b = [[1,F(1,2)],[F(1,2),1]]
check_schur(a,[F(1)]*3,3)
check_schur([[a[i][j]*b[u][v] for j in range(3) for v in range(2)]
             for i in range(3) for u in range(2)], [F(1)]*6,5)
print('Schur certificates: 80 exact checks')

def beta(r,m):
    return (m*r-1+max(0,r-m))/(m*m-1)

def check_branch(d,f,m):
    # Isotropic partial transpose eigenvalues; PPT branches discarded.
    plus=(1+d*f)/(d*(d+1))
    minus=(1-d*f)/(d*(d-1))
    ps=d*(d+1)//2
    pa=d*(d-1)//2
    r=max(1,d*f)
    if r==1:
        s,a=plus/(m+1),minus/(m+1)
    elif r<=m:
        s,a=plus/(m+1),-minus/(m-1)
    else:
        a=-minus/(m-1)
        s=F(d-1,d+1)*a
    assert s>=0 and a>=0 and (d+1)*s >= (d-1)*a
    for x,z in [(plus,s),(minus,a)]:
        assert -(m-1)*z<=x<=(m+1)*z
    assert ps*s+pa*a == beta(F(r),m)

for d in range(2,10):
    for j in range(21):
        for m in range(2,12):
            check_branch(d,F(j,20),m)
print('Isotropic certificate sectors: 1680 exact checks')

def check_product(factors,m):
    r=prod(d*f for d,f in factors)
    lower_trace=F(0)
    for idx in range(2**len(factors)):
        eigen_num,rank=F(1),1
        for k,(d,f) in enumerate(factors):
            sg=(-1)**((idx>>k)&1)
            eigen_num *= (1+sg*d*f)/(d*(d+sg))
            rank *= d*(d+sg)//2
        if r<=m:
            q=(m*abs(eigen_num)-eigen_num)/(m*m-1)
        else:
            q=(r*abs(eigen_num)-eigen_num)/((r+1)*(m-1))
        assert -(m-1)*q<=eigen_num<=(m+1)*q
        lower_trace += rank*q
    assert lower_trace == beta(r,m)

for a in range(2,6):
    for b in range(2,6):
        for m in range(2,10):
            check_product([(a,F(2,3)),(b,F(3,4)),(3,F(4,5))],m)
print('Heterogeneous product certificates: 128 exact checks')

# On d=3, erasure success p=1/2 gives mean rank 2. On every
# tested block the tail forces one extra resource dimension.
from math import comb
for n in range(1,20):
    weights=[F(comb(n,k),2**n) for k in range(n+1)]
    ranks=[F(3**k) for k in range(n+1)]
    assert sum(p*beta(r,2**n) for p,r in zip(weights,ranks))>1
    assert sum(p*beta(r,2**n+1) for p,r in zip(weights,ranks))<=1
print('Erasure strict-rounding witnesses: 19 exact checks')
