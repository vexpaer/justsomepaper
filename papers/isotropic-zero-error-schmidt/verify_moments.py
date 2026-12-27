from fractions import Fraction as Q
from itertools import product, combinations
from math import prod

def subsets(n):
    return [frozenset(T) for j in range(n+1) for T in combinations(range(n),j)]

# Independent word-pair contraction, retaining both branches of every pair:
def unscaled_moment(words,T):
    n=len(words[0])
    return Q(sum(all(x[i]==y[i] for i in range(n) if i not in T)
                 for x in words for y in words),len(words))

count=0
for dims in [(2,), (2,2), (2,4,3), (3,3), (3,3,4), (4,5,6), (2,3,5,2)]:
    n=len(dims); SS=subsets(n)
    for k in range(2,min(dims)+1):
        for rs in product([Q(0),Q(1,10),Q(1,4),Q(1,2),Q(1)],repeat=n):
            if prod(1+r for r in rs)>k:
                continue
            w={S:prod(rs[i] for i in S)/(k-1) for S in SS if S}
            w[frozenset()]=1-sum(w.values())
            assert all(x>=0 for x in w.values())
            seeds={S:[tuple(a if i in S else 0 for i in range(n))
                      for a in range(k if S else 1)] for S in SS}
            for T in SS:
                assert sum(w[S]*unscaled_moment(seeds[S],T) for S in SS)==prod(1+rs[i] for i in T)
                count+=1

# At the upper rank-3 circle, represent amplitudes times sqrt(2)
# by [1,2*y,2*x,0]; collision formula independently gives each fidelity.
circle=0
for a,b in product(range(1,18),repeat=2):
    t=Q(min(a,b),max(a,b))
    x=(1-t*t)/(2*(1+t*t)); y=t/(1+t*t)
    coeff=dict(zip(product(range(2),repeat=2),[1,2*y,2*x,0]))
    assert sum(c*c for c in coeff.values())==2
    for T in subsets(2):
        ans=sum(coeff[u]*coeff[v] for u,v in product(coeff,repeat=2)
                if all(u[i]==v[i] for i in range(2) if i not in T))/(2*(2**len(T)))
        assert ans==prod((Q(1,2)+[x,y][i]) for i in T)
        circle+=1

# Check the deleted rook eigenvalue in exact squared form for rational weights.
deleted=0
for u,v in product(range(1,20),repeat=2):
    # The shifted matrix is the weighted two-edge star; its square
    # maps the center to (u^2+v^2)/4 times the center.
    A=[[0,Q(v,2),Q(u,2)],[Q(v,2),0,0],[Q(u,2),0,0]]
    B=[[sum(A[i][k]*A[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    assert B[0]==[Q(u*u+v*v,4),0,0]
    assert B[1][2]**2==B[1][1]*B[2][2]
    deleted+=1
# Historical threshold squared: ((2+sqrt(2))/4)^2 < 3/4 iff (4 sqrt(2))^2 < 6^2.
assert 32<36
print(f"Exact word-contraction moments: {count}")
print(f"Exact circular construction moments: {circle}")
print(f"Exact weighted deleted-star checks: {deleted}")

# Independent full-matrix cofactor check of the resolvent formula.
def det(A):
    A=[row[:] for row in A]
    ans=Q(1)
    for i in range(len(A)):
        p=next((j for j in range(i,len(A)) if A[j][i]),None)
        if p is None:
            return Q(0)
        if p!=i:
            A[p],A[i]=A[i],A[p]; ans=-ans
        x=A[i][i]; ans*=x
        for j in range(i+1,len(A)):
            f=A[j][i]/x
            for k in range(i+1,len(A)):
                A[j][k]-=f*A[i][k]
    return ans
resolvent=0
for dims in [(2,), (2,2), (2,3), (2,2,2), (2,3,2), (3,4)]:
    n=len(dims); SS=subsets(n)[1:]
    D=prod(dims); words=list(product(*(range(d) for d in dims)))
    for seed in range(1,5):
        w={T:Q((seed*j+j*j)%7+1,seed+j) for j,T in enumerate(SS,1)}
        W=sum(w.values())
        ell={S:sum(w[T] for T in SS if T&S) for S in SS}
        g=min(ell.values())
        for den in (2,3,7,13):
            delta=g/den
            B=[[((W-delta) if a==b else Q(0))-
                sum(w[T]/prod(dims[i] for i in T) for T in SS
                    if all(a[i]==b[i] for i in range(n) if i not in T))
                for b in words] for a in words]
            target=(-1/delta+sum(prod(dims[i]-1 for i in S)/(ell[S]-delta) for S in SS))/D
            assert det([row[1:] for row in B[1:]])==det(B)*target
            resolvent+=1
print(f"Exact heterogeneous resolvent cofactor checks: {resolvent}")

# Exact boundary seeds, independently checked via diagonal word contractions.
boundary=0
for d in [(2,2),(2,3,3),(3,2,4),(4,3),(2,2,2,2)]:
    n=len(d); words=list(product(*(range(m) for m in d)))
    D=prod(d)
    for early in product([Q(1,16),Q(1,8),Q(1,6),Q(1,4)],repeat=n-1):
        P=prod(1+(m-1)*a for m,a in zip(d,early))
        tail=(2/P-1)/(d[-1]-1)
        if not 0<tail<1:
            continue
        a=early+(tail,)
        f=[1/(1+(m-1)*v*v) for m,v in zip(d,a)]
        x={z:2-prod(1+a[i]*(d[i]*(z[i]==0)-1) for i in range(n)) for z in words}
        assert x[(0,)*n]==0
        assert all(x[z]>0 for z in words[1:])
        norm=sum(v*v for v in x.values())
        assert norm>0
        for T in subsets(n):
            R=[i for i in range(n) if i not in T]
            bins={}
            for z,v in x.items():
                key=tuple(z[i] for i in R)
                bins[key]=bins.get(key,Q(0))+v
            moment=sum(v*v for v in bins.values())/(norm*prod(d[i] for i in T))
            assert moment==prod(f[i] for i in T)
            boundary+=1
print(f"Exact Fourier-boundary construction moments: {boundary}")

# Rational endpoints and invariant transform for the three-copy comparison.
F=Q(7202937,10000000); r=2*F-1; s=Q(5531,20000); t=Q(3661,5000)
a=(2+2*t)/3; b=Q(1,2)+(1-2*t)**2/6; c=2*(1-t*t)/3
e=(3*r*r-s*b)/(1-s); o=(3*r+r**3-s*(a+c))/(1-s); d=(r**3-s*c)/(1-s)
assert 0<e<1 and 0<2*d<o and o*o<8*e*(1-e) and 8*F**3>2
assert r**4+78*r*r-15>0
F=Q(721118,1000000); w=3*F**2*(1-F)-2*(1-F)**3-Q(3,8)
assert 0<3-8*F**3 and w>0 and w*w>3*(3-8*F**3)
p1=((1+2*t)**2+2)/24; p3=(1-2*t)**2/24; p=(Q(3,8),p1,Q(5,8)-p1-p3,p3)
K=[[1,1,1,1],[3,1,-1,-3],[3,-1,-1,3],[1,-1,1,-1]]
assert [sum(a*b for a,b in zip(row,p)) for row in K]==[1,a,b,c]
print("Exact three-copy gap: coherence < 0.7202937 <= Schmidt threshold < 0.721118")

# The all-copy parity construction replay: exact rational root brackets and
# remaining odd mass after the explicit high-distance and odd-top allocations.
from math import comb
def parity(n,r):
    return ((1+r)**n+(1-r)**n)/2-1, ((1+r)**n-(1-r)**n)/2
def test_value(n,r):
    e,o=parity(n,r)
    return e+o*o/(8*e)-1
couplings=0
for n in range(3,81):
    lo,hi=Q(1,2*n),Q(4,3*n)
    assert test_value(n,lo)<0<test_value(n,hi)
    for __ in range(30):
        m=(lo+hi)/2
        if test_value(n,m)>0:
            hi=m
        else:
            lo=m
    for r in (lo,hi):
        e,o=parity(n,r);u=o/(4*e)
        assert Q(1,2)<u and 2*u*u<1
        mo={j:comb(n,j)*r**j/o for j in range(1,n+1,2)}
        me={j:comb(n,j)*r**j/e for j in range(2,n+1,2)}
        for j in range(4,n+1,2):
            mo[1]-=me[j]/2
            mo[j-1]-=me[j]/2
        if n%2:
            mo[n-2]-=mo[n]
            mo[n]=0
        assert all(v>=0 for v in mo.values())
        assert sum(mo.values())+(2*comb(n,n)*r**n/o if n%2 else 0)==me[2]
        couplings+=1
print(f"Exact all-copy parity-coupling checks near the algebraic endpoints: {couplings}")

# Rank-four plane couplings close to q**n=4. Exact rational root brackets
# check positivity of the allocations; algebra in the manuscript fixes totals
# at the true endpoint.
planes=0
for n in range(3,81):
    lo,hi=Q(4,3*n),Q(9,5*n)
    assert (1+lo)**n<4<(1+hi)**n
    for __ in range(30):
        m=(lo+hi)/2
        if (1+m)**n>4:
            hi=m
        else:
            lo=m
    for r in (lo,hi):
        M={j:comb(n,j)*r**j for j in range(1,n+1)}
        reserve=3*(1-r)**n/4
        assert M[2]>reserve
        for j in range(4,n+1,2):
            M[1]-=M[j]; M[j-1]-=M[j]
        if n%2:
            M[n-2]-=M[n]; M[n]=0
        assert all(M[j]>=0 for j in range(1,n+1,2))
        planes+=1
print(f"Exact rank-four plane allocation checks: {planes}")
