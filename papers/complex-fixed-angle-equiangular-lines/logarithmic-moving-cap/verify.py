"""Exact supporting checks; the asymptotic proof is in paper.tex."""
from fractions import Fraction as F
from random import Random
from bisect import bisect_right
import sympy as s
rng=Random(291108)
checks=0
# Algebra used in the quantitative proof.
x,t,g=s.symbols('x t g')
w=1/(t*(t+2)); beta=1-g/2
identities=[
 x**3-3*x+2-(x-1)**2*(x+2),
 w-s.Rational(1,8)-(2-t)*(t+4)/(8*t*(t+2)),
 1/(t+2)-s.Rational(1,4)-(2-t)/(4*(t+2)),
 beta-beta**2*(1+g)-beta*g*(g-1)/2,
 g*(3-g)-(2-g)*(g-1)-2,
 2*g*((1+g)/2-2)-g*(g-3)]
assert all(s.factor(z)==0 for z in identities)
# Discrete logarithmic truncation: integral bound is stronger; verify
# dyadic analogue for broad synthetic defect multisets, exact ties included.
for k in range(8,41):
    d=2**(6*k)
    grid=[F(1,2**j) for j in range(k,2*k+1)]
    for sample in range(80):
        defects=sorted([F(rng.randrange(4),2**rng.randrange(max(2,k//2),3*k+1))
                        for _ in range(rng.randrange(1,160))])
        mass=sum(defects)
        vals=[a*(len(defects)-bisect_right(defects,a)) for a in grid]
        assert sum(vals)<=2*mass
        assert min(vals)*len(grid)<=2*mass
        checks+=2
# Nonnegative symmetric matrix moment inequality, including sparse and
# non-matching weighted edges. This does not assume geometric realizability.
for n in range(2,15):
    for trial in range(80):
        c=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i):
                c[i][j]=c[j][i]=rng.randrange(11)
        c2=[[sum(c[i][k]*c[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
        mixed=sum(c[i][j]**2*c[i][k]**2 for i in range(n) for j in range(n) for k in range(n) if j!=k)
        off=sum(c2[i][j]**2 for i in range(n) for j in range(n) if i!=j)
        assert mixed<=off
        assert sum(x**4 for row in c for x in row)==sum(c2[i][i]**2 for i in range(n))-mixed
        checks+=2
# Exact pair reconstruction with rational complex vectors, varied lengths
# and phases: signed parity identities and pair centroid/deficit relation.
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def conj(a):return a[0],-a[1]
def scale(a,k):return a[0]*k,a[1]*k
def ab2(a):return a[0]**2+a[1]**2
def inner(x,y):return tuple(map(sum,zip(*(mul(conj(a),b) for a,b in zip(x,y)))))
def vec():return [(F(rng.randrange(-5,6),3),F(rng.randrange(-5,6),7)) for _ in range(4)]
def comb(x,y,k):return [scale(add(a,scale(b,k)),F(1,2)) for a,b in zip(x,y)]
for _ in range(4000):
    p,m,r,l=vec(),vec(),vec(),vec()
    a,b=comb(p,m,1),comb(p,m,-1)
    c,d=comb(r,l,1),comb(r,l,-1)
    A,J,E,Fv=inner(a,c),inner(a,d),inner(b,c),inner(b,d)
    pp,pm,mp,mm=map(ab2,[inner(p,r),inner(p,l),inner(m,r),inner(m,l)])
    assert (pp+pm+mp+mm)/4==sum(map(ab2,[A,J,E,Fv]))
    assert (pp-pm-mp+mm)/8==add(mul(conj(A),Fv),mul(conj(J),E))[0]
    assert (pp-pm+mp-mm)/8==add(mul(conj(A),J),mul(conj(E),Fv))[0]
    N=(inner(p,p)[0]+inner(m,m)[0])/2
    q=2*inner(a,a)[0]-N
    assert ab2(inner(p,m))==q*q+4*inner(a,b)[1]**2
    assert 3-N==2-2*inner(a,a)[0]+q+1
    checks+=5
print(f'{checks:,} exact supporting arithmetic checks; {len(identities)} symbolic identities passed.')
