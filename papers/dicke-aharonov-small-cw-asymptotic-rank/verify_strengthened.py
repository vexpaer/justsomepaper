"""Exact rational phase bounds and modular gluing identity diagnostics."""
from fractions import Fraction as F
from functools import lru_cache
from random import Random

@lru_cache(None)
def ln(x):
    x=F(x)
    if x<1:
        a,b=ln(1/x)
        return -b,-a
    z=(x-1)/(x+1)
    s=2*sum((z**(2*i+1)/F(2*i+1) for i in range(64)),F(0))
    return s,s+2*z**129/(129*(1-z*z))
def plus(x,y):return x[0]+y[0],x[1]+y[1]
def times(a,x):return min(a*x[0],a*x[1]),max(a*x[0],a*x[1])
def entropy(t):return plus(times(-t,ln(t)),times(t-1,ln(1-t)))
def v(t):return 1-t+t*t/(4*(1-2*t))
def checkF(q,t):
    return plus(plus(entropy(t),times(-1,entropy(F(1,3)))),times(v(t)-F(3,4),ln(q)))
def df(q,t):
    return plus(ln((1-t)/t),times(-1+t*(1-t)/(2*(1-2*t)**2),ln(q)))
a,b=F(1527,10000),F(1529,10000)
q=F(723,100)
assert df(q,a)[0]>0>df(q,b)[1]
assert checkF(q,a)[1]+(b-a)*df(q,a)[1]<0
assert checkF(F(724,100),F(61,400))[0]>0
assert 4*entropy(F(1,3))[0]>ln(F(724,100))[1]
print('Rational log intervals: 7.23 < real laser transition < 7.24.')

def tr(m):return list(map(list,zip(*m)))
def mul(a,b,p):return [[sum(x*y for x,y in zip(r,c))%p for c in zip(*b)] for r in a]
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def echelon(M,p):
    A=[[x%p for x in r] for r in M]; count=0
    for j in range(len(A[0])):
        i=next((i for i in range(count,len(A)) if A[i][j]),None)
        if i is None:continue
        A[i],A[count]=A[count],A[i]
        x=pow(A[count][j],-1,p);A[count]=[(u*x)%p for u in A[count]]
        for k in range(len(A)):
            if k==count:continue
            l=A[k][j]; A[k]=[(u-l*v)%p for u,v in zip(A[k],A[count])]
        count+=1
        if count==len(A):break
    return count,A
def inv(a,p):
    n=len(a)
    r,m=echelon([u+v for u,v in zip(a,eye(n))],p)
    assert r==n and [u[:n] for u in m]==eye(n)
    return [u[n:] for u in m]

rng=Random(1798);nc=nr=0
for p in [3,5,7,11]:
 for n in range(2,9):
    J=eye(n);J[0][0],J[0][1],J[1][0],J[1][1]=0,1,-1,1
    S=mul(inv(J,p),tr(J),p)
    assert S[0][0]==S[1][1]==p-1 and S[0][1]==p-2 and S[1][0]==0
    for _ in range(24):
        g=[[rng.randrange(p) for i in range(n)] for j in range(n)]
        if echelon(g,p)[0]<n:continue
        d=mul(mul(g,J,p),tr(g),p)
        assert mul(inv(d,p),tr(d),p)==mul(mul(inv(tr(g),p),S,p),tr(g),p)
        nc+=1
        I=eye(n)
        # Mode slices of normalized A=B=I, D=d, ordered blocks.
        T={(0,i+1,j+1):I[i][j] for i in range(n) for j in range(n)}
        T.update({(i+1,0,j+1):I[i][j] for i in range(n) for j in range(n)})
        T.update({(i+1,j+1,0):d[i][j] for i in range(n) for j in range(n)})
        for mode in range(3):
            signs=[k for k in range(3) if k!=mode]
            for a in [0,1]:
                u=[a]+[rng.randrange(p) for _ in range(n-1)]+[1]
                M=[[sum(u[x[mode]]*v for x,v in T.items() if x[signs[0]]==i and x[signs[1]]==j)%p
                    for j in range(n+1)] for i in range(n+1)]
                rk=echelon(M,p)[0]
                assert rk==2 if a==0 else rk>=n
                nr+=1
print(f'{nc} modular congruence/cosquare and {nr} slice-rank diagnostics passed.')

