"""Independent exact checks of cotangent coefficients and moment separation."""
from fractions import Fraction as F
from math import factorial, prod
from itertools import combinations
from random import Random

N=24
d=[-F(1,3)]
for j in range(1,N):
    d.append(-sum(d[i]*d[j-1-i] for i in range(j))/(2*j+3))
# Independently multiply cot x by sin x and recover cos x.
sn=[F((-1)**j,factorial(2*j+1)) for j in range(N+1)]
cs=[F((-1)**j,factorial(2*j)) for j in range(N+1)]
assert all(x<0 for x in d)
for j in range(N+1):
    assert sn[j]+sum(d[i]*sn[j-i-1] for i in range(j))==cs[j]

def det(A):
    z=F(1)
    A=[[F(x) for x in row] for row in A]
    for k in range(len(A)):
        pp=next(i for i in range(k,len(A)) if A[i][k])
        if pp!=k:
            A[k],A[pp]=A[pp],A[k]
            z=-z
        q=A[k][k]
        z*=q
        for i in range(k+1,len(A)):
            s=A[i][k]/q
            for j in range(k+1,len(A)):
                A[i][j]-=s*A[k][j]
    return z

rng=Random(2118)
trials=0
for parity in (0,1):
    pool=list(range(2-parity,82,2))
    for n in range(1,11):
        for _ in range(22):
            m=[x*rng.choice((1,-1)) for x in rng.sample(pool,n)]
            expected=prod(m)*prod(y*y-x*x for x,y in combinations(m,2))
            assert det([[x**(2*j+1) for x in m] for j in range(n)])==expected!=0
            if not parity:
                inv_first=det([[x**(2*j-1) if j else F(1,x) for x in m] for j in range(n)])
                assert inv_first==F(expected,prod(x*x for x in m))
            trials+=1
assert not ({4*j+2 for j in range(N)} & {4*j+3 for j in range(N)})
print(N, 'exact cotangent coefficients;', trials, 'signed moment determinant checks')
