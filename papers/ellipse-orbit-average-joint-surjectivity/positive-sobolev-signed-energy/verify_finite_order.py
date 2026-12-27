"""Exact algebra checks for the finite-order nonlinear construction."""
from fractions import Fraction as F
from itertools import product
from random import Random
def det(A):
    if len(A)==0: return 1
    return sum((-1)**j*A[0][j]*det([r[:j]+r[j+1:] for r in A[1:]]) for j in range(len(A)))
rng=Random(2103)
cycles=0
for q in (3,4):
    L=[[2*(i==j)-((i+1)%q==j)-((i-1)%q==j) for j in range(q)] for i in range(q)]
    H=[[L[i][j]-L[q-1][j]-L[i][q-1]+L[q-1][q-1] for j in range(q-1)] for i in range(q-1)]
    minors=[det([r[:k] for r in H[:k]]) for k in range(1,q)]
    assert all(x>0 for x in minors)
    print(f"q={q}: restricted cycle Laplacian leading minors {minors}")
    for trial in range(1000):
        a=F(rng.randint(-200,200),11)
        z=[F(rng.randint(-100,100),17) for j in range(q-1)]
        z.append(-sum(z))
        t=[a+F(j,q)+z[j] for j in range(q)]
        t2=[a+F(1,q)+F(j,q)+z[(j+1)%q] for j in range(q)]
        assert t2==t[1:]+[t[0]+1]
        assert sum(z)==0
        cycles+=1
assert 5%3 and 5%2
reg=0
for N,k in product(range(2,31),range(1,6)):
    s={N:N+k+4}
    for j in range(N-1,1,-1): s[j]=s[j+1]+N+4
    for i in range(2,N+1):
        assert s[i]-1>=N+k+3
        for j in range(i+1,N+1):
            assert s[i]-1>=s[j]+j+2
            reg+=1
print(f"exact cyclic phase checks: {cycles} PASS")
print(f"frequency 5 exclusions: PASS")
print(f"finite order Sobolev regularity inequalities: {reg} PASS")

