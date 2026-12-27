#!/usr/bin/env python3
"""Exact rational certificate for the recursive mixed trace lift."""
from fractions import Fraction as Q
S=10**6
def largest(test):
    lo,hi=0,S
    while hi-lo>1:
        mid=(hi+lo)//2
        if test(mid):lo=mid
        else:hi=mid
    assert test(lo)
    return lo
# C_j = B_j^2/j^3, certified downward on the grid.
lower={2:largest(lambda t:(8*t)**2<=8*S*S),
       3:largest(lambda t:(3*t)**6<=2*S**6)}
for j in range(4,42):
    d=j//2;e=j-d
    # (2t/S)^200 <= (C_d C_e)^23 (4de/j^2)^300
    K=(lower[d]*lower[e])**23*(4*d*e)**300 * S**154
    J=j**600
    lower[j]=largest(lambda t:(2*t)**200*J<=K)
    assert lower[j]>=0
C=Q(317,500)**2
assert all(Q(lower[j],S)>=C for j in range(21,42))
# Recurrence raises C above the target uniformly once both parts >=21.
assert (2*C)**100 <= C**23 * (1-Q(1,42**2))**150
# Entropy of (q/2,1-q,q/2) >= one bit for q=23/100.
q=Q(23,100)
assert (Q(2,1)/q)**23*(1/(1-q))**77>2**100
# Final 3-part lift, exactly n=63 is balanced; n>=64 via monotonic u(n).
assert (3*(1+C))**4 * 21**9 > 63**8
u=lambda n:1-Q(3,n*n)-Q(2,n**3)
assert (1+C)**4*u(64)**3*64 > 3**5
assert 3**77 > 2**100
# Explicit n=63 numerical bound (integer comparison only).
assert (3*(1+C))**4 * 21**9 > Q(3970)**4
print('base normalized-square coefficients (grid / 10^6):',lower)
print('PASS uniform B_j >= 317/500 j^(3/2) for j>=21; mixed trace threshold a>=63, value>3970 at a=63.')

# Independent integer contraction controls for each ordered grade triple.
from itertools import product
from random import Random
rng=Random(20261224)
parts=[list(range(2)),list(range(2,5)),list(range(5,9))]
N=sum(map(len,parts))
def empty(): return [[0]*N for _ in range(N)]
def cross(p,q,sign):
    Z=empty()
    if p==q:
        for i in parts[p]:
            for j in parts[q]:
                if i>j: continue
                x=rng.randrange(-6,7) if (i!=j or sign==1) else 0
                Z[i][j]=x
                Z[j][i]=sign*x
    else:
        for i in parts[p]:
            for j in parts[q]:
                x=rng.randrange(-6,7)
                Z[i][j]=x
                Z[j][i]=sign*x
    return Z
count=0
for p,q,r in product(range(3),repeat=3):
    if p==r:continue
    for sign in (-1,1):
        for trial in range(5):
            A=empty()
            for k in parts[r]:
                for i in parts[p]:
                    A[k][i]=rng.randrange(-6,7)
            X=cross(p,q,sign);Y=cross(q,r,sign)
            full=sum(A[k][i]*X[i][j]*Y[j][k] for i,j,k in product(range(N),repeat=3))
            restricted=sum(A[k][i]*X[i][j]*Y[j][k] for i in parts[p] for j in parts[q] for k in parts[r])
            assert full==restricted
            count+=1
print('Independent full matrix contraction controls:',count,'PASS')
