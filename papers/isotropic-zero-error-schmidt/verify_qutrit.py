"""Exact symbolic replay of the rank-five witness (Python standard library)."""
from fractions import Fraction as F
from itertools import combinations, permutations

radicand=2

def z(x): return (F(x), F(0))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def neg(a): return tuple(-x for x in a)
def sub(a,b): return add(a,neg(b))
def mul(a,b): return (a[0]*b[0]+radicand*a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def det(a):
    n=len(a); out=z(0)
    for p in permutations(range(n)):
        q=z(1)
        for i,j in enumerate(p): q=mul(q,a[i][j])
        if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2: q=neg(q)
        out=add(out,q)
    return out
def positive(a):
    x,y=a
    if x>=0 and y>=0: return bool(x or y)
    if x<=0 and y<=0: return False
    return x*x>radicand*y*y if x>0 else radicand*y*y>x*x

t=(-F(1),F(3,2)); w=(F(5,3),F(2,3)); L=(F(9),F(6))
assert positive(w) and sub(add(mul(z(2),mul(t,t)),mul(z(4),t)),z(7))==z(0)
cross=[[add(z(2),w),add(z(4),mul(z(4),w))],
       [add(z(1),w),add(z(3),mul(z(4),w))]]
for row,x in zip(cross,[t,z(1)]):
    assert add(mul(row[0],t),row[1])==mul(L,x)
assert mul(add(mul(t,t),z(4)),mul(add(t,z(4)),add(t,z(4))))==mul(
    add(add(mul(t,t),mul(z(4),t)),z(6)),add(add(mul(t,t),mul(z(4),t)),z(6)))

# Use an unnormalized orbit basis: same leading principal determinants.
M=[[3,1,1],[1,3,0],[2,0,2]]
N=[[sub(sub(L if i==j else z(0),z(M[i][j])),mul(w,z([2,2,1][j])))
    for j in range(3)] for i in range(3)]
expected=[(F(8,3),F(14,3)),(F(85,3),F(40,3)),(F(0),F(4))]
assert [det([row[:k] for row in N[:k]]) for k in [1,2,3]]==expected
assert all(positive(x) for x in expected)

# Independent all-support replay: lambda I minus the 5x5 objective is PSD.
for S in combinations(range(9),5):
    A=[[sub(sub(L if i==j else z(0),z((i//3==j//3)+(i%3==j%3))),w)
        for j in S] for i in S]
    for k in range(1,6):
        for I in combinations(range(5),k):
            d=det([[A[i][j] for j in I] for i in I])
            assert d==z(0) or positive(d), (S,I,d)
print("Two-qutrit rank five: all 126 supports, all exact principal minors.")
print("Cross attains product moments; the non-cross orbit matrix is strictly smaller.")

# Rank seven in Q(sqrt(5)), unnormalized orbit basis.
radicand=5
phi=(F(1,2),F(1,2)); root=(F(0),F(1)); L=add(z(3),root)
x=[z(1),mul(z(F(1,2)),phi),sub(phi,z(1))]
assert all(positive(a) for a in x)
T=((3,2,1),(1,4,0),(2,0,2))
for i in range(3):
    assert add(add(mul(z(T[i][0]),x[0]),mul(z(T[i][1]),x[1])),mul(z(T[i][2]),x[2]))==mul(L,x[i])
assert add(add(z(2),mul(z(4),mul(x[1],x[1]))),mul(x[2],x[2]))==z(5)
assert add(add(z(2),mul(z(4),x[1])),x[2])==mul(root,mul(phi,phi))
assert L==mul(z(2),mul(phi,phi))
print("Two-qutrit rank seven: exact golden-ratio Perron seed and all product moments.")
