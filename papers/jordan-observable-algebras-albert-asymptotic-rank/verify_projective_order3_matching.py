"""Exact rational replay of the order-three matching Gram certificates."""
from fractions import Fraction as F
from random import Random

V = [v for v in __import__('itertools').product(range(3), repeat=3)
     if next((u for u in v if u), None) == 1]
n = len(V)
rng = Random(713)
assert n == 13
inc = [[sum(x*y for x,y in zip(p,l)) % 3 == 0 for l in V] for p in V]

def match():
    order = list(range(n))
    rng.shuffle(order)
    m = {}
    def augment(i, seen):
        options = [j for j in range(n) if inc[i][j]]
        rng.shuffle(options)
        for j in options:
            if j in seen:
                continue
            seen.add(j)
            if j not in m or augment(m[j], seen):
                m[j] = i
                return True
        return False
    assert all(augment(i, set()) for i in order)
    return tuple(next(j for j in m if m[j] == i) for i in range(n))

def certify_positive(G):
    # A principal block of order 12 is positive definite, and all row
    # sums vanish. Thus the full matrix is PSD with only constants null.
    m = [row[:-1] for row in G[:-1]]
    for i in range(n-1):
        d = m[i][i]
        assert d > 0
        for j in range(i+1,n-1):
            for k in range(i+1,n-1):
                m[j][k] -= m[j][i]*m[i][k]/d

def witness(N, sm):
    x = (sm-1)/3
    y = -(1+6*x)/6
    A = [[F(1) if i==j else x if N[i][j] or N[j][i] else y
          for j in range(n)] for i in range(n)]
    assert all(sum(row)==0 for row in A)
    assert min(map(min,A)) >= -F(1,2)
    certify_positive(A)
    C = [[sum(A[i][k]*N[k][j] for k in range(n)) for j in range(n)]
         for i in range(n)]  # sqrt(3) times the true cross Gram
    for i in range(n):
        for j in range(n):
            assert C[i][j] == sum(N[i][k]*A[k][j] for k in range(n))
            if i==j:
                assert C[i][j]==sm
            elif N[i][j]:
                assert C[i][j]==(3-sm)/3
            else:
                assert C[i][j]>=-F(23,42)
    return n*n

matches = sorted({match() for _ in range(1000)})[:64]
assert len(matches)==64
checks = 0
for perm in matches:
    N = [[int(inc[i][j]) for j in perm] for i in range(n)]
    assert all(sum(N[i][k]*N[j][k] for k in range(n))==1+3*(i==j)
               for i in range(n) for j in range(n))
    assert all(N[i][i]==1 for i in range(n))
    for i in range(n):
        for j in range(n):
            if N[i][j]:
                assert sum(N[i][k]*N[k][j] for k in range(n))==1+(i!=j)
    for k in range(7):
        checks += witness(N, F(3,4)+k*(F(15,14)-F(3,4))/6)
print(f'{len(matches)} matchings; {checks} exact cross-pair comparisons; '
      'all 448 centered Gram blocks certified PSD')
