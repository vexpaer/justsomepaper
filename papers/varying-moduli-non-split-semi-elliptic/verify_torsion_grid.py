"""Exact finite replays of ingredients in the torsion-grid rank theorem."""
from fractions import Fraction as F
from math import prod
from random import Random


def det(mat):
    """Independent fraction Gaussian elimination, including pivot swaps."""
    a = [list(map(F, row)) for row in mat]
    out = F(1)
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k][j]), None)
        if k is None:
            return F(0)
        if k != j:
            a[k], a[j] = a[j], a[k]
            out = -out
        p = a[j][j]
        out *= p
        for k in range(j + 1, len(a)):
            c = a[k][j] / p
            for i in range(j, len(a)):
                a[k][i] -= c * a[j][i]
    return out


def theta(n, a, power, stop):
    """Coefficients of D^power of normalized logarithmic theta derivative.
    D means d/dx at x=0 with t=v^a exp(x), after subtracting the constant.
    """
    c = [0] * (stop + 1)
    for k in range(1, stop // a + 1):
        c[k*a] -= k**power
    for h in range(1, (stop+a)//n + 1):
        for k in range(1, stop // (h*n-a) + 1):
            c[k*(h*n-a)] += (-k)**power
        for k in range(1, stop // (h*n+a) + 1):
            c[k*(h*n+a)] -= k**power
    return c


rng = Random(20261218)
count = 0
for n in range(2, 33):
    for a in range(1, n):
        for j in range(9):
            c = theta(n, a, j, 3*n)
            cs = theta(n, n-a, j, 3*n)
            assert all(x == (-1)**(j+1)*y for x, y in zip(c, cs))
            if 2*a < n:
                assert not any(c[:a]) and c[a] == -1
            if 2*a == n:
                assert not any(c[:a]) and c[a] == (-1)**j-1
                if not j % 2:
                    assert not any(c)
            count += 1
    for _ in range(16):
        q = rng.randint(1, 8)
        ms = rng.sample(range(-40, 41), q)
        A = [[m**j for m in ms] for j in range(q)]
        assert det(A) == prod(m-l for k,m in enumerate(ms) for l in ms[:k])
        xs = [m*rng.choice((-1, 1)) for m in rng.sample(range(1, 41), q)]
        M = [[m**(2*j+3) for m in xs] for j in range(q)]
        assert det(M) == prod(m**3 for m in xs)*prod(m*m-l*l for k,m in enumerate(xs) for l in xs[:k])
        assert len({(a+n*r) % n for a, r in enumerate(rng.choices(range(20),k=1+n//2))}) == 1+n//2
        count += 3

for n in range(2, 33):
    for a in range(n):
        for b in range(n):
            for m, k in ((-5, 3), (0, 0), (2, 2), (4, 8), (a, b)):
                assert det([[a*a, a*m],[b*b,b*k]]) == a*b*(a*k-b*m)
                count += 1

cot = [F(-1, 3)]
for j in range(1, 24):
    cot.append(-sum(cot[i]*cot[j-1-i] for i in range(j))/(2*j+3))
assert all(x < 0 for x in cot)
print(f"{count+len(cot)} exact theta/reflection, determinant, residue and cotangent checks")
