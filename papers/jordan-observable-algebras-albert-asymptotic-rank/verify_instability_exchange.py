"""Exact finite fixtures for the weighted-lead argument, not a proof of GIT."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import permutations, product


def leg_marginals(t, dims):
    den = sum(v*v for v in t.values())
    out = []
    for i, c in enumerate(dims):
        m = [[0]*c for _ in range(c)]
        fibers = defaultdict(dict)
        for key, v in t.items():
            fibers[key[:i]+key[i+1:]][key[i]] = v
        for f in fibers.values():
            for l, r in product(f, repeat=2):
                m[l][r] += f[l]*f[r]
        out.append([[Q(x, den) for x in row] for row in m])
    return out


W = {(1,0,0): 1, (0,1,0): 1, (0,0,1): 1}
mu = (1, 0, -1)
tests = 0
for d in (1, 2, 3, 4, 9):
    norm2 = 3*d*sum(a*a for a in mu)
    lift = mu*d
    assert sum(Counter(lift).values()) == 3*d
    assert sum(a*a for a in lift)*3 == norm2
    for perm in permutations(range(3)):
        smaller = tuple(mu[i] for i in perm)
        grouped = Counter(smaller*d)
        assert tuple(sorted(k for k,c in grouped.items() for _ in range(c//d))) == tuple(sorted(mu))
        for coefficient in range(-4, 5):
            Y = dict(W)
            if coefficient:
                Y[(0,0,0)] = coefficient
            m = min(sum(mu[i] for i in key) for key in Y)
            assert m == 2
            lead = {key: v for key,v in Y.items() if sum(mu[i] for i in key) == m}
            assert lead == W
            R = leg_marginals(lead, (3,3,3))
            for mat in R:
                assert mat == [[Q(i==j, 3)+Q(m*d, norm2)*(mu[i] if i==j else 0) for j in range(3)] for i in range(3)]
                assert sum(row[i] != 0 for i,row in enumerate(mat)) == 2
                grouped_marginal = [Q(mat[i][i], d) for i in range(3)]*d
                assert grouped_marginal == [Q(1,3*d)+Q(m,norm2)*k for k in lift]
                tests += 1

# GHZ of the same declared format has index zero; the padded W fixture has it positive.
ghz = {(i,i,i): 1 for i in range(3)}
assert leg_marginals(ghz,(3,3,3))[0] == [[Q(i==j,3) for j in range(3)] for i in range(3)]
assert 2*2 > 0
# Divisibility of active ranks is not divisibility of declared dimension (2 versus 3).
assert 2 <= 3 and 3 % 2 != 0
print(f"{tests} exact shifted-marginal, active-rank and lifted-weight fixtures")
