"""Exact finite signed-permutation twirl checks for the E9 bridge.

Uses only integer arithmetic. P2 = 2 P_minus, and S is the *sum*
of the 48 signed-permutation conjugations on a two-qutrit matrix.
Checks S(X) P2 = 8 Tr(P2 X) P2 on every elementary matrix.
"""
from itertools import permutations, product

D = 3
N = D * D
WORDS = list(product(range(D), repeat=2))
P2 = [[int(i == j) - int(WORDS[i] == WORDS[j][::-1])
       for j in range(N)] for i in range(N)]

def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(N))
             for j in range(N)] for i in range(N)]

def scaled(a, s):
    return [[s * x for x in row] for row in a]

assert mm(P2, P2) == scaled(P2, 2)
assert sum(P2[i][i] for i in range(N)) == 6

perms = list(permutations(range(D)))
signs = list(product((-1, 1), repeat=D))
# Build the complete actions of the 48 U \otimes U matrices.
actions = []
for p, eps in product(perms, signs):
    dst = [D * p[i] + p[j] for i, j in WORDS]
    sgn = [eps[i] * eps[j] for i, j in WORDS]
    actions.append((dst, sgn))
assert len(actions) == 48

def group_sum(i, j):
    out = [[0] * N for _ in range(N)]
    for dst, sgn in actions:
        out[dst[i]][dst[j]] += sgn[i] * sgn[j]
    return out

def char(i):
    """Parity vector of the diagonal-sign character."""
    a, b = WORDS[i]
    return (1 << a) ^ (1 << b)

def character_then_permutation(i, j):
    """Independent route: sum over diagonal signs first."""
    out = [[0] * N for _ in range(N)]
    if char(i) == char(j):
        a, b = WORDS[i]
        c, d = WORDS[j]
        for p in perms:
            out[D * p[a] + p[b]][D * p[c] + p[d]] += 8
    return out

for i, j in product(range(N), repeat=2):
    s = group_sum(i, j)
    assert s == character_then_permutation(i, j)
    assert mm(s, P2) == scaled(P2, 8 * P2[j][i])
print("PASS 81 elementary matrices, 48 exact conjugations each, two routes")
print("P2^2=2 P2; Tr(P2)=6; S(X)P2=8 Tr(P2 X)P2")
