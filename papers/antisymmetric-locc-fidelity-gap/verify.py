"""Exact arithmetic sanity checks for the explicit instruments and constants."""
from fractions import Fraction as Q
from itertools import combinations, permutations

def sep(d, r):
    w = min(1/(r*r+1), 1/(2*(d-1)*r))
    diag = [[Q(0) for _ in range(d)] for __ in range(d)]
    amp = Q(0)
    for i,j in permutations(range(d), 2):
        for a, ma in ((i,r),(j,Q(1))):
            for b, nb in ((i,Q(1)),(j,r)):
                diag[a][b] += w*ma*nb
        amp += w*(r*r+1)/(d*(d-1))
    c = 2*r/(1+r*r)
    assert all(0 <= x <= 1 for row in diag for x in row)
    assert all(diag[i][j] == (2*w*(d-1)*r if i == j else w*(1+r*r))
               for i in range(d) for j in range(d))
    assert amp == min(1, 1/((d-1)*c))

def interactive(d,s,r):
    assert 1 < r < s*s and r >= s*s/(d-1)
    a, b = s*s/((d-1)*r), Q(1,d-1)
    good = Q(0)
    for i in range(d):
        first = [((r if m == i else 1)/(r+d-1)) for m in range(d)]
        others = [m for m in range(d) if m != i]
        counts = [Q(0)]*d
        for j in others:
            counts[i] += b
            counts[j] += a
            f, g = first[i]*a, first[j]*b
            assert f/g == s*s
            good += (f+g)/(d*(d-1))
        for j,k in combinations(others,2):
            residual = (1-a)/(d-2)
            counts[j] += residual
            counts[k] += residual
            good += (first[j]+first[k])*residual/(d*(d-1))
        assert all(x == 1 for x in counts)
    assert good == (1+(r-1)*a+b)/(r+d-1) > b
    return good

for d in range(3,15):
    for s in (Q(1),Q(11,10),Q(5,4),Q(2),Q(d-1),Q(9),Q(19,2)):
        sep(d,s)
        if s > 1:
            r = (max(Q(1),s*s/(d-1))+s*s)/2
            interactive(d,s,r)
    r = Q(d-1)
    assert interactive(d,r,r) == (1+r*r)/(2*r*r)
print("Checked diagonal separable instruments and the two-way advantage.")
# Exact d=3, target amplitudes 4:1; pure separable success is certain.
ell, mu = Q(1,17), Q(1,3)
eta = min(ell/2,Q(1,4))
c0sq = 4*eta*(1-eta)
L = 1+12/c0sq
assert L == Q(1167,11)
assert Q(8,17) < Q(1,2) and ell > eta and mu > 0
print("Checked rational parameters for a strict SEP versus closure(LOCC) example.")
