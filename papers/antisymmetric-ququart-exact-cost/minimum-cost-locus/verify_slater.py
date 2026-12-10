"""Supporting exact finite checks. The general inequalities are analytic."""
from fractions import Fraction as Q
from itertools import combinations, product

# The compressed original-particle swap, in unit wedge coordinates,
# is (I + copy swap)/4 in d=3. Raw wedges have integer entries.
edges = list(combinations(range(3), 2))
raw = [{(i, j): 1, (j, i): -1} for i, j in edges]
for i, j, k, l in product(range(3), repeat=4):
    numerator = sum(
        u * v * raw[k].get((c, b), 0) * raw[l].get((a, d), 0)
        for (a, b), u in raw[i].items() for (c, d), v in raw[j].items()
    )
    assert numerator == int((i, j) == (k, l)) + int((i, j) == (l, k))
print("Dimension-three compressed swap: all 81 integer entries agree.")

# In dimension five eliminate the signed term from the two Haar inequalities.
a0, a1, a2 = Q(1, 5), Q(2, 5), Q(1, 3)
assert ((a1-a0)/2 + 2*(a1-a0))/a1 == Q(5, 4)
assert (a1-a2)/(2*a1) == Q(1, 12)
assert -1 + 2*(a1-a0)/(3*a0) == -Q(1, 3)
print("Dimension-five signed deficit coefficients: 5/4 and 1/12.")

for d in range(6, 257):
    r, s = Q(10*(d-2)*(d-3), d*(d+1)), Q(5*(d-3), d+1)
    x = 15/s
    def ratio(x):
        return ((r+5)/2+(r-s)*x/2-(r-Q(5, 2))*min(2, 2*s*x/15))/(1+x)
    c = min(ratio(Q(0)), ratio(x), (r-s)/2)
    assert ratio(x) == 3*r*(5-s)/(2*(s+15))
    assert c > 0 and 6*r/c <= 8*d
print("Higher-dimensional transport: exact breakpoint and constant checks for d=6..256.")

p = Q(2, 5)
u_weight, other_weight = p + (1-p)/6, (1-p)/6
assert (u_weight, other_weight) == (Q(1, 2), Q(1, 10))
assert 2*u_weight-1 == (5*p-2)/3 == 0
for p in (Q(41, 100), Q(2, 3), Q(1)):
    a, b = p + (1-p)/6, (1-p)/6
    assert a-Q(1, 2) + 5*(Q(1, 10)-b) == (5*p-2)/3
print("Ququart Hodge example: exact boundary decomposition weights and distance.")
