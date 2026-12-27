"""Exact fixture checks for Section 'Sharp cost with one subexponential auxiliary leg'."""
from fractions import Fraction as F
from itertools import product
from random import Random

# Endpoint and positive derivative; confirm denominator profile, tangent bound,
# and derivative across exact rational grid points independently.
def q(x):
    return x*x + 2*x + 630

def G(x):
    return (x*x + 6*x + 594)/q(x)

assert G(F(9)) == 1
assert G(F(10)) == F(377, 375)
assert G(F(17)) == F(985, 953)
assert F(2)*(17+9)/q(F(17)) == F(52, 953)
assert F(9,4)/3 == F(3,4) < 1 and F(377, 375)**130 < 2 < F(377, 375)**131
for i in range(8193):
    x = F(9) + F(i, 1024)
    assert G(x)-1 == 4*(x-9)/q(x)
    assert q(x) - (x+9)*(2*x+2) == 612 - 18*x - x*x > 0
    assert 2*(x+9)/q(x) <= F(52,953)

# For arbitrary a x b x c integer fixture slices, decompose each slice into
# d=min(b,c) outer products by columns or by rows and replay all entries.
rng = Random(1818)
entries = 0
for a,b,c in product(range(1,8),repeat=3):
    t = [[[rng.randrange(-9,10) for _ in range(c)]
           for _ in range(b)] for _ in range(a)]
    for i,j,k in product(range(a),range(b),range(c)):
        if b <= c:
            replay = sum((j==s)*t[i][s][k] for s in range(b))
        else:
            replay = sum(t[i][j][s]*(k==s) for s in range(c))
        assert t[i][j][k] == replay
        entries += 1
print(f"8193 exact rational samples and {entries} rectangular slice entries verified")
