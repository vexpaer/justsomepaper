"""Exact arithmetic audit of the determinant-profile exchange rate."""
from fractions import Fraction as Q

def f(r):
    return r*r+2*r+630

def g(r):
    return r*r+6*r+594

assert f(9) == g(9) == 729
assert Q(g(10), f(10)) == Q(377, 375)
assert Q(g(17), f(17)) == Q(985, 953)
assert 2*9**6 > 10**6
assert 377**130 <= 2*375**130
assert 377**131 > 2*375**131
assert 18*665 > 8*985
assert 8503 < 10161
points=0
for i in range(8193):
    x=Q(9)+Q(i,1024)
    assert 9 <= x <= 17
    assert g(x)-f(x) == 4*(x-9)
    assert (2*x+6)*f(x)-(2*x+2)*g(x) == 4*(36-x)*(x+18)
    assert (36-x)*(x+18) >= 665
    assert (x-9)*g(x) <= 8*985
    assert Q(1) <= g(x)/f(x) <= Q(985,953)
    points += 1
print(f"{points:,} exact rational derivative fixtures and finite threshold checked")
