"""Exact projective-tree orbit, size, trace, and exponent identities."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import product
from math import gcd

orbits = fibers = coefficients = 0
for p, a in product((2, 3, 5, 7, 11), range(1, 4)):
    q = p**a
    def norm(x, y, m):
        x, y = x % m, y % m
        if gcd(y, m) == 1:
            return (x * pow(y, -1, m) % m, 1)
        assert gcd(x, m) == 1
        return (1, y * pow(x, -1, m) % m)

    pts = set([(x, 1) for x in range(q)] +
              [(1, y) for y in range(0, q, p)])
    assert len(pts) == p**(a-1) * (p+1)
    normal = Counter(norm(x, y, q//p) for x,y in pts) if a > 1 else None
    if normal is not None:
        assert len(normal) == p**(a-2) * (p+1)
        assert set(normal.values()) == {p}
        fibers += len(normal)
    units = [u for u in range(1,q) if gcd(u,p) == 1]
    while pts:
        start = next(iter(pts))
        todo = deque([start])
        found = {start}
        while todo:
            x,y = todo.popleft()
            for point in [norm(x+y,y,q)] + [norm(x,u*y,q) for u in units]:
                if point not in found:
                    found.add(point)
                    todo.append(point)
        def val(y):
            return next((v for v in range(a) if y % p**(v+1)), a)
        assert {val(y) for x,y in found} == {val(start[1])}
        v = val(start[1])
        assert len(found) == (q if v == 0 else
                              1 if v == a else p**(a-v-1)*(p-1))
        pts -= found
        orbits += 1

for p in range(2,52):
    t = [1,p*(p+1)]
    for d in range(2,26):
        t.append(p*(p+1)*t[-1] - p**3*t[-2])
    for d,z in enumerate(t):
        assert z*(p**2-p) == p**(2*(d+1))-p**(d+1)
        assert z > 0
        assert p+sum((p-1)*p**(i-1) for i in range(2,d+2)) == p**(d+1)
        coefficients += 1

for q,j in ((3,0),(3,2),(11,7),(81,80)):
    for tau,A0,S,K,Omega2 in product(map(F, (-3,2)), repeat=5):
        t = (tau+j)/q
        A = q*A0+Omega2*K
        assert A == q*A0+K*Omega2
        assert 2*t*A-S == (2*tau*A0-S)+2*j*A0+2*K*(tau+j)*Omega2/q
        assert t*t*A-S*t == ((tau*tau*A0-S*tau)+j*(2*tau*A0-S)+
                             j*j*A0)/q+K*(tau+j)**2*Omega2/q**2
        coefficients += 1

print(f"Branching sigma checks passed: {orbits} stabilizer orbits, "
      f"{fibers} parent fibers, {coefficients} exact count/trace/exponent checks.")
