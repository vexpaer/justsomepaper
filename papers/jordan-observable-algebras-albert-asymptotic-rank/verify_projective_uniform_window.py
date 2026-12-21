"""Exact checks of the noncirculant matching construction; theorem is analytic."""
from fractions import Fraction as F
from math import isqrt
from random import Random

SETS = {
    4: (0, 1, 4, 14, 16),
    5: (0, 1, 3, 8, 12, 18),
    7: (0, 12, 14, 25, 30, 33, 34, 40),
    8: (0, 16, 17, 28, 36, 42, 46, 49, 51),
    9: (0, 8, 11, 24, 28, 33, 34, 70, 72, 84),
}


def plus_sign(a, b, q):
    """Sign of a+b sqrt(q), for rational a,b."""
    if a < 0:
        return -plus_sign(-a, -b, q)
    if b >= 0:
        return (a > 0 or b > 0)
    z = a*a - q*b*b
    return (z > 0)-(z < 0)


def matching(adjacency, rng):
    n = len(adjacency)
    orders = [sorted(row) for row in adjacency]
    for row in orders:
        rng.shuffle(row)
    left = [-1]*n

    def add(i, seen):
        for j in orders[i]:
            if j not in seen:
                seen.add(j)
                if left[j] < 0 or add(left[j], seen):
                    left[j] = i
                    return True
        return False

    order = list(range(n))
    rng.shuffle(order)
    for i in order:
        assert add(i, set())
    right = [-1]*n
    for j, i in enumerate(left):
        right[i] = j
    return right


def graph_formula_audit():
    rng = Random(21122026)
    entries = route = matchings = 0
    for q, d in SETS.items():
        n = q*q+q+1
        assert sorted((a-b)%n for a in d for b in d if a != b) == list(range(1, n))
        adj = [{(i+j)%n for j in d} for i in range(n)]
        sampled = {tuple((i+o)%n for i in range(n)) for o in d}
        for _ in range(12):
            sampled.add(tuple(matching(adj, rng)))
        assert any(len({(f[i]-i)%n for i in range(n)}) > 1 for f in sampled)
        # Audit at an exact rational z between the simplex and the cap.
        z = F(1)
        a, b = (z-1)/q, (1-2*z)/(q*(q-1))
        for f in sampled:
            nr = [{j for j in range(n) if f[j] in adj[i]} for i in range(n)]
            nc = [{i for i in range(n) if j in nr[i]} for j in range(n)]
            assert all(i in nr[i] and len(nr[i]&nc[i]) == 1 for i in range(n))
            B = [(nr[i]|nc[i])-{i} for i in range(n)]
            assert all(len(row) == 2*q for row in B)
            assert 1+2*q*a+q*(q-1)*b == 0
            for i in range(n):
                for j in range(n):
                    da, db = int(i in nc[j]), len(B[i]&nc[j])
                    val = da+db*a+(q+1-da-db)*b
                    if i == j:
                        assert db == q and val == z
                    elif j in nr[i]:
                        assert db == 1 and val == 1-z/q
                    else:
                        assert val >= (q+1)*b
                    entries += 1
            for i in range(0,n,max(1,n//5)):
                for j in range(n):
                    if i == j:
                        continue
                    for u in (0,1):
                        for v in (0,1):
                            def dist(aa,bb):
                                if aa == bb:
                                    return 2
                                return 1 if ((j in nr[i]) if aa == 0 else (i in nr[j])) else 3
                            for t in (F(0), F(1,5), F(1,2)):
                                total=min(dist(aa,bb) + (t if aa==u else 1-t)
                                          + (t if bb==v else 1-t)
                                          for aa in (0,1) for bb in (0,1))
                                incidence = ((j in nr[i]) if u == 0 else (i in nr[j]))
                                if u != v and incidence:
                                    assert total == 1+2*t
                                else:
                                    assert total >= 2
                                route += 1
            matchings += 1
    return matchings, entries, route


def scalar_audit():
    for q in range(4,10004):
        k=q+1
        # z0=(q²+q−1+2q*r)/(2q+2k*r).
        # Compare with r/2 and (r+1)/2 using exact signs.
        assert plus_sign(-1, q, q) > 0
        assert plus_sign(q+1, 1, q) > 0
        assert q*(q-1) >= 2*k
        assert q*q > q
        if q >= 5:
            assert (q-1)**2 >= 2*q
            assert 3*(4*q-1) <= 2*(q*q+q+1)
        # Midpoint interpolation slope (r+1)/q is below one.
        assert plus_sign(q-1,-1,q)>0
        # r/2 >= q/(q+1) iff (q+1)^2>=4q.
        assert k*k >= 4*q
        # z0>=1, so z=1 is a valid replay choice.
        assert plus_sign(q*q-q-1,-2,q)>0
    return 10000


if __name__ == "__main__":
    m,e,r=graph_formula_audit()
    print(f"{m} matchings; {e} incidence entries; {r} exact routes; {scalar_audit()} scalar orders.")
