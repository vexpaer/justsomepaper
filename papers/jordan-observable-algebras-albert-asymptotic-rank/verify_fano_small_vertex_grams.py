"""Exact integer replay for small equal-weight Fano cone apex comparisons."""
import json
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, permutations
from math import comb
from pathlib import Path

V = tuple(range(14))
EDGES = tuple((p, l) for p in range(7) for l in range(7, 14)
              if ((p + 1) & (l - 6)).bit_count() % 2 == 0)
adj = {i: [] for i in V}
for i, j in EDGES:
    adj[i].append(j)
    adj[j].append(i)

def distances(v):
    d, q = {v: 0}, deque([v])
    while q:
        i = q.popleft()
        for j in adj[i]:
            if j not in d:
                d[j] = d[i] + 1
                q.append(j)
    return tuple(d[x] for x in V)

D = tuple(distances(v) for v in V)
COS2 = (2, 1, -1, -2)

def automorphisms():
    for a, b, c in permutations(range(1, 8), 3):
        if a ^ b == c:
            continue
        p = [0] + [(a if i & 1 else 0) ^ (b if i & 2 else 0) ^ (c if i & 4 else 0)
                   for i in range(1, 8)]
        def dual(x):
            return sum(((x & p[1 << j]).bit_count() % 2) << j for j in range(3))
        inv = {dual(x): x for x in range(1, 8)}
        g = tuple([p[i] - 1 for i in range(1, 8)] + [inv[i] + 6 for i in range(1, 8)])
        yield g
        yield tuple((x + 7) % 14 for x in g)

A = tuple(sorted(set(automorphisms())))
assert len(A) == 336
assert all(D[i][j] == D[p[i]][p[j]] for p in A for i, j in combinations(V, 2))

def compatible(a, n, check_edges=True):
    c = n - len(a)
    v = [sum(COS2[D[i][j]] for i in a) for j in V]
    if max(v) > 2 * c:
        return False
    if not check_edges:
        return True
    for i, j in EDGES:
        x, y = v[i], v[j]
        if 2 * y > x and y < 2 * x and x * x + y * y - x * y > 3 * c * c:
            return False
    return True

def det(a, rows, cols=None):
    if cols is None:
        cols = rows
    if not rows:
        return 1
    return sum((-1)**j * a[rows[0]][k] * det(a, rows[1:], cols[:j] + cols[j+1:])
               for j, k in enumerate(cols) if a[rows[0]][k])

def verify(n, table):
    cert = set()
    for a, q, m in table:
        a = tuple(a)
        assert a not in cert and a == tuple(sorted(a)) and 1 <= len(a) <= n
        assert all(i in V for i in a)
        assert isinstance(q, int) and q > 0 and len(m) == n and all(len(row) == n for row in m)
        assert all(isinstance(x, int) for row in m for x in row)
        assert all(m[i][i] == q and sum(m[i]) == 0 for i in range(n))
        assert all(m[i][j] == m[j][i] for i, j in combinations(range(n), 2))
        # The omitted full determinant is zero by the row-sum condition.
        assert all(det(m, ix) >= 0 for k in range(1, n) for ix in combinations(range(n), k))
        assert all(2 * m[i][j] >= q * COS2[D[a[i]][a[j]]]
                   for i, j in combinations(range(len(a)), 2))
        cert.add(a)

    seen = set()
    accepted = Counter()
    edge_rejected = 0
    covered = set()
    for k in range(1, n + 1):
        for a in combinations_with_replacement(V, k):
            if a in seen:
                continue
            orbit = {tuple(sorted(p[i] for i in a)) for p in A}
            assert a in orbit and a == min(orbit) and seen.isdisjoint(orbit)
            seen.update(orbit)
            if compatible(a, n):
                accepted[k] += len(orbit)
                assert a in cert, (n, a)
                covered.add(a)
            elif compatible(a, n, check_edges=False):
                edge_rejected += len(orbit)
    assert len(seen) == comb(14 + n, n) - 1
    assert cert == covered
    assert (len(seen), sum(accepted.values()), edge_rejected, len(cert)) == {
        6: (38759, 13706, 0, 109), 7: (116279, 43920, 21, 262)
    }[n]
    print(n, len(seen), sum(accepted.values()), sorted(accepted.items()),
          edge_rejected, len(cert))

if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("fano_small_vertex_grams.json").read_text())
    assert set(records) == {"6", "7"}
    for n, table in sorted(records.items()):
        verify(int(n), table)
