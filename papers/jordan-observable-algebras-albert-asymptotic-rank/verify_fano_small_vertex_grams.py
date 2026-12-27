"""Exact integer replay for small equal-weight Fano cone apex comparisons."""
import gzip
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
    if c < 0:
        return False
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

def psd(matrix):
    # Fraction-free Schur complements. The pending block is a
    # positive multiple of the true Schur complement; division
    # by the preceding positive pivot is exact.
    a = [row.copy() for row in matrix]
    divisor = 1
    for k, row in enumerate(a):
        p = row[k]
        if p < 0 or (p == 0 and any(row[k + 1:])):
            return False
        if p == 0:
            continue
        for i in range(k + 1, len(a)):
            for j in range(i, len(a)):
                u, r = divmod(p * a[i][j] - a[i][k] * a[k][j], divisor)
                assert r == 0
                a[i][j] = a[j][i] = u
        divisor = p
    return True

def verify_eleven_quadratic():
    """Exact Q(sqrt(193)) certificate for the one nonrational fixture supplied."""
    a = (0, 0, 1, 3, 6, 7, 8, 9, 10, 11, 12)
    vertices = tuple(sorted(set(a)))
    q = 48
    m = [
        [(48, 0), (-76, 4), (-76, 4), (-76, 4), (20, -4), (24, 0), (20, -4), (24, 0), (20, -4), (24, 0)],
        [(-76, 4), (48, 0), (253, -19), (253, -19), (24, 0), (-69, 3), (-336, 24), (24, 0), (24, 0), (-69, 3)],
        [(-76, 4), (253, -19), (48, 0), (253, -19), (24, 0), (24, 0), (24, 0), (-69, 3), (-336, 24), (-69, 3)],
        [(-76, 4), (253, -19), (253, -19), (48, 0), (-336, 24), (-69, 3), (24, 0), (-69, 3), (24, 0), (24, 0)],
        [(20, -4), (24, 0), (24, 0), (-336, 24), (48, 0), (27, -3), (85, -5), (27, -3), (85, -5), (-24, 0)],
        [(24, 0), (-69, 3), (24, 0), (-69, 3), (27, -3), (48, 0), (27, -3), (-6, 0), (-24, 0), (-6, 0)],
        [(20, -4), (-336, 24), (24, 0), (24, 0), (85, -5), (27, -3), (48, 0), (-24, 0), (85, -5), (27, -3)],
        [(24, 0), (24, 0), (-69, 3), (-69, 3), (27, -3), (-6, 0), (-24, 0), (48, 0), (27, -3), (-6, 0)],
        [(20, -4), (24, 0), (-336, 24), (24, 0), (85, -5), (-24, 0), (85, -5), (27, -3), (48, 0), (27, -3)],
        [(24, 0), (-69, 3), (-69, 3), (24, 0), (-24, 0), (-6, 0), (27, -3), (-6, 0), (27, -3), (48, 0)],
    ]
    return verify_quadratic(a, q, 193, m, 11, 5)

def verify_quadratic(a, q, rad, m, total, rank=None):
    m = [[tuple(val) for val in row] for row in m]
    a = tuple(a)
    vertices = tuple(sorted(set(a)))
    def add(x, y):
        return (x[0] + y[0], x[1] + y[1])
    def scale(x, k):
        return (x[0] * k, x[1] * k)
    def mul(x, y):
        return (x[0] * y[0] + rad * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def pos(x):
        r, s = x
        if r >= 0 and s >= 0:
            return True
        if r < 0 and s < 0:
            return False
        return r*r >= rad*s*s if r >= 0 else rad*s*s >= r*r
    def tally(xs):
        w = (0, 0)
        for x in xs:
            w = add(w, x)
        return w
    n = len(m)
    assert compatible(a, total) and n == len(vertices)
    for i in range(n):
        assert m[i][i] == (q, 0)
        assert tally(scale(m[i][j], a.count(vertices[j])) for j in range(n)) == (0, 0)
        for j in range(i + 1, n):
            assert m[i][j] == m[j][i]
            assert pos(add(scale(m[i][j], 2), (-q * COS2[D[vertices[i]][vertices[j]]], 0)))
    # The coefficients of det(t I + m) are nonnegative. Since m is
    # symmetric over the reals, this excludes every negative eigenvalue.
    power = [[(int(i == j), 0) for j in range(n)] for i in range(n)]
    traces = [(0, 0)]
    for k in range(1, n + 1):
        power = [[tally(mul(power[i][l], m[l][j]) for l in range(n))
                  for j in range(n)] for i in range(n)]
        traces.append(tally(power[i][i] for i in range(n)))
    elementary = [(1, 0)]
    for k in range(1, n + 1):
        v = tally(scale(mul(elementary[k-j], traces[j]), (-1)**(j-1))
                  for j in range(1, k+1))
        assert all(x % k == 0 for x in v)
        elementary.append(tuple(x // k for x in v))
        assert pos(elementary[-1])
    if rank is not None:
        assert max(i for i, x in enumerate(elementary) if x != (0, 0)) == rank
    return a


def char_nonnegative(m):
    # Independent of the fraction-free Schur test: use Newton identities
    # on det(t I + m), plus symmetry, to exclude negative eigenvalues.
    n = len(m)
    power = [[int(i == j) for j in range(n)] for i in range(n)]
    traces = [0]
    for k in range(1, n + 1):
        power = [[sum(x * y for x, y in zip(row, col)) for col in zip(*m)]
                 for row in power]
        traces.append(sum(power[i][i] for i in range(n)))
    e = [1]
    for k in range(1, n + 1):
        a = sum((-1)**(j-1) * e[k-j] * traces[j] for j in range(1, k+1))
        q, r = divmod(a, k)
        assert not r
        e.append(q)
    return min(e) >= 0


def verify(n, table, inherited=()):
    cert = set()
    largest = max(table, key=lambda r: (r[1], r[0]))
    cross_check = (tuple(largest[0]), largest[1])
    for a, q, m in table:
        a = tuple(a)
        assert a not in cert and a == tuple(sorted(a)) and 1 <= len(a) <= n
        assert all(i in V for i in a)
        assert isinstance(q, int) and q > 0 and len(m) == n and all(len(row) == n for row in m)
        assert all(isinstance(x, int) for row in m for x in row)
        assert all(m[i][i] == q and sum(m[i]) == 0 for i in range(n))
        assert all(m[i][j] == m[j][i] for i, j in combinations(range(n), 2))
        assert psd(m)
        if (a, q) == cross_check:
            assert char_nonnegative(m)
        assert all(2 * m[i][j] >= q * COS2[D[a[i]][a[j]]]
                   for i, j in combinations(range(len(a)), 2))
        cert.add(a)

    if n == 11:
        extra = verify_eleven_quadratic()
        assert extra not in cert
        cert.add(extra)

    if n == 12:
        from verify_fano_distinct_vertex_grams import verify_quadratic_certificate
        extra = (0, 1, 2, 3, 4, 5, 7, 8, 9, 10, 11, 13)
        assert compatible(extra, 12) and extra not in cert
        verify_quadratic_certificate(extra)
        cert.add(extra)

    if n == 13:
        fixtures = [[[0, 0, 1, 1, 2, 2, 3, 4, 5, 7, 8, 10, 13], 24, 13, [[[24, 0], [-3, 0], [-3, 0], [12, -6], [12, -6], [-12, 0], [-36, 6], [12, 0], [12, 0], [-36, 6]], [[-3, 0], [24, 0], [-3, 0], [12, -6], [-12, 0], [12, -6], [12, 0], [-36, 6], [12, 0], [-36, 6]], [[-3, 0], [-3, 0], [24, 0], [-12, 0], [12, -6], [12, -6], [-36, 6], [-36, 6], [12, 0], [12, 0]], [[12, -6], [12, -6], [-12, 0], [24, 0], [44, -8], [44, -8], [12, 0], [12, 0], [8, -8], [-168, 48]], [[12, -6], [-12, 0], [12, -6], [44, -8], [24, 0], [44, -8], [-168, 48], [12, 0], [8, -8], [12, 0]], [[-12, 0], [12, -6], [12, -6], [44, -8], [44, -8], [24, 0], [12, 0], [-168, 48], [8, -8], [12, 0]], [[-36, 6], [12, 0], [-36, 6], [12, 0], [-168, 48], [12, 0], [24, 0], [140, -40], [-40, 8], [140, -40]], [[12, 0], [-36, 6], [-36, 6], [12, 0], [12, 0], [-168, 48], [140, -40], [24, 0], [-40, 8], [140, -40]], [[12, 0], [12, 0], [12, 0], [8, -8], [8, -8], [8, -8], [-40, 8], [-40, 8], [24, 0], [-40, 8]], [[-36, 6], [-36, 6], [12, 0], [-168, 48], [12, 0], [12, 0], [140, -40], [140, -40], [-40, 8], [24, 0]]]],
                    [[0, 0, 1, 1, 2, 3, 3, 4, 5, 7, 8, 10, 13], 192, 409, [[[192, 0], [193, -13], [126, -6], [193, -13], [126, -6], [-96, 0], [-1608, 72], [96, 0], [96, 0], [104, -8]], [[193, -13], [192, 0], [126, -6], [193, -13], [-96, 0], [126, -6], [96, 0], [-1608, 72], [96, 0], [104, -8]], [[126, -6], [126, -6], [192, 0], [-96, 0], [-24, 0], [-24, 0], [-324, 12], [-324, 12], [96, 0], [96, 0]], [[193, -13], [193, -13], [-96, 0], [192, 0], [126, -6], [126, -6], [96, 0], [96, 0], [-1608, 72], [104, -8]], [[126, -6], [-96, 0], [-24, 0], [126, -6], [192, 0], [-24, 0], [-324, 12], [96, 0], [-324, 12], [96, 0]], [[-96, 0], [126, -6], [-24, 0], [126, -6], [-24, 0], [192, 0], [96, 0], [-324, 12], [-324, 12], [96, 0]], [[-1608, 72], [96, 0], [-324, 12], [96, 0], [-324, 12], [96, 0], [192, 0], [1780, -92], [1780, -92], [-368, 16]], [[96, 0], [-1608, 72], [-324, 12], [96, 0], [96, 0], [-324, 12], [1780, -92], [192, 0], [1780, -92], [-368, 16]], [[96, 0], [96, 0], [96, 0], [-1608, 72], [-324, 12], [-324, 12], [1780, -92], [1780, -92], [192, 0], [-368, 16]], [[104, -8], [104, -8], [96, 0], [104, -8], [96, 0], [96, 0], [-368, 16], [-368, 16], [-368, 16], [192, 0]]]]]
        for a, q, rad, matrix in fixtures:
            extra = verify_quadratic(a, q, rad, matrix, 13, 5)
            assert extra not in cert
            cert.add(extra)
    new = len(cert)
    for a in inherited:
        assert a not in cert and n == 13 and compatible(a, 12) and compatible(a, 13)
        cert.add(a)
    if n == 13:
        assert len(inherited) == 17522 and new == 18505

    # Four bits per multiplicity suffice here. Among tuples of the
    # same length, lexicographic minimum has maximal packed counts.
    radix = tuple(1 << (4*(13-i)) for i in V)
    group = tuple(tuple(radix[p[i]] for i in V) for p in A)
    total_seen = 0
    accepted = Counter()
    edge_rejected = 0
    covered = set()
    for k in range(1, n + 1):
        seen = set()
        for a in combinations_with_replacement(V, k):
            packed = sum(radix[i] for i in a)
            if packed in seen:
                continue
            orbit = {sum(p[i] for i in a) for p in group}
            assert packed == max(orbit) and seen.isdisjoint(orbit)
            seen.update(orbit)
            if compatible(a, n):
                accepted[k] += len(orbit)
                assert a in cert, (n, a)
                covered.add(a)
            elif compatible(a, n, check_edges=False):
                edge_rejected += len(orbit)
        total_seen += len(seen)
    assert total_seen == comb(14 + n, n) - 1
    assert cert == covered
    assert (total_seen, sum(accepted.values()), edge_rejected, len(cert)) == {
        6: (38759, 13706, 0, 109), 7: (116279, 43920, 21, 262), 8: (319769, 130748, 84, 678),
        9: (817189, 352494, 420, 1585),
        10: (1961255, 893671, 1092, 3706),
        11: (4457399, 2117411, 3780, 8144),
        12: (9657699, 4772679, 8484, 17522),
        13: (20058299, 10240323, 22386, 36027)
    }[n]
    print(n, total_seen, sum(accepted.values()), sorted(accepted.items()),
          edge_rejected, len(cert))
    return cert

if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("fano_small_vertex_grams.json").read_text())
    assert set(records) == {"6", "7"}
    with gzip.open(Path(__file__).with_name("fano_eight_nine_vertex_grams.json.gz"), "rt") as stream:
        additional = json.load(stream)
    assert set(additional) == {"8", "9"}
    records.update(additional)
    with gzip.open(Path(__file__).with_name("fano_ten_vertex_grams.json.gz"), "rt") as stream:
        records["10"] = json.load(stream)
    with gzip.open(Path(__file__).with_name("fano_eleven_vertex_grams.json.gz"), "rt") as stream:
        records["11"] = json.load(stream)
    with gzip.open(Path(__file__).with_name("fano_twelve_vertex_grams.json.gz"), "rt") as stream:
        records["12"] = json.load(stream)
    with gzip.open(Path(__file__).with_name("fano_thirteen_vertex_grams.json.gz"), "rt") as stream:
        records["13"] = json.load(stream)
    previous = ()
    for n, table in sorted(records.items(), key=lambda item: int(item[0])):
        previous = verify(int(n), table, previous if n == "13" else ())
