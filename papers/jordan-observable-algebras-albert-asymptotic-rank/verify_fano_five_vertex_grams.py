"""Exhaustive integer replay for five equal-weight rays at the Fano cone apex."""
import json
from collections import Counter, deque
from itertools import combinations, combinations_with_replacement, permutations
from pathlib import Path

V = tuple(range(14))

def incident(p, line):
    return ((p+1) & (line-6)).bit_count() % 2 == 0

EDGES = tuple((p, l) for p in range(7) for l in range(7,14) if incident(p,l))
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
                d[j] = d[i]+1
                q.append(j)
    return tuple(d[x] for x in V)

D = tuple(distances(v) for v in V)
assert max(map(max, D)) == 3
COS2 = (2,1,-1,-2)

PERMS = {k: tuple(permutations(range(k))) for k in range(1,6)}
UPPER = {k: tuple(combinations(range(k),2)) for k in range(1,6)}

def key(a):
    k = len(a)
    return k, min(tuple(D[a[p[i]]][a[p[j]]] for i,j in UPPER[k]) for p in PERMS[k])

def vertex_test(a):
    c = 5-len(a)
    v = [sum(COS2[D[i][j]] for i in a) for j in V]
    return c,v

def edge_test(c,v):
    for i,j in EDGES:
        x,y = v[i],v[j]
        # Interior maximum iff endpoint derivatives have opposite signs.
        if 2*y>x and y<2*x and x*x+y*y-x*y>3*c*c:
            return False
    return True

def det(a, rows, cols=None):
    if cols is None:
        cols = rows
    if not rows:
        return 1
    return sum((-1)**j*a[rows[0]][k]*det(a,rows[1:],cols[:j]+cols[j+1:])
               for j,k in enumerate(cols))

def main():
    table = json.loads(Path(__file__).with_name("fano_five_vertex_grams.json").read_text())
    cert = {}
    for a, q, m in table:
        assert q > 0 and len(m) == 5 and all(len(row)==5 for row in m)
        assert all(m[i][i]==q and sum(m[i])==0 for i in range(5))
        assert all(m[i][j]==m[j][i] for i,j in UPPER[5])
        assert all(det(m,ix)>=0 for n in range(1,6) for ix in combinations(range(5),n))
        assert all(2*m[i][j]>=q*COS2[D[a[i]][a[j]]] for i,j in UPPER[len(a)])
        k = key(a)
        assert k not in cert
        cert[k] = True

    tested, passed, coverage, distinct = 0, Counter(), set(), 0
    for n in range(1,6):
        for a in combinations_with_replacement(V,n):
            tested += 1
            c,v = vertex_test(a)
            if max(v)>2*c:
                continue
            assert edge_test(c,v), (a,c,v)
            k = key(a)
            assert k in cert, a
            coverage.add(k)
            passed[n] += 1
            distinct += n==5 and len(set(a))==5
    assert tested==11627 and len(coverage)==len(cert)==33
    assert list(passed.values())==[14,105,504,1435,1540] and distinct==812
    print(f"{tested} nonempty radial profiles; {sum(passed.values())} compatible; "
          f"{len(coverage)} exact Gram classes; {distinct} distinct five-site profiles")

if __name__=="__main__":
    main()
