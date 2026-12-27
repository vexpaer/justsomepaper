"""Exact Fano five-vertex cyclic-slack audit, in angular units of pi/3."""
from collections import Counter
from itertools import combinations, permutations

def inc(p, line):
    return (p & line).bit_count() % 2 == 0

def dist(x, y):
    if x == y:
        return 0
    if (x < 7) == (y < 7):
        return 2
    return 1 if inc(1 + x % 7, 1 + y % 7) else 3

def best_slack(vertices):
    first, *tail = vertices
    best = 3
    for rest in permutations(tail):
        if rest[0] > rest[-1]:
            continue
        cycle = (first,) + rest
        coords = [0]
        for a, b in zip(cycle, cycle[1:] + cycle[:1]):
            coords.append(coords[-1] + dist(a, b))
        total = coords[-1]
        if total < 6:
            continue
        worst = max(
            min(coords[j] - coords[i], total - coords[j] + coords[i], 3)
            - dist(cycle[i], cycle[j])
            for i, j in combinations(range(5), 2)
        )
        assert worst >= 0
        best = min(best, worst)
    return best

def apartment_pentads():
    out = set()
    for pts in combinations(range(1, 8), 3):
        if any(all(inc(p, line) for p in pts) for line in range(1, 8)):
            continue
        apartment = [p - 1 for p in pts]
        for p, q in combinations(pts, 2):
            (line,) = [line for line in range(1, 8) if inc(p, line) and inc(q, line)]
            apartment.append(6 + line)
        out.update(combinations(sorted(apartment), 5))
    return out

def main():
    hist, zero = Counter(), set()
    for p in combinations(range(14), 5):
        s = best_slack(p)
        hist[s] += 1
        if s == 0:
            zero.add(p)
    assert hist == {0: 168, 1: 1694, 2: 140}, hist
    assert zero == apartment_pentads()
    print('2002 five-vertex sets, 24024 cyclic orderings; slack histogram:', sorted(hist.items()))

if __name__ == '__main__':
    main()
