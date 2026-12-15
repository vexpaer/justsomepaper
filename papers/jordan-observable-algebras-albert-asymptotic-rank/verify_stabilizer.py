#!/usr/bin/env python3
"""Exact mod-p rank checks for the trace-free Albert cubic stabilizers.

The entries are integers. A rank over a prime field is a lower bound on
the rank over characteristic zero; the analytic stabilizers in paper.tex
supply the opposite bounds. Tested with the Python standard library only.
"""
from collections import Counter
from itertools import permutations, product
from math import factorial

D = 26
# Octonion real-unit convention. Ordered cyclic triples are positive.
FANO = ((1, 2, 3), (1, 4, 5), (1, 7, 6), (2, 4, 6),
        (2, 5, 7), (3, 4, 7), (3, 6, 5))
ORIENT = {}
for cycle in FANO:
    for i in range(3):
        a, b, c = (cycle[(i + j) % 3] for j in range(3))
        ORIENT[a, b] = (1, c)
        ORIENT[b, a] = (-1, c)


def mul(a, b):
    if a == 0 or b == 0:
        return 1, a + b
    if a == b:
        return -1, 0
    return ORIENT[a, b]


def coefficients():
    coeff = Counter({(0, 0, 1): -1, (0, 1, 1): -1})
    for i in range(8):
        coeff[0, 2 + i, 2 + i] -= 1
        coeff[1, 10 + i, 10 + i] -= 1
        coeff[0, 18 + i, 18 + i] += 1
        coeff[1, 18 + i, 18 + i] += 1
    for i, j in product(range(8), repeat=2):
        sign, k = mul(i, j)
        coeff[2 + i, 10 + j, 18 + k] += 2 * sign * (-1 if k else 1)
    for word, c in coeff.items():
        mult = 1
        for repetitions in Counter(word).values():
            mult *= factorial(repetitions)
        for perm in set(permutations(word)):
            yield perm, mult * c


def equations(kind):
    rows = {}
    for word, c in coefficients():
        for leg in range(3):
            if kind == "centroid" and leg == 2:
                continue
            for j in range(D):
                w = list(word)
                w[leg] = j
                # For the common or centroid action only one matrix is used.
                col = word[leg] * D + j
                if kind == "triple":
                    col += leg * D * D
                row = rows.setdefault(tuple(w), Counter())
                row[col] += -c if kind == "centroid" and leg == 1 else c
    # Process sparse equations first to avoid unnecessary fill-in.
    return sorted(rows.values(), key=lambda r: sum(v != 0 for v in r.values()))


def rank(rows, p):
    pivots = {}
    inv = [0] + [pow(a, -1, p) for a in range(1, p)]
    for ri in rows:
        r = {j: v % p for j, v in ri.items() if v % p}
        while r:
            i = min(r)
            q = pivots.get(i)
            c = r[i]
            if q is None:
                pivots[i] = {j: v * inv[c] % p for j, v in r.items()}
                break
            for j, v in q.items():
                a = (r.get(j, 0) - c * v) % p
                if a:
                    r[j] = a
                else:
                    r.pop(j, None)
    return len(pivots)


def det(a, p):
    i, j, k = a
    return (i[0] * (j[1] * k[2] - j[2] * k[1])
            - i[1] * (j[0] * k[2] - j[2] * k[0])
            + i[2] * (j[0] * k[1] - j[1] * k[0])) % p


def multiply(a, b, p):
    return [[sum(a[i][k] * b[k][j] for k in range(3)) % p
             for j in range(3)] for i in range(3)]


def check_pauli_support(p, z):
    # Q e_i=z^i e_i; P e_i=e_{i+1}.
    words = list(product(range(3), repeat=3))[1:]
    def pauli(a):
        i, j, _ = a
        return [[pow(z, j * s, p) if r == (s + i) % 3 else 0
                 for s in range(3)] for r in range(3)]
    mats = {a: pauli(a) for a in words}
    supported = 0
    for abc in product(words, repeat=3):
        grades = [a[2] for a in abc]
        if grades[0] == grades[1] == grades[2]:
            c = 0
            for mask in range(1, 8):
                selected = [mats[a] for i, a in enumerate(abc) if mask >> i & 1]
                matrix = [[sum(d[r][s] for d in selected) for s in range(3)]
                          for r in range(3)]
                c += (-1)**(3 - len(selected)) * det(matrix, p)
        elif len(set(grades)) == 3:
            a, b, d = [mats[abc[grades.index(k)]] for k in range(3)]
            e = multiply(multiply(a, b, p), d, p)
            c = -sum(e[i][i] for i in range(3))
        else:
            c = 0
        want = all(sum(a[j] for a in abc) % 3 == 0 for j in range(3))
        assert bool(c % p) == want, (p, abc, c)
        supported += want
    assert supported == 650
    print(f"Pauli support over F_{p}: {supported}/{len(words)**3} ordered triples")


def main():
    assert len(list(coefficients())) == 486
    for p, z in ((7, 2), (13, 3)):
        check_pauli_support(p, z)
    assert 343 < 16 * 25
    for kind, dim, expected in (
        ("centroid", D * D, 1),
        ("common", D * D, 52),
        ("triple", 3 * D * D, 54),
    ):
        rows = equations(kind)
        for p in (101, 1009):
            nullity = dim - rank(rows, p)
            print(f"{kind}: dim kernel over F_{p} = {nullity}", flush=True)
            assert nullity == expected


if __name__ == "__main__":
    main()

