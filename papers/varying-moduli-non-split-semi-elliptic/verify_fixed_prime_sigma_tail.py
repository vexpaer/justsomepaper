"""Finite replay of the congruence translations in Theorem 2.28.

The exact rank theorem uses an analytic nonvanishing proof and Baker,
not a finite computation. This script checks the arithmetic layer.
"""
from itertools import product


def det(v, w):
    return v[0] * w[1] - v[1] * w[0]


def mv(m, v):
    a, b, c, d = m
    return a * v[0] + b * v[1], c * v[0] + d * v[1]


characters = translates = leading_terms = 0
for p in (3, 5, 7, 11, 13, 17, 19, 23, 29, 31):
    # (w,w') is an oriented integral basis in each pair.
    bases = [((1, j), (0, 1)) for j in range(p)] + [((0, 1), (-1, 0))]
    matrix_units = list(zip(*[[int(i == j) for i in range(4)] for j in range(4)]))
    seen = set()
    for w, u in bases:
        assert det(w, u) == 1
        linear = [det(w, mv(m, w)) for m in matrix_units]
        for k in range(1, p):
            char = tuple(k*x % p for x in linear)
            assert any(char) and char not in seen
            seen.add(char)
            characters += 1
        for a in (2, 3, 4, 6):
            q = p**a
            d = q // p
            assert q*q - d*d == (p*p-1)*p**(2*a-2)
            assert p*q == p*(p+1)*d - p*p*(d//p)
            leading_terms += 1
            for s, m in product(range(p), matrix_units + [(2, 3, 5, 7)]):
                v = tuple(x + d*s*y for x, y in zip(w, u))
                image = tuple((x + d*y) % q for x, y in zip(v, mv(m, v)))
                x = det(image, u) % q
                y = det(w, image) % q
                assert x % p == 1
                normalized = y * pow(x, -1, q) % q
                assert normalized == d*((s+det(w, mv(m, w))) % p)
                translates += 1
    assert len(seen) == p*p-1
print(f"{characters} distinct Fourier characters, {translates} exact child "
      f"translations, {leading_terms} leading-term and trace checks.")
