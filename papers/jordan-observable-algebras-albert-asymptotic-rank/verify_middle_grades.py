"""Exact middle-grade support and rational-power certificates."""
from fractions import Fraction as F
from itertools import product
from math import lcm

support_checks = 0
for a in range(3, 17):
    output, left, right = {}, {}, {}
    diag_mass = F(2, a + 1)
    for i, j, k in product(range(a), repeat=3):
        if i == k:
            continue
        pair_ij = tuple(sorted((i, j)))
        pair_jk = tuple(sorted((j, k)))
        weights = tuple(
            int(k == x) - int(i == x) + pair_ij.count(x) - pair_jk.count(x)
            for x in range(a)
        )
        assert not any(weights)
        # The corresponding actual matrix-unit monomial in tr(A S T).
        coefficient = sum(
            tuple(sorted((i, x))) == pair_ij and
            tuple(sorted((x, k))) == pair_jk for x in range(a)
        )
        assert coefficient == 1
        p = (diag_mass / (a * (a - 1)) if j in (i, k) else
             (1 - 2 * diag_mass) / (a * (a - 1) * (a - 2)))
        for table, key in ((output, (k, i)), (left, pair_ij), (right, pair_jk)):
            table[key] = table.get(key, 0) + p
        support_checks += 1
    assert len(output) == a * (a - 1)
    assert set(output.values()) == {F(1, len(output))}
    for table in (left, right):
        assert len(table) == a * (a + 1) // 2
        assert set(table.values()) == {F(1, len(table))}

endpoint_checks = 0
for b, alpha, w1, w2, target in (
    (3, 22, F(1, 4), F(1, 12), F(67)),
    (4, 27, F(41, 150), F(2, 25), F(8089, 100)),
):
    w0 = 1 - 2 * w1 - 2 * w2
    lo = max(F(0), 6 * (w1 + w2) - 2)
    hi = min(3 * w1, 6 * w2)
    assert (lo, hi) == ((0, F(1, 2)) if b == 3 else (F(3, 25), F(12, 25)))
    for d in (lo, hi):
        p0, p1, p2, p3 = 1 - 3*w1 - 3*w2 + d/2, 3*w1 - d, 3*w2 - d/2, d
        assert min(p0, p1, p2, p3) >= 0 and p0+p1+p2+p3 == 1
        # The entropy factor is prod(w^(-w)).  Compare powers exactly.
        factors = [
            (w2, -2*w2), (w1, -2*w1), (w0, -w0),
            (F(alpha), p0), (F(16*b), F(3, 4)*p1), (F(10), p2),
            (F(2), F(19, 8)*p3), (F(b), F(3, 4)*p3), (target, F(-1)),
        ]
        denominator = lcm(*(q.denominator for _, q in factors))
        value = F(1)
        for base, q in factors:
            value *= base ** int(q * denominator)
        assert value > 1
        endpoint_checks += 1

print(f"Middle-grade certificates passed: {support_checks} support/weight checks, "
      f"{endpoint_checks} strict entropy endpoints.")
