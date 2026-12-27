#!/usr/bin/env python3
from collections import deque

N = 200_000
checks = runs = 0
for m in range(3, 17):
    a, b, w = [], set(), deque()
    total = x = 0
    while len(a) < N:
        x += 1
        if x in b:
            continue
        a.append(x)
        w.append(x)
        total += x
        if len(w) > m:
            total -= w.popleft()
        if len(w) == m:
            b.add(total)

    M = (m + 1) * (m - 2) // 2
    u, d, t = 1, 1, 0
    phases = []
    while u <= N:
        v = u + (M - 1) * d
        un = m * u + (M if t % 2 == 0 else 1)
        if t % 2 == 0:
            phases.append((v + 1, un))
        u = un
        d = m * d + (-1 if t % 2 == 0 else 1)
        t += 1

    eq = [v == ((m + 1) * (i + 1) - 1) // m for i, v in enumerate(a)]
    observed = []
    i = 0
    while i < N:
        if not eq[i]:
            i += 1
            continue
        j = i
        while j + 1 < N and eq[j + 1]:
            j += 1
        if j - i + 1 >= m and j < N - 1:
            observed.append((i + 1, j + 1))
        i = j + 1
    expected = [(1, m)] + [(m * (s - 1) + 2, m * (e + 1))
                          for s, e in phases if m * (e + 1) < N]
    assert observed == expected, (m, observed, expected)
    for n in range(1, N + 1):
        q, r = divmod(n - 1, m)
        r += 1
        pred = q == 0 or sum(a[q - 1:q - 1 + m]) - (m + 1) * q < r
        assert eq[n - 1] == pred, (m, n)
        checks += 1
    runs += len(observed)
print(f"PASS: {checks} exact greedy suffix checks, {runs} complete long runs")
