#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the complete constructive resolution
of the White-Guy-Scheidler conjecture (Journal of Integer Sequences, Vol. 25, 2022,
Art. 22.5.3, Section 1.1, p. 4; arXiv:2006.15250):

For every coprime pair 0 < a < b < 2a, with d = b - a,
q = 2 * ceil(a / (2*d)), and L = q * (a + b) + d:
  - If a*b is even, G_{a,b}(n) is Hamiltonian for all n >= (a + b - 1) * (L - 1).
  - If a*b is odd, G_{a,b}(n) is Hamiltonian for all even n >= 2 * ((a+b)//2 - 1) * (L//2 - 1),
    and non-Hamiltonian for all odd n.
"""

import math


def verify_ham_cycle(a: int, b: int, n: int, verts: list[int]) -> None:
    """Assert that `verts` is a valid Hamiltonian cycle of G_{a,b}(n)."""
    assert n >= 3, f"n={n} < 3"
    assert len(verts) == n, f"length {len(verts)} != {n}"
    assert set(verts) == set(range(n)), f"vertex set mismatch for (a={a}, b={b}, n={n})"
    for i in range(n):
        u = verts[i]
        v = verts[(i + 1) % n]
        diff = abs(u - v)
        assert diff in (a, b), f"invalid edge ({u}, {v}) with |u-v|={diff} not in {{{a},{b}}}"


def euclid_cycle(a: int, b: int) -> list[int]:
    """Explicit Euclid Hamiltonian cycle of G_{a,b}(a + b)."""
    m = a + b
    return [(i * a) % m for i in range(m)]


def align_forced_edge(a: int, b: int, cyc: list[int], x: int, y1: int) -> list[int]:
    """Rotate and orient `cyc` so head is `y1` and last is `x`."""
    n = len(cyc)
    idx = cyc.index(x)
    rot = cyc[(idx + 1) % n :] + cyc[: (idx + 1) % n]
    assert rot[-1] == x
    if rot[0] == y1:
        return rot
    rev = list(reversed(rot))
    assert rev[0] == x
    rot2 = rev[1:] + rev[:1]
    assert rot2[-1] == x and rot2[0] == y1, f"forced edge ({x},{y1}) not found"
    return rot2


def splice_cycles(a: int, b: int, cyc1: list[int], cyc2: list[int]) -> list[int]:
    """Splice Hamiltonian cycles of lengths m > b and k > b into length m + k (for 2a > b)."""
    m, k = len(cyc1), len(cyc2)
    assert m > b and k > b and 2 * a > b
    c1 = align_forced_edge(a, b, cyc1, m - 1, m - a - 1)
    c2 = align_forced_edge(a, b, cyc2, b - a - 1, b - 1)
    return c1 + [m + v for v in c2]


def bounce_down(a: int, b: int, x: int, k: int) -> list[int]:
    d = b - a
    res = []
    cur = x
    for _ in range(k):
        res.append(cur)
        res.append(cur + a)
        cur -= d
    res.append(cur)
    return res


def top_row_path(a: int, b: int, i: int) -> list[int]:
    d = b - a
    k = (i + a - d) // d
    return [i, i + b, i + a + b] + bounce_down(a, b, i + a, k)


def bounce_up_pairs(a: int, b: int, x: int, k: int) -> list[int]:
    d = b - a
    res = []
    cur = x
    for _ in range(k):
        res.append(cur)
        res.append(cur + b)
        cur += d
    return res


def bounce_b_out(a: int, b: int, p: int, i: int) -> list[int]:
    d = b - a
    k = (p - 1 - i) // d + 1
    return bounce_up_pairs(a, b, i, k)


def bounce_a_out(a: int, b: int, p: int, j: int) -> list[int]:
    d = b - a
    x0 = p + j
    k = (a - 1 - x0) // d + 1 if x0 < a else 0
    return bounce_up_pairs(a, b, x0, k) + [x0 + k * d]


def build_ham_at_L(a: int, b: int) -> list[int]:
    """Explicitly construct the Hamiltonian cycle of G_{a,b}(L) via top-down bounce blocks."""
    d = b - a
    s = (a + 2 * d - 1) // (2 * d)
    q = 2 * s
    # Base block: top row on [0, 2b) with p_{q-1} = d, c_{q-1} = a % d
    p_cur = d
    c_cur = a % d
    block = [top_row_path(a, b, i) for i in range(d)]

    # Prepend middle rows t = q - 2 down to 1
    for t in range(q - 2, 0, -1):
        p_new = max(d, a - t * d)
        new_block = []
        for i in range(d):
            r = (i - p_new) % d
            k = (r + (p_new - p_cur)) % d
            u = (k - c_cur) % d
            j = (a + u - p_new) % d
            path = (
                bounce_b_out(a, b, p_new, i)
                + [a + b + v for v in reversed(block[u])]
                + list(reversed(bounce_a_out(a, b, p_new, j)))
            )
            new_block.append(path)
        c_cur = (a - p_new - p_cur - c_cur) % d
        p_cur = p_new
        block = new_block

    assert (p_cur + c_cur) % d == a % d, "Even-parity invariant failed!"

    # Row-0 Euclid-cycle stitching
    ec = euclid_cycle(a, b)
    full = []
    for v in ec:
        if a <= v < b:
            full.append(v)
            full.extend(a + b + w for w in block[v - a])
        else:
            full.append(v)
    return full


def main() -> None:
    # Suite 1: Euclid cycles for all coprime 2 <= a < b < 2a, a <= 50
    euclid_count = 0
    for a in range(2, 51):
        for b in range(a + 1, 2 * a):
            if math.gcd(a, b) == 1:
                cyc = euclid_cycle(a, b)
                verify_ham_cycle(a, b, a + b, cyc)
                euclid_count += 1
    print(f"[Suite 1 PASS] Verified {euclid_count} Euclid cycles C_{{a+b}} (a <= 50).")

    # Suite 2: Explicit bounce-path Hamiltonian cycles at L = q*(a+b) + d for all coprime a <= 35
    L_count = 0
    max_L = 0
    max_q = 0
    for a in range(2, 36):
        for b in range(a + 1, 2 * a):
            if math.gcd(a, b) == 1:
                d = b - a
                q = 2 * ((a + 2 * d - 1) // (2 * d))
                L = q * (a + b) + d
                cyc = build_ham_at_L(a, b)
                verify_ham_cycle(a, b, L, cyc)
                L_count += 1
                max_L = max(max_L, L)
                max_q = max(max_q, q)
    print(
        f"[Suite 2 PASS] Verified {L_count} explicit bounce-path cycles at L = q(a+b)+d "
        f"(a <= 35, max q = {max_q}, max L = {max_L})."
    )

    # Suite 3: Splicing closure & explicit Frobenius threshold coverage (both parities)
    test_pairs = [
        (2, 3), (3, 4), (4, 5), (5, 6), (5, 8), (6, 7),
        (3, 5), (5, 7), (5, 9), (7, 9), (7, 11),
    ]
    frobenius_cycles = 0
    for a, b in test_pairs:
        d = b - a
        q = 2 * ((a + 2 * d - 1) // (2 * d))
        L = q * (a + b) + d
        c_ab = euclid_cycle(a, b)
        c_L = build_ham_at_L(a, b)
        verify_ham_cycle(a, b, a + b, c_ab)
        verify_ham_cycle(a, b, L, c_L)

        # Build a small bank of multiples via splicing
        if (a * b) % 2 == 0:
            u, v = a + b, L
            assert math.gcd(u, v) == 1
            N0 = (u - 1) * (v - 1)
            step = 1
        else:
            u, v = (a + b) // 2, L // 2
            assert math.gcd(u, v) == 1
            N0 = 2 * (u - 1) * (v - 1)
            step = 2

        # Verify every admissible n in [N0, N0 + 20 * step] by explicit splicing
        for n in range(N0, N0 + 20 * step + 1, step):
            target = n if step == 1 else n // 2
            # Find non-negative x, y with x*u + y*v = target
            found = None
            for y in range(u):
                if target >= y * v and (target - y * v) % u == 0:
                    x = (target - y * v) // u
                    found = (x, y)
                    break
            assert found is not None, f"Frobenius representation failed for ({a},{b}), n={n}"
            x, y = found
            pieces = [c_ab] * x + [c_L] * y
            cyc = pieces[0]
            for nxt in pieces[1:]:
                cyc = splice_cycles(a, b, cyc, nxt)
            verify_ham_cycle(a, b, n, cyc)
            frobenius_cycles += 1
    print(
        f"[Suite 3 PASS] Verified {frobenius_cycles} explicit spliced Hamiltonian cycles "
        f"covering Frobenius thresholds across {len(test_pairs)} coprime pairs (even & odd ab)."
    )

    # Suite 4: Odd-abn bipartite obstruction check
    odd_checks = 0
    for a, b in [(3, 5), (5, 7), (5, 9), (7, 9), (7, 11)]:
        for n in range(3, 50, 2):
            evens = sum(1 for v in range(n) if v % 2 == 0)
            odds = sum(1 for v in range(n) if v % 2 == 1)
            assert evens == odds + 1  # bipartite on unequal parts => no Hamiltonian cycle
            for u in range(n):
                for step_val in (a, b):
                    if u + step_val < n:
                        assert (u % 2) != ((u + step_val) % 2)
            odd_checks += 1
    print(f"[Suite 4 PASS] Verified bipartite odd-abn obstruction on {odd_checks} instances.")
    print("ALL 4 VERIFICATION SUITES PASSED 100%.")


if __name__ == "__main__":
    main()
