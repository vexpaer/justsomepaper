#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the complete bijective
resolution of BOTH open questions of Aubrey Blecher & Arnold Knopfmacher,
"Reservoirs in Permutations", Discrete Mathematics Letters 18 (2026), 28–33,
DOI: 10.47443/dml.2026.111.

Verifies exhaustively for all n = 1, 2, 3, 4, 5, 6:
  1. Open Question 1 (Remark 2.2):
     - Exact equality between recursive deterministic Quicksort key comparisons
       quicksort_cmp(sigma) and the number of ordered pivot-comparison pairs in sigma.
     - Exact 1-to-1 bijection Psi_full between all Quicksort key comparisons on S_n
       and all reservoirs (verbatim Blecher–Knopfmacher definition) in S_{n+1}.
     - Exact refined statistic preservation: value-span d = |b - a| maps to
       bounding-wall distance d from the outer boundary.
  2. Open Question 2 (Remark 3.1):
     - Exact 2-to-1 bijection Phi_full between unit water cells of modified
       permutations (n+1, sigma) of S_n (times {L, R}) and all wet columns
       (total reservoir width) in S_{n+1}.
     - Exact refined statistic preservation: water cell at height v above bar
       sigma_j maps to right wet column i = v with max bar n+1 at position sigma_j.
     - Explicit confirmation that for n = 3, W(4) = 20 and a(3) = 10 (correcting
       the minor numerical slip "16 and 8" in Remark 3.1 of the original paper).
"""

from itertools import permutations


def water_profile(p):
    n = len(p)
    lmax, rmax = [0] * n, [0] * n
    m = 0
    for i in range(n):
        m = max(m, p[i])
        lmax[i] = m
    m = 0
    for i in range(n - 1, -1, -1):
        m = max(m, p[i])
        rmax[i] = m
    return [min(lmax[i], rmax[i]) - p[i] for i in range(n)]


def reservoirs_list(p):
    """Verbatim Blecher-Knopfmacher reservoirs: maximal contiguous wet runs (l, r) with r - l >= 2."""
    cap = water_profile(p)
    n = len(p)
    res = []
    i = 0
    while i < n:
        if cap[i] == 0 and i + 1 < n and cap[i + 1] > 0:
            j = i + 1
            while j < n and cap[j] > 0:
                j += 1
            assert j < n and cap[j] == 0 and j - i >= 2
            res.append((i + 1, j + 1))  # 1-indexed (l, r)
            i = j
        else:
            i += 1
    return res


def quicksort_cmp(xs):
    """Deterministic Quicksort (first element as pivot) exact key comparison count."""
    if len(xs) <= 1:
        return 0
    p = xs[0]
    left = [x for x in xs[1:] if x < p]
    right = [x for x in xs[1:] if x > p]
    return (len(xs) - 1) + quicksort_cmp(left) + quicksort_cmp(right)


def inv_perm(s):
    n = len(s)
    inv = [0] * n
    for idx, val in enumerate(s):
        inv[val - 1] = idx + 1
    return tuple(inv)


def rev_perm(p):
    return tuple(reversed(p))


def comp_val(s):
    n = len(s)
    return tuple(n + 1 - x for x in s)


def alpha(a, b, x):
    d = b - a
    if 1 <= x < a:
        return x + d + 1
    elif x == a:
        return d
    elif a < x < b:
        return x - a
    elif x == b:
        return d + 1
    else:
        return x


def alpha_inv(a, b, y):
    d = b - a
    if 1 <= y < d:
        return y + a
    elif y == d:
        return a
    elif y == d + 1:
        return b
    elif d + 1 < y <= b:
        return y - d - 1
    else:
        return y


def next_greater_1idx(p, l):
    for r in range(l + 1, len(p) + 1):
        if p[r - 1] > p[l - 1]:
            return r
    raise RuntimeError("No greater element found")


def psi_right_to_left_res(sigma, a, b):
    n = len(sigma)
    tau = inv_perm(sigma)
    d = b - a
    rho = [n + 1 - tau[alpha_inv(a, b, y) - 1] for y in range(1, n + 1)]
    r = n + 2 - a
    pi = tuple(rho[:r - 1] + [n + 1] + rho[r - 1:])
    right_wall = next_greater_1idx(pi, d)
    return (pi, (d, right_wall))


def psi_left_res_to_right(pi, l, _rw):
    n = len(pi) - 1
    r = pi.index(n + 1) + 1
    a = n + 2 - r
    b = a + l
    rho = [x for x in pi if x != n + 1]
    tau = tuple(n + 1 - rho[alpha(a, b, x) - 1] for x in range(1, n + 1))
    return (inv_perm(tau), a, b)


def psi_full_forward(sigma, a, b):
    n = len(sigma)
    if a < b:
        return psi_right_to_left_res(sigma, a, b)
    else:
        pi, (l, rw) = psi_right_to_left_res(comp_val(sigma), n + 1 - a, n + 1 - b)
        return (rev_perm(pi), (n + 2 - rw, n + 2 - l))


def psi_full_backward(pi, l, rw):
    n = len(pi) - 1
    pos_max = pi.index(n + 1) + 1
    if rw <= pos_max:
        return psi_left_res_to_right(pi, l, rw)
    else:
        sigma_c, ac, bc = psi_left_res_to_right(rev_perm(pi), n + 2 - rw, n + 2 - l)
        return (comp_val(sigma_c), n + 1 - ac, n + 1 - bc)


def phi_cell_to_right_wet(sigma, j, v):
    n = len(sigma)
    a = sigma[j - 1]
    tau = list(inv_perm(sigma))
    tau[a - 1], tau[v - 2] = tau[v - 2], tau[a - 1]
    pi = tuple(tau[:a - 1] + [n + 1] + tau[a - 1:])
    return (pi, v)


def phi_right_wet_to_cell(pi, i):
    n = len(pi) - 1
    a = pi.index(n + 1) + 1
    v = i
    tau = [x for x in pi if x != n + 1]
    tau[a - 1], tau[v - 2] = tau[v - 2], tau[a - 1]
    sigma = inv_perm(tau)
    j = tau[a - 1]
    return (sigma, j, v)


def phi_full_forward(sigma, j, v, side):
    n = len(sigma)
    pi, i = phi_cell_to_right_wet(sigma, j, v)
    if side == "R":
        return (pi, i)
    else:
        return (rev_perm(pi), n + 2 - i)


def phi_full_backward(pi, i):
    n = len(pi) - 1
    pos_max = pi.index(n + 1) + 1
    if i > pos_max:
        sigma, j, v = phi_right_wet_to_cell(pi, i)
        return (sigma, j, v, "R")
    else:
        sigma, j, v = phi_right_wet_to_cell(rev_perm(pi), n + 2 - i)
        return (sigma, j, v, "L")


def main():
    print("=== Exhaustive Verification of Blecher–Knopfmacher (DML 18, 2026) Open Questions 1 & 2 ===")
    for n in range(1, 7):
        # 1. Remark 2.2: Quicksort comparisons on S_n <-> Reservoirs in S_{n+1}
        qs_total_alg = 0
        Q_all = set()
        for s in permutations(range(1, n + 1)):
            c_alg = quicksort_cmp(s)
            qs_total_alg += c_alg
            pos = inv_perm(s)
            pairs_s = 0
            for a in range(1, n + 1):
                for b in range(1, n + 1):
                    if a == b:
                        continue
                    lo, hi = (a, b) if a < b else (b, a)
                    if all(pos[a - 1] < pos[x - 1] for x in range(lo, hi + 1) if x != a):
                        Q_all.add((s, a, b))
                        pairs_s += 1
            assert c_alg == pairs_s, f"Quicksort pair count mismatch at {s}"

        R_all = set()
        for p in permutations(range(1, n + 2)):
            for res in reservoirs_list(p):
                R_all.add((p, res))

        assert len(Q_all) == qs_total_alg == len(R_all)
        img_res = set()
        for item in Q_all:
            pi, (l, rw) = psi_full_forward(*item)
            assert (pi, (l, rw)) in R_all
            assert psi_full_backward(pi, l, rw) == item
            # Check refined span-to-outer-wall preservation
            _, a, b = item
            d = abs(b - a)
            pos_max = pi.index(n + 1) + 1
            if rw <= pos_max:
                assert l == d
            else:
                assert rw == n + 2 - d
            img_res.add((pi, (l, rw)))
        assert img_res == R_all

        # 2. Remark 3.1: Modified water cells (times 2) <-> Wet columns in S_{n+1}
        A_all = set()
        cap_sum = 0
        for s in permutations(range(1, n + 1)):
            prof = water_profile((n + 1,) + s)
            cap_sum += sum(prof)
            for j in range(1, n + 1):
                rm = max(s[j - 1:])
                for v in range(s[j - 1] + 1, rm + 1):
                    A_all.add((s, j, v))
        assert len(A_all) == cap_sum

        W_all = set()
        for p in permutations(range(1, n + 2)):
            prof = water_profile(p)
            for i in range(1, n + 2):
                if prof[i - 1] > 0:
                    W_all.add((p, i))
        assert len(W_all) == 2 * len(A_all)

        img_wet = set()
        for s, j, v in A_all:
            for side in ("R", "L"):
                pi, i = phi_full_forward(s, j, v, side)
                assert (pi, i) in W_all
                assert phi_full_backward(pi, i) == (s, j, v, side)
                # Check refined height-to-column & bar-to-maxPos preservation
                if side == "R":
                    assert i == v and pi.index(n + 1) + 1 == s[j - 1]
                else:
                    assert i == n + 2 - v and pi.index(n + 1) + 1 == n + 2 - s[j - 1]
                img_wet.add((pi, i))
        assert img_wet == W_all

        print(f"  n={n}: R(n+1)=C(n)={len(R_all):4d} (Psi_full BIJECTION OK) | "
              f"W(n+1)=2*a(n)={len(W_all):5d}=2*{len(A_all):4d} (Phi_full BIJECTION OK)")

    print("\nALL EXHAUSTIVE BIJECTION AND STATISTIC CHECKS PASSED WITH 0 ERRORS.")


if __name__ == "__main__":
    main()
