#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification script for:
  Resolution of Zhou & Wang (AJC 95(2), 2026, pp. 335-363) Conjecture 7.2 (2122 ~ 2212)
  and its two-parameter infinite generalization 2^s 1 2^r ~ 2^r 1 2^s on revised ascent sequences.
"""
from collections import Counter


def gen_revised_ascent(n):
    """Generate all revised ascent sequences B_hat_n of length n from the verbatim definition."""
    if n == 1:
        return [(1,)]
    res = []

    def dfs(seq, seen_mask, m, must_asc):
        i = len(seq)
        if i == n:
            if seen_mask == (1 << m) - 1:
                res.append(tuple(seq))
            return
        if m - seen_mask.bit_count() > n - i - 1:
            return
        prev = seq[-1]
        lo, hi = (prev + 1, m) if must_asc else (1, prev)
        for v in range(lo, hi + 1):
            bit = 1 << (v - 1)
            is_new = (seen_mask & bit) == 0
            if is_new and i == n - 1:
                continue
            seq.append(v)
            dfs(seq, seen_mask | bit, m, is_new)
            seq.pop()

    for m in range(1, n):
        dfs([m], 1 << (m - 1), m, False)
    return res


def is_revised_ascent_verbatim(x):
    """Check verbatim definition: Cayley permutation with Ascbot(x) = Nub(x)."""
    n = len(x)
    if n == 0:
        return False
    m = max(x)
    if set(x) != set(range(1, m + 1)):
        return False
    nub = {x.index(v) for v in range(1, m + 1)}
    ascbot = {0} | {i for i in range(n - 1) if x[i] < x[i + 1]}
    return nub == ascbot


def avoids_pattern_verbatim(x, pat):
    """Verbatim Cayley pattern avoidance check via subsequence standardization."""
    k = len(pat)
    n = len(x)

    def match(idx, chosen):
        c = len(chosen)
        if c == k:
            return True
        p_cur = pat[c]
        for j in range(idx, n - (k - c) + 1):
            v = x[j]
            ok = True
            for t in range(c):
                if (pat[t] < p_cur) != (chosen[t] < v) or (pat[t] == p_cur) != (chosen[t] == v):
                    ok = False
                    break
            if ok:
                chosen.append(v)
                if match(j + 1, chosen):
                    return True
                chosen.pop()
        return False

    return not match(0, [])


def avoids_2s12r(x, s, r):
    """Fast characterization of avoiding 2^s 1 2^r."""
    for a in range(1, max(x) + 1):
        pos = [i for i, v in enumerate(x) if v == a]
        if len(pos) >= r + s and any(x[k] < a for k in range(pos[s - 1] + 1, pos[-r])):
            return False
    return True


def block_composition(x, a):
    """Return the block composition c_a(x) = (d_0 + 1, d_1, ..., d_k) of letter a."""
    pos = [i for i, v in enumerate(x) if v == a]
    if not pos:
        return ()
    i1, ilast = pos[0], pos[-1]
    lt = [k for k in range(i1 + 1, ilast) if x[k] < a]
    if not lt:
        return (len(pos),)
    j0 = lt[0]
    d0 = sum(1 for k in range(i1 + 1, j0) if x[k] == a)
    runs = []
    idx = j0 + 1
    while idx <= ilast:
        if x[idx] == a:
            st = idx
            while idx <= ilast and x[idx] == a:
                idx += 1
            runs.append(idx - st)
        else:
            idx += 1
    return (d0 + 1,) + tuple(runs)


def rho(x, a):
    """Unconditional block-reversal involution rho_a on B_hat_{n,m}."""
    pos = [i for i, v in enumerate(x) if v == a]
    if len(pos) < 2:
        return x
    i1, ilast = pos[0], pos[-1]
    lt = [k for k in range(i1 + 1, ilast) if x[k] < a]
    if not lt:
        return x
    j0 = lt[0]
    d0 = sum(1 for k in range(i1 + 1, j0) if x[k] == a)
    # Verify Pure-Block Lemma: all d0 copies of a before j0 are contiguous right before j0
    assert all(x[k] == a for k in range(j0 - d0, j0))
    runs = []
    idx = j0 + 1
    while idx <= ilast:
        if x[idx] == a:
            st = idx
            while idx <= ilast and x[idx] == a:
                idx += 1
            runs.append((st, idx - st))
        else:
            idx += 1
    # Verify Separator Lemma: every two consecutive runs are separated by an element < a
    for t in range(len(runs) - 1):
        st1, ln1 = runs[t]
        st2, _ = runs[t + 1]
        assert any(x[k] < a for k in range(st1 + ln1, st2))
    ds = [d0] + [ln for _, ln in runs]
    new_ds = [ds[-1] - 1] + list(reversed(ds[1:-1])) + [ds[0] + 1]
    out = list(x[:j0 - d0])
    out.extend([a] * new_ds[0])
    prev_end = j0
    for t, (st, ln) in enumerate(runs):
        out.extend(x[prev_end:st])
        out.extend([a] * new_ds[t + 1])
        prev_end = st + ln
    out.extend(x[prev_end:])
    return tuple(out)


def Phi(x):
    """Global involution Phi = rho_1 o rho_2 o ... o rho_m."""
    cur = x
    for a in range(1, max(x) + 1):
        cur = rho(cur, a)
    return cur


def main():
    expected_fishburn = [1, 1, 2, 5, 15, 53, 217, 1014, 5335]
    expected_2122 = [1, 1, 2, 4, 9, 23, 67, 222, 830]

    print("=== Verifying Zhou & Wang Conjecture 7.2 (2122 ~ 2212) and 2^s 1 2^r ~ 2^r 1 2^s ===")
    for n in range(1, 10):
        B = gen_revised_ascent(n)
        assert len(B) == expected_fishburn[n - 1], f"Fishburn mismatch at n={n}"
        for x in B:
            assert is_revised_ascent_verbatim(x)
            m = max(x)
            # Check every rho_a is a multiplicity-preserving involution on B_hat_{n,m}
            for a in range(1, m + 1):
                y = rho(x, a)
                assert is_revised_ascent_verbatim(y)
                assert Counter(y) == Counter(x)
                assert rho(y, a) == x
                # Check exact block-composition reversal for a and invariance for b != a
                assert block_composition(y, a) == tuple(reversed(block_composition(x, a)))
                for b in range(1, m + 1):
                    if b != a:
                        assert block_composition(y, b) == block_composition(x, b)
            # Check commutativity rho_a o rho_b = rho_b o rho_a for n <= 8
            if n <= 8:
                for a in range(1, m + 1):
                    for b in range(a + 1, m + 1):
                        assert rho(rho(x, a), b) == rho(rho(x, b), a)
            # Check global involution Phi
            y = Phi(x)
            assert is_revised_ascent_verbatim(y)
            assert Phi(y) == x
            assert Counter(y) == Counter(x)
            # Check verbatim 2122 <-> 2212 for n <= 8 and fast 2^s 1 2^r <-> 2^r 1 2^s for all n <= 9
            if n <= 8:
                assert avoids_pattern_verbatim(x, (2, 1, 2, 2)) == avoids_2s12r(x, 1, 2)
                assert avoids_pattern_verbatim(x, (2, 2, 1, 2)) == avoids_2s12r(x, 2, 1)
                assert avoids_pattern_verbatim(x, (2, 1, 2, 2)) == avoids_pattern_verbatim(y, (2, 2, 1, 2))
            for s, r in [(1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]:
                assert avoids_2s12r(x, s, r) == avoids_2s12r(y, r, s)

        c2122 = sum(1 for x in B if avoids_2s12r(x, 1, 2))
        c2212 = sum(1 for x in B if avoids_2s12r(x, 2, 1))
        assert c2122 == c2212 == expected_2122[n - 1]
        c21222 = sum(1 for x in B if avoids_2s12r(x, 1, 3))
        c221222 = sum(1 for x in B if avoids_2s12r(x, 2, 3))
        print(
            f"n={n}: |B_n|={len(B):4d} | |B_n(2122)|=|B_n(2212)|={c2122:3d} "
            f"| |B_n(212^3)|={c21222:4d} | |B_n(2^2 1 2^3)|={c221222:4d} [ALL PASS]"
        )

    print("ALL VERIFICATION CHECKS PASSED.")


if __name__ == "__main__":
    main()
