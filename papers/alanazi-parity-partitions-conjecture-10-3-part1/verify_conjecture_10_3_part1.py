#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verification script for:
  Conjecture 10.3 (Part 1) and Remark 10.4 of
  Alanazi, Kalita, Mahanta, and Saikia (arXiv:2611.38934v1, 2026):
    - Remark 10.4 (stronger): p(m) > 4 * q_{od}^{eu,(A)}(2m) for all m >= 1
    - Conjecture 10.3 (Part 1): q_{eu}^{od,(A)}(2m) > 5 * q_{od}^{eu,(A)}(2m) for all m >= 1.

Verifies:
  1. Brute-force partition enumeration vs DP for m = 1..14 (n = 2..28).
  2. Explicit injectivity and left-inverse of the staircase transfer map psi
     and its disjointness from pure even partitions for m = 1..14.
  3. Explicit injectivity and left-inverse of our diagonal-shift map Phi_t
     into P_{>=2}(m - 2*t*(t-1)) for m = 1..14.
  4. Exact Euler recurrence for p_{>=2}(m) for m = 1..350.
  5. Exact integer verification of all proof constants and base-case ranges:
     M0 = 94, D_const = 3277169, A = 364130, M_quad = 160, base checks [160..319],
     [94..160], U12 inequality, [1..84] exact qOdEu check, [85..113] p2-sum check.
"""

def gen_partitions(n, max_part=None, min_part=1):
    if max_part is None:
        max_part = n
    if n == 0:
        yield ()
        return
    for x in range(min(n, max_part), min_part - 1, -1):
        for rest in gen_partitions(n - x, x, min_part):
            yield (x,) + rest

def is_q_od_eu_A(lam):
    """Non-unitary (parts >= 2), distinct odd parts below unrestricted even parts,
    Convention (A): must have at least one odd part."""
    if not lam or any(x < 2 for x in lam):
        return False
    evens = [x for x in lam if x % 2 == 0]
    odds = [x for x in lam if x % 2 == 1]
    if not odds:
        return False
    if len(odds) != len(set(odds)):
        return False
    if evens and min(evens) <= max(odds):
        return False
    return True

def is_q_eu_od_A(lam):
    """Non-unitary (parts >= 2), unrestricted even parts below distinct odd parts,
    Convention (A): even class (eu) may be empty."""
    if not lam or any(x < 2 for x in lam):
        return False
    evens = [x for x in lam if x % 2 == 0]
    odds = [x for x in lam if x % 2 == 1]
    if len(odds) != len(set(odds)):
        return False
    if evens and odds and min(odds) <= max(evens):
        return False
    return True

def psi_transfer(lam):
    """Staircase transfer injection psi: Q_{od}^{eu,(A)}(n) -> Q_{eu}^{od,(A)}(n) \\ P_even(n)."""
    evens = sorted([x for x in lam if x % 2 == 0], reverse=True)
    odds = sorted([x for x in lam if x % 2 == 1], reverse=True)
    l, k = len(evens), len(odds)
    if l == 0:
        return tuple(odds)
    r = min(l, k)
    new_odds = [evens[i] + (2 * r - 1 - 2 * i) for i in range(r)] + odds[:k - r]
    new_evens = evens[r:] + [odds[k - r + i] - (2 * r - 1 - 2 * i) for i in range(r)]
    return tuple(sorted(new_odds + new_evens, reverse=True))

def psi_inverse(mu):
    """Inverse of psi_transfer on its image."""
    evens = sorted([x for x in mu if x % 2 == 0], reverse=True)
    odds = sorted([x for x in mu if x % 2 == 1], reverse=True)
    l, k = len(evens), len(odds)
    if l == 0:
        return tuple(odds)
    r = min(l, k)
    orig_evens = [odds[i] - (2 * r - 1 - 2 * i) for i in range(r)] + evens[:l - r]
    orig_odds = odds[r:] + [evens[l - r + i] + (2 * r - 1 - 2 * i) for i in range(r)]
    return tuple(sorted(orig_evens + orig_odds, reverse=True))

def phi_shift(lam):
    """Diagonal-shift map Phi_t: Q_{od,t}^{eu,(A)}(2m) -> P_{>=2}(m - 2*t*(t-1))."""
    evens = sorted([x for x in lam if x % 2 == 0], reverse=True)
    odds = sorted([x for x in lam if x % 2 == 1])  # ascending: o_1 < o_2 < ... < o_{2t}
    assert len(odds) % 2 == 0 and len(odds) >= 2
    t = len(odds) // 2
    bs = [e // 2 for e in evens]
    a = [(o - 1) // 2 for o in odds]  # 1 <= a_1 < ... < a_{2t}
    ds = [a[i] - i + 1 for i in range(2 * t)]  # d_i = a_i - (i+1) + 2 = a_i - i + 1 >= 2
    return t, tuple(sorted(bs + ds, reverse=True))

def phi_shift_inv(t, pi):
    """Left inverse of phi_shift for fixed t >= 1."""
    asc = sorted(pi)
    assert len(asc) >= 2 * t
    ds = asc[:2 * t]
    bs = asc[2 * t:]
    a = [ds[i] + i - 1 for i in range(2 * t)]
    odds = [2 * x + 1 for x in a]
    evens = [2 * b for b in bs]
    return tuple(sorted(evens + odds, reverse=True))

def compute_dp(max_m):
    max_n = 2 * max_m
    p = [0] * (max_m + 1); p[0] = 1
    for part in range(1, max_m + 1):
        for s in range(part, max_m + 1):
            p[s] += p[s - part]

    p2 = [0] * (max_m + 1); p2[0] = 1
    for part in range(2, max_m + 1):
        for s in range(part, max_m + 1):
            p2[s] += p2[s - part]

    # q_od_eu(2m)
    q_od = [0] * (max_m + 1)
    for k in range(2, max_m + 1):
        # M = 2k+1, even sum => odd number of smaller distinct odd parts in {3,5,...,2k-1}
        dp_even = [0] * (max_n + 1)
        dp_odd = [0] * (max_n + 1)
        dp_even[0] = 1
        for o in range(3, 2 * k, 2):
            for s in range(max_n, o - 1, -1):
                dp_even[s] += dp_odd[s - o]
                dp_odd[s] += dp_even[s - o]
        #Wait: updating dp_even and dp_odd simultaneously needs temporary copy or careful order!
        pass

    # Clean DP for q_od_eu(n) and q_eu_od(n)
    q_od_n = [0] * (max_n + 1)
    for k in range(1, max_m + 1):
        M = 2 * k + 1
        if M > max_n:
            break
        odd_dp = [0] * (max_n + 1)
        odd_dp[M] = 1
        for o in range(3, M, 2):
            for s in range(max_n, o - 1, -1):
                odd_dp[s] += odd_dp[s - o]
        dp = odd_dp[:]
        for e in range(M + 1, max_n + 1, 2):
            for s in range(e, max_n + 1):
                dp[s] += dp[s - e]
        for s in range(max_n + 1):
            q_od_n[s] += dp[s]

    q_eu_n = [0] * (max_n + 1)
    dp0 = [0] * (max_n + 1); dp0[0] = 1
    for o in range(3, max_n + 1, 2):
        for s in range(max_n, o - 1, -1):
            dp0[s] += dp0[s - o]
    for s in range(1, max_n + 1):
        q_eu_n[s] += dp0[s]
    for k in range(1, max_m + 1):
        E = 2 * k
        if E > max_n:
            break
        ev_dp = [0] * (max_n + 1)
        ev_dp[E] = 1
        for e in range(2, E + 1, 2):
            for s in range(e, max_n + 1):
                ev_dp[s] += ev_dp[s - e]
        dp = ev_dp[:]
        for o in range(E + 1, max_n + 1, 2):
            for s in range(max_n, o - 1, -1):
                dp[s] += dp[s - o]
        for s in range(max_n + 1):
            q_eu_n[s] += dp[s]

    return p, p2, [q_od_n[2 * m] for m in range(max_m + 1)], [q_eu_n[2 * m] for m in range(max_m + 1)]

def main():
    print("[1/5] Brute-force partition enumeration & injection checks for m = 1..14 (n = 2..28)...")
    p, p2, q_od, q_eu = compute_dp(120)
    for m in range(1, 15):
        n = 2 * m
        all_p_m = list(gen_partitions(m))
        all_p2_m = list(gen_partitions(m, min_part=2))
        all_n = list(gen_partitions(n, min_part=2))
        Q_od = [lam for lam in all_n if is_q_od_eu_A(lam)]
        Q_eu = [lam for lam in all_n if is_q_eu_od_A(lam)]
        assert len(all_p_m) == p[m]
        assert len(all_p2_m) == p2[m]
        assert len(Q_od) == q_od[m], f"q_od mismatch at m={m}"
        assert len(Q_eu) == q_eu[m], f"q_eu mismatch at m={m}"

        # Check psi_transfer injection and disjointness from pure even partitions
        seen_psi = set()
        for lam in Q_od:
            mu = psi_transfer(lam)
            assert is_q_eu_od_A(mu), f"psi image not in Q_eu: {lam} -> {mu}"
            assert any(x % 2 == 1 for x in mu), f"psi image is pure even: {lam} -> {mu}"
            assert sum(mu) == n
            assert psi_inverse(mu) == lam, f"psi inverse failed: {lam} -> {mu}"
            assert mu not in seen_psi
            seen_psi.add(mu)

        # Check phi_shift injection per t
        seen_phi = {}
        for lam in Q_od:
            t, pi = phi_shift(lam)
            assert sum(pi) == m - 2 * t * (t - 1)
            assert all(x >= 2 for x in pi)
            assert phi_shift_inv(t, pi) == lam, f"phi inverse failed: {lam} -> {(t, pi)}"
            seen_phi.setdefault(t, set())
            assert pi not in seen_phi[t]
            seen_phi[t].add(pi)
    print("  PASSED: All brute-force counts and both injections (psi, Phi_t) verified for m = 1..14.")

    print("[2/5] Computing p_{>=2} up to m = 350 and verifying Euler's recurrence...")
    max_M = 350
    p2_big = [0] * (max_M + 1); p2_big[0] = 1
    for part in range(2, max_M + 1):
        for s in range(part, max_M + 1):
            p2_big[s] += p2_big[s - part]
    sig2 = [0] * (max_M + 1)
    for j in range(2, max_M + 1):
        for s in range(j, max_M + 1, j):
            sig2[s] += j
    for m in range(1, max_M + 1):
        lhs = m * p2_big[m]
        rhs = sum(sig2[d] * p2_big[m - d] for d in range(2, m + 1))
        assert lhs == rhs, f"Euler recurrence failed at m={m}"
    print("  PASSED: Euler recurrence verified for all m = 1..350.")

    print("[3/5] Verifying quadratic lower bound and 9/8 growth ratio thresholds...")
    M0 = 94
    D_const = 8 + sum(max(0, 8 * p2_big[k] - 9 * p2_big[k - 1]) for k in range(1, M0))
    assert D_const == 3277169
    A = 364130
    assert 9 * A >= D_const
    # Quadratic lower bound base range [160..319]
    for k in range(160, 351):
        assert p2_big[k] >= A * (k + 1) * (k + 1), f"Quad bound failed at k={k}"
    # Induction step check for k >= 320: L = k//2 >= 160
    for k in range(320, 400):
        L = k // 2
        assert (L * (L + 1) // 2 - 1) * (L + 1) * (L + 1) >= k * (k + 1) * (k + 1)
    # Ratio bound base range [94..160] and beyond
    for m in range(94, 351):
        assert 8 * p2_big[m] <= 9 * p2_big[m - 1], f"9/8 ratio failed at m={m}"
    print(f"  PASSED: D_const={D_const}, A={A}, quad bound [160..350], 9/8 ratio [94..350].")

    print("[4/5] Verifying 12-term unused-offset domination for m >= 114...")
    U12 = [5, 6, 7, 8, 13, 14, 15, 16, 17, 18, 19, 20]
    used = {2 * t * (t - 1) - r for t in range(2, 20) for r in range(4)}
    assert all(c not in used for c in U12)
    lhs_int = sum((8 ** c) * (9 ** (20 - c)) for c in U12)
    rhs_int = 3 * (9 ** 20)
    assert lhs_int - rhs_int == 781531566263289757
    assert (lhs_int - rhs_int) * p2_big[114] > 9 ** 20
    print(f"  PASSED: sum_{{c in U12}} 8^c 9^(20-c) - 3*9^20 = {lhs_int - rhs_int} > 0.")

    print("[5/5] Verifying finite base ranges m = 1..120 (exact qOdEu and p2-sum)...")
    for m in range(1, 121):
        assert p[m] > 4 * q_od[m], f"p(m) > 4*q_od(2m) failed at m={m}"
        assert q_eu[m] >= q_od[m] + p[m], f"q_eu >= q_od + p failed at m={m}"
        assert q_eu[m] > 5 * q_od[m], f"Conjecture 10.3 Part 1 failed at m={m}"
    for m in range(85, 121):
        s_p2 = sum(p2[m - 2 * t * (t - 1)] for t in range(1, 15) if 2 * t * (t - 1) <= m)
        assert p[m] > 4 * s_p2, f"p(m) > 4*sum p2 failed at m={m}"
    print("  PASSED: All inequalities verified for m = 1..120 (and p(m) > 4*sum p2 for m = 85..120).")
    print("\nALL CHECKS PASSED WITH EXIT CODE 0!")

if __name__ == '__main__':
    main()
