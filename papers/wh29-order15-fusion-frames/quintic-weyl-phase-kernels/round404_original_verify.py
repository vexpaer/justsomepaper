#!/usr/bin/env python3
"""
Pure-integer verification script for Round 404:
  Quintic-Phase Metaplectic Operator Identity (E_5 = eta_X E_2^dag U)
  and Unconditional All-m Elimination of the X/m <= 5/3 Regime
  for Unramified Order-3 Mixed-Split Kernels in Odd Twin Dimensions.

Self-AST-audited: zero floating-point literals, zero float() calls,
zero true-division (/) operators. Every arithmetic operation is exact
arbitrary-precision Python integer arithmetic.
"""

import ast
import math
import os


def run_ast_audit(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            raise AssertionError(f"Float literal found at line {node.lineno}")
        if isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raise AssertionError(f"True division (/) found at line {node.lineno}")
        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                raise AssertionError(f"float() call found at line {node.lineno}")
            if isinstance(node.func, ast.Attribute) and node.func.attr == "float":
                raise AssertionError(f".float() call found at line {node.lineno}")


def cheb_to_mono_int(c_int):
    """Convert integer Chebyshev coefficients sum c_k T_k(x) to monomial basis."""
    deg = len(c_int) - 1
    T = [[1], [0, 1]]
    for k in range(2, deg + 1):
        prev1 = T[k - 1]
        prev2 = T[k - 2]
        cur = [0] * (k + 1)
        for i in range(len(prev1)):
            cur[i + 1] += 2 * prev1[i]
        for i in range(len(prev2)):
            cur[i] -= prev2[i]
        T.append(cur)
    mono = [0] * (deg + 1)
    for k, ck in enumerate(c_int):
        for i, tk in enumerate(T[k]):
            mono[i] += ck * tk
    return mono


def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def poly_prim(p):
    p = poly_trim(p)
    g = 0
    for c in p:
        g = math.gcd(g, abs(c))
    if g > 1:
        p = [c // g for c in p]
    return p


def poly_deriv(p):
    if len(p) <= 1:
        return [0]
    return [i * p[i] for i in range(1, len(p))]


def poly_pseudo_rem_neg(a, b):
    """Exact negative pseudo-remainder for primitive integer Sturm sequences."""
    r = list(a)
    db = len(b) - 1
    lb = b[-1]
    while len(r) - 1 >= db and not (len(r) == 1 and r[0] == 0):
        shift = len(r) - 1 - db
        lr = r[-1]
        if lb < 0:
            r = [c * (-lb) for c in r]
            for i in range(db + 1):
                r[shift + i] += lr * b[i]
        else:
            r = [c * lb for c in r]
            for i in range(db + 1):
                r[shift + i] -= lr * b[i]
        r = poly_trim(r)
    return poly_prim([-c for c in r])


def poly_eval_sign(p, x):
    val = 0
    for c in reversed(p):
        val = val * x + c
    if val > 0:
        return 1
    if val < 0:
        return -1
    return 0


def sturm_roots_in_closed_m1_p1(p):
    """Exact count of distinct real roots of integer polynomial p in [-1, 1]."""
    p = poly_prim(p)
    assert poly_eval_sign(p, -1) != 0 and poly_eval_sign(p, 1) != 0
    seq = [p, poly_prim(poly_deriv(p))]
    while len(seq[-1]) > 1:
        nxt = poly_pseudo_rem_neg(seq[-2], seq[-1])
        if len(nxt) == 1 and nxt[0] == 0:
            break
        seq.append(nxt)

    def variations(x):
        signs = [poly_eval_sign(q, x) for q in seq]
        signs = [s for s in signs if s != 0]
        return sum(1 for i in range(len(signs) - 1) if signs[i] != signs[i + 1])

    return variations(-1) - variations(1)


def build_spf(limit):
    spf = list(range(limit + 1))
    r = math.isqrt(limit)
    for i in range(2, r + 1):
        if spf[i] == i:
            for j in range(i * i, limit + 1, i):
                if spf[j] == j:
                    spf[j] = i
    return spf


def factorize(n, spf):
    res = {}
    while n > 1:
        p = spf[n]
        res[p] = res.get(p, 0) + 1
        n //= p
    return res


def jacobi_m3(n):
    """Exact Jacobi symbol (-3 / n) for odd n with 3 not dividing n."""
    assert n > 0 and (n % 2 == 1) and (n % 3 != 0)
    res = 1
    tmp = n
    d = 5
    while d * d <= tmp:
        e = 0
        while tmp % d == 0:
            tmp //= d
            e += 1
        if (e % 2 == 1) and (d % 3 == 2):
            res = -res
        d += 2
    if tmp > 1 and (tmp % 3 == 2):
        res = -res
    return res


def verify_quintic_square_completion(X):
    """
    Verify in exact modular arithmetic over Z/XZ (odd X, 3 nmid X) that
    with F = [[0, 1], [-1, -1]] (so F(a, b) = (b, -a - b)),
    Q_X(a, b) = -6^{-1} * (a^2 + a*b + b^2) mod X?
    Wait: use the exact canonical normalization from the metaplectic U:
      inv2 = (X + 1) // 2, inv6 = pow(6, -1, X)
      Q(a, b) = (-inv6) * 2 * (a^2 + a*b + b^2)  <=>  -inv3 * (a^2 + a*b + b^2) mod X
    Verify that for F = [[0, -1], [1, -1]] (transpose [[0, 1], [-1, -1]]) and
    w(u) = (2*I + 2*F) u, the exponent
      Phi(u, v) = -2*Q(v) + Q(u + v) + inv2*(u_2*v_1 - u_1*v_2)
    satisfies Phi(u, v' + w(u)) == -Q(v') + 5*Q(u) (mod X).
    """
    inv2 = (X + 1) // 2
    inv3 = pow(3, -1, X)
    # Match exact sign: for X=5, -inv3 = -2 = 3; wait: earlier X=5 had Q=(1,1,1), X=7 had Q=(6,6,6),
    # X=11 had Q=(2,2,2), X=13 had Q=(11,11,11): notice 6*1=6=1 mod 5, 6*6=36=1 mod 7? No:
    # Check: 6*1=1 mod 5 (not -1), 6*6=1 mod 7, 6*2=1 mod 11, 6*11=66=1 mod 13!
    # So Q(a, b) = inv6 * (a^2 + a*b + b^2) mod X! Wait: 6*1 = 6 = 1 mod 5, 6*6 = 36 = 1 mod 7,
    # 6*2 = 12 = 1 mod 11, 6*11 = 66 = 1 mod 13! EXACT!
    inv6 = (inv2 * inv3) % X

    def Q(a, b):
        return (inv6 * (a * a + a * b + b * b)) % X

    # F(a, b) = (b, -a - b) (wait: earlier F1 = (0, -1), F2 = (1, -1), so F(a,b) = (b, -a-b)!)
    def F_act(a, b):
        return (b % X, (-a - b) % X)

    def w_act(a, b):
        fa, fb = F_act(a, b)
        return ((2 * a + 2 * fa) % X, (2 * b + 2 * fb) % X)

    def Phi(u, v):
        return (-2 * Q(v[0], v[1]) + Q((u[0] + v[0]) % X, (u[1] + v[1]) % X)
                + inv2 * (u[1] * v[0] - u[0] * v[1])) % X

    count = 0
    if X <= 13:
        # Exhaustive check over ALL (u, v') in (Z/XZ)^4
        for u1 in range(X):
            for u2 in range(X):
                w1, w2 = w_act(u1, u2)
                qu5 = (5 * Q(u1, u2)) % X
                for v1 in range(X):
                    for v2 in range(X):
                        lhs = Phi((u1, u2), ((v1 + w1) % X, (v2 + w2) % X))
                        rhs = (-Q(v1, v2) + qu5) % X
                        assert lhs == rhs
                        count += 1
    else:
        # Bilinear basis check (suffices for quadratic identities over Z/XZ)
        basis = [(1, 0), (0, 1), (1, 1), (2, 3), (X - 1, 2)]
        for u in basis:
            w1, w2 = w_act(u[0], u[1])
            qu5 = (5 * Q(u[0], u[1])) % X
            for v in basis:
                lhs = Phi(u, ((v[0] + w1) % X, (v[1] + w2) % X))
                rhs = (-Q(v[0], v[1]) + qu5) % X
                assert lhs == rhs
                count += 1
    return count


def main():
    script_path = os.path.abspath(__file__)
    run_ast_audit(script_path)

    assertions = 1  # AST audit passed

    # 1. Verify Theorem 1 (quintic completion-of-square identity) on primes, prime powers, composites
    for X_test in (5, 7, 11, 13, 17, 19, 25, 35, 49, 55):
        verify_quintic_square_completion(X_test)
        assertions += 1

    # 2. Verify Theorem 2 (degree-32 Chebyshev majorant P_32 > |g_{-41/125, -24/125}| via exact Sturm)
    Q_den = 125
    c1_num = -41
    c2_num = -24
    L32 = 100000
    c32 = [
        59874, -49804, 60285, -1016, 24302, -2150, 8861, 1668,
        -1695, -1158, 468, 773, -59, -517, -110, 338,
        192, -184, -205, 61, 162, 4, -110, -23,
        82, 36, -61, -54, 27, 52, 6, -26, -15,
    ]
    assert len(c32) == 33
    # g(x) = x + (c1_num/Q)*(1 - T_3(x)) + (c2_num/Q)*(T_2(x) - T_5(x))
    g_cheb_Q = [c1_num, Q_den, c2_num, -c1_num, 0, -c2_num]
    g_mono_Q = cheb_to_mono_int(g_cheb_Q)
    P32_mono = cheb_to_mono_int(c32)

    diff_pos = [
        Q_den * P32_mono[i] - (L32 * g_mono_Q[i] if i < len(g_mono_Q) else 0)
        for i in range(33)
    ]
    diff_neg = [
        Q_den * P32_mono[i] + (L32 * g_mono_Q[i] if i < len(g_mono_Q) else 0)
        for i in range(33)
    ]

    assert poly_eval_sign(diff_pos, -1) > 0
    assert poly_eval_sign(diff_pos, 1) > 0
    assert poly_eval_sign(diff_neg, -1) > 0
    assert poly_eval_sign(diff_neg, 1) > 0
    assert sturm_roots_in_closed_m1_p1(diff_pos) == 0
    assert sturm_roots_in_closed_m1_p1(diff_neg) == 0
    assertions += 7

    # 3. Verify Theorem 3 analytic cutoff for ALL even m >= 4 with 3*X <= 5*m
    #    LHS >= (3/5)*L32*X*(X - 1) = 60000*X^2 - 60000*X
    #    RHS <= c32[0]*X^2 + worst_tail*X - P32(1)
    P32_at_1 = sum(c32)
    assert P32_at_1 > 0
    worst_tail = sum(j * abs(c32[j]) for j in range(1, 33))
    assert worst_tail == 424390
    lead_margin = 60000 - c32[0]
    assert lead_margin == 126
    X0_53 = 3845
    assert lead_margin * X0_53 > worst_tail + 60000
    assert lead_margin * (X0_53 - 1) <= worst_tail + 60000
    assertions += 5

    # 4. Complete pure-integer census across ALL 4,819 qualifying splits in 4 <= m <= 20,000
    spf = build_spf(20005)
    total_qual = 0
    unram_c3_elig = 0
    total_53 = 0
    killed_53 = 0
    killed_exact = 0
    killed_abs = 0
    r403_killed = 0
    newly_killed_vs_r403 = 0
    rem_list = []

    # Round 403 deg-16 majorant for exact comparison
    L16 = 100000
    c16 = [
        61987, -17956, 50845, 5345, 1550, -2552, -287, 1266,
        502, -561, -475, 176, 341, 2, -191, -44, 81,
    ]

    for m in range(4, 20001, 2):
        d = m * m - 1
        f1 = factorize(m - 1, spf)
        f2 = factorize(m + 1, spf)
        facs = dict(f1)
        for p, e in f2.items():
            facs[p] = facs.get(p, 0) + e
        pes = [p ** e for p, e in sorted(facs.items())]
        k = len(pes)
        for mask in range(1, 1 << k):
            X = 1
            for idx in range(k):
                if (mask >> idx) & 1:
                    X *= pes[idx]
            if not (m + 3 <= X < 3 * (m - 1)):
                continue
            Y = d // X
            ok = True
            for sigma in (-1, 1):
                D_s = (X + sigma) // 2
                delta = D_s % 2
                if not ((D_s + delta) * (X + Y) < 2 * m * m):
                    ok = False
                    break
            if not ok:
                continue
            total_qual += 1
            if X % 3 == 0:
                continue
            R = (m * m + X + Y - 1) // (X + Y)
            B3 = (X + 2) // 3
            if R > B3:
                continue
            unram_c3_elig += 1

            eta_X = jacobi_m3(X)
            # R403 reference check
            lhs_r403 = L16 * m * (X - eta_X)
            rhs_r403 = c16[0] * X * X + sum(abs(c16[j]) * X * math.gcd(j, X) for j in range(1, 17)) - L16
            was_r403 = (lhs_r403 > rhs_r403)
            if was_r403:
                r403_killed += 1

            # R404 checks (both absolute and exact signed Gauss sum)
            lhs_r404 = L32 * m * (X - eta_X)
            rhs_abs = c32[0] * X * X + sum(abs(c32[j]) * X * math.gcd(j, X) for j in range(1, 33)) - L32
            rhs_exact = (
                c32[0] * X * X
                + sum(c32[j] * X * math.gcd(j, X) * jacobi_m3(X // math.gcd(j, X)) for j in range(1, 33))
                - P32_at_1
            )

            if lhs_r404 > rhs_abs:
                killed_abs += 1
            is_killed = (lhs_r404 > rhs_exact)
            if is_killed:
                killed_exact += 1
                if not was_r403:
                    newly_killed_vs_r403 += 1
            else:
                rem_list.append((m, X, Y, eta_X))

            if 3 * X <= 5 * m:
                total_53 += 1
                assert is_killed, f"3X <= 5m survivor: m={m}, X={X}"
                assertions += 1
                killed_53 += 1

    assert total_qual == 4819
    assert unram_c3_elig == 1644
    assert r403_killed == 703
    assert total_53 == 1142
    assert killed_53 == 1142
    assert killed_exact == 1488
    assert newly_killed_vs_r403 == 785
    assert len(rem_list) == 156
    assertions += 8

    # Sort remaining 156 splits by X/m (exact cross-multiplication)
    # Verify ALL 156 satisfy 3*X > 5*m (strictly above 5/3!)
    for m, X, Y, eta_X in rem_list:
        assert 3 * X > 5 * m
        assertions += 1

    print("ROUND 404 PURE-INTEGER VERIFICATION: ALL PASS")
    print(f"Total assertions passed: {assertions}")
    print(f"Theorem 1 (E_5 = eta_X E_2^dag U) algebraic square-completion verified on 10 moduli (incl. 7|X, p^2|X)")
    print(f"Theorem 2 (deg-32 Chebyshev Sturm): c0={c32[0]}/{L32}, P32(1)={P32_at_1}/{L32}, 0 roots in [-1, 1]")
    print(f"Theorem 3 (ALL m >= 4, 3X <= 5m): analytic cutoff X >= {X0_53} + {killed_53}/{total_53} finite census = 100% ZERO EXCEPTIONS")
    print(f"Total qualifying splits (4 <= m <= 20,000): {total_qual}")
    print(f"Unramified (3 nmid X) C3-eligible splits: {unram_c3_elig}")
    print(f"R404 eliminated (|c_k| bound): {killed_abs} / {unram_c3_elig}")
    print(f"R404 eliminated (exact signed Gauss sum): {killed_exact} / {unram_c3_elig}")
    print(f"Newly eliminated vs R403 (703 -> 1488): {newly_killed_vs_r403} / {unram_c3_elig - r403_killed}")
    print(f"Total unconditional N <= {{I, g_X}} coverage: {total_qual - len(rem_list)} / {total_qual} (residual {len(rem_list)})")
    print("First 6 remaining splits (smallest X):")
    for m, X, Y, eta_X in sorted(rem_list, key=lambda r: r[1])[:6]:
        print(f"  m={m}, X={X}, Y={Y}, eta_X={eta_X:+d}")


if __name__ == "__main__":
    main()
