#!/usr/bin/env python3
"""
Independent zero-dependency verification of Dilcher & Ulas (INTEGERS 22, 2022, #A8, §5, p. 22)
Conjecture 2 and all intermediate lemmas in our unconditional elementary proof.
"""
import math

def f2k_exact(k: int, n: int) -> int:
    """Compute f_{2^k, n} = sum_{j=0}^n C(n, j) * (-1)^{C(j, 2^k)} in exact integer arithmetic."""
    m = 1 << k
    total = 0
    for j in range(n + 1):
        c_nm = math.comb(n, j)
        c_jm = math.comb(j, m)
        sgn = 1 if (c_jm % 2 == 0) else -1
        total += c_nm * sgn
    return total

def verify_lucas_mod2(max_k: int = 5, max_m: int = 128) -> None:
    for k in range(max_k + 1):
        p = 1 << k
        for m in range(max_m + 1):
            assert math.comb(m, p) % 2 == (m // p) % 2, f"Lucas mod-2 failed at k={k}, m={m}"

def verify_fourier_inversion(max_k: int = 5, max_m: int = 80) -> None:
    for k in range(1, max_k + 1):
        M = 1 << (k + 1)
        delta = math.pi / M
        half = 1 << (k - 1)
        for m in range(max_m + 1):
            lhs = sum(
                math.sin((2 * m + 1) * (2 * j + 1) * delta) / math.sin((2 * j + 1) * delta)
                for j in range(half)
            )
            sgn = 1 if (math.comb(m, 1 << k) % 2 == 0) else -1
            rhs = half * sgn
            assert abs(lhs - rhs) < 1e-10, f"Fourier failed at k={k}, m={m}: {lhs} != {rhs}"

def verify_trig_representation(max_k: int = 4, max_nu: int = 4) -> None:
    for k in range(1, max_k + 1):
        M = 1 << (k + 1)
        delta = math.pi / M
        half = 1 << (k - 1)
        for nu in range(max_nu + 1):
            sgn = (-1) ** nu
            for r in range(M - 1):
                n = nu * M + r
                exact = sgn * f2k_exact(k, n)
                trig = (2.0 ** (n + 1 - k)) * sum(
                    (math.cos((2 * j + 1) * delta) ** n)
                    * math.sin((r + 1) * (2 * j + 1) * delta)
                    / math.sin((2 * j + 1) * delta)
                    for j in range(half)
                )
                rel_err = abs(exact - trig) / max(1.0, abs(exact))
                assert rel_err < 1e-10, f"Trig rep failed at k={k}, n={n}: {exact} vs {trig}"

def verify_telescoping_and_abel(max_k: int = 6) -> None:
    for k in range(1, max_k + 1):
        M = 1 << (k + 1)
        delta = math.pi / M
        half = 1 << (k - 1)
        for r in range(1, M):
            for m in range(1, half + 1):
                s_tele = sum(math.sin(r * (2 * j + 1) * delta) for j in range(m))
                expected = (math.sin(m * r * delta) ** 2) / math.sin(r * delta)
                assert abs(s_tele - expected) < 1e-11
                assert s_tele >= -1e-12
                d_m = sum(
                    math.sin(r * (2 * j + 1) * delta) / math.sin((2 * j + 1) * delta)
                    for j in range(m)
                )
                assert d_m > 0.5, f"D_m <= 0.5 at k={k}, r={r}, m={m}: {d_m}"

def verify_conjecture_2(max_k: int = 4, max_nu: int = 5) -> None:
    total_intervals = 0
    total_terms = 0
    for k in range(1, max_k + 1):
        M = 1 << (k + 1)
        for nu in range(max_nu + 1):
            sgn = (-1) ** nu
            lo = nu * M
            hi = (nu + 1) * M - 2
            vals = [sgn * f2k_exact(k, n) for n in range(lo, hi + 1)]
            # 1. Strict positivity
            assert all(v > 0 for v in vals), f"Non-positive at k={k}, nu={nu}"
            # 2. Strict increase except final pair
            for idx in range(len(vals) - 2):
                assert vals[idx] < vals[idx + 1], f"Not strictly increasing at k={k}, nu={nu}, idx={idx}"
            # 3. Final two terms equal
            assert vals[-2] == vals[-1], f"Final two terms not equal at k={k}, nu={nu}"
            total_intervals += 1
            total_terms += len(vals)
    print(f"Conjecture 2 verified across {total_intervals} intervals ({total_terms} terms).")

def main() -> None:
    verify_lucas_mod2()
    print("PASS: Lucas mod-2 lemma (k=0..5, m=0..128)")
    verify_fourier_inversion()
    print("PASS: Discrete Fourier inversion (k=1..5, m=0..80)")
    verify_trig_representation()
    print("PASS: Exact trigonometric representation (k=1..4, nu=0..4)")
    verify_telescoping_and_abel()
    print("PASS: Telescoping sine sum & Abel partial sums D_m(r) > 0 (k=1..6)")
    verify_conjecture_2()
    print("ALL VERIFICATION CHECKS PASSED.")

if __name__ == "__main__":
    main()
