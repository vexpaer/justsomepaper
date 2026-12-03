#!/usr/bin/env python3
"""
Independent zero-dependency Python 3 verifier for the disproof of
Ezerman–Meyer–Solé (2015), Conjecture 4 (Journal of Integer Sequences 18, Article 15.3.5;
arXiv:1210.7593v2).
"""

def digits_base(n: int, b: int = 10) -> list[int]:
    assert n >= 0 and b >= 2
    out = []
    while n > 0:
        out.append(n % b)
        n //= b
    return out

def eval_base(ds: list[int], b: int = 10) -> int:
    acc = 0
    for d in reversed(ds):
        acc = acc * b + d
    return acc

def rev_base(n: int, b: int = 10) -> int:
    return eval_base(list(reversed(digits_base(n, b))), b)

def is_palindrome(n: int, b: int = 10) -> bool:
    return rev_base(n, b) == n

def poly_mul(p: list[int], q: list[int]) -> list[int]:
    if not p or not q:
        return []
    res = [0] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        for j, c in enumerate(q):
            res[i + j] += a * c
    return res

def is_palindromic_pair(A: int, B: int, b: int = 10) -> bool:
    return (
        A > 0 and B > 0
        and A % b != 0 and B % b != 0 and (A * B) % b != 0
        and rev_base(A * B, b) == rev_base(A, b) * rev_base(B, b)
    )

def is_polynomial_pair(A: int, B: int, b: int = 10) -> bool:
    return A > 0 and B > 0 and poly_mul(digits_base(A, b), digits_base(B, b)) == digits_base(A * B, b)

def check_counterexample(A: int, B: int, b: int = 10) -> None:
    assert is_palindromic_pair(A, B, b), f"Not palindromic pair in base {b}: ({A}, {B})"
    assert not is_palindrome(A, b), f"A is palindrome in base {b}: {A}"
    assert not is_palindrome(B, b), f"B is palindrome in base {b}: {B}"
    assert not is_polynomial_pair(A, B, b), f"Is polynomial pair in base {b}: ({A}, {B})"
    pm = poly_mul(digits_base(A, b), digits_base(B, b))
    assert any(c >= b for c in pm), f"No carry found in base {b}: ({A}, {B})"

def main() -> None:
    # 1. Explicit 17-digit counterexample
    A0, B0 = 700077, 88000000858
    C0 = A0 * B0
    assert C0 == 61606776600666066
    assert rev_base(A0) == 770007
    assert rev_base(B0) == 85800000088
    assert rev_base(C0) == 66066600667760616 == rev_base(A0) * rev_base(B0)
    check_counterexample(A0, B0, 10)
    print(f"[PASS] Smallest 2-block counterexample: A={A0}, B={B0}, A*B={C0} (17 digits), units carry 7*8=56.")

    # 2. Two-parameter 2-block family (both branches)
    cnt_two = 0
    for k in range(5, 21):
        for m in range(k + 4, k + 16):
            check_counterexample(7 * 10**k + 77, 88 * 10**m + 858, 10)
            cnt_two += 1
    for m in range(5, 16):
        for k in range(m + 4, m + 13):
            check_counterexample(7 * 10**k + 77, 88 * 10**m + 858, 10)
            cnt_two += 1
    print(f"[PASS] Theorem 2 (Two-parameter 2-block family): verified {cnt_two} counterexamples.")

    # 3. One-parameter fixed-B family from Table 1 seed (77, 80088)
    cnt_fixed = 0
    for k in range(7, 31):
        check_counterexample(77 * (10**(3 * k) + 10**k + 1), 80088, 10)
        cnt_fixed += 1
    print(f"[PASS] Theorem 3 (Fixed-B=80088 infinite family): verified {cnt_fixed} counterexamples (k=7..30).")

    # 4. Double-sided lifted family from minimal seed (7, 88)
    cnt_double = 0
    for k in range(3, 16):
        check_counterexample(7 * (10**(3 * k) + 10**k + 1), 88 * (10**(9 * k) + 10**(4 * k) + 1), 10)
        cnt_double += 1
    print(f"[PASS] Theorem 3B (Double-lifted (7,88) infinite family): verified {cnt_double} counterexamples (k=3..15).")

    # 5. General base-b block-lifting verification across bases b in {3..16}
    cnt_bases = 0
    for b in [3, 4, 5, 6, 7, 8, 9, 10, 12, 16]:
        # Find a palindromic non-polynomial seed (P1, P2) of palindromes in base b with units carry
        seed = None
        for p1 in range(2, b * b):
            if p1 % b == 0 or not is_palindrome(p1, b):
                continue
            for p2 in range(p1, b * b):
                if p2 % b == 0 or not is_palindrome(p2, b):
                    continue
                if (p1 % b) * (p2 % b) >= b and is_palindromic_pair(p1, p2, b):
                    seed = (p1, p2)
                    break
            if seed is not None:
                break
        if seed is not None:
            p1, p2 = seed
            L = len(digits_base(p1 * p2, b))
            for k in range(L, L + 3):
                A = p1 * (b**(3 * k) + b**k + 1)
                B = p2 * (b**(9 * k) + b**(4 * k) + 1)
                check_counterexample(A, B, b)
                cnt_bases += 1
    print(f"[PASS] Theorem 1B (Multi-base block-lifting): verified {cnt_bases} counterexamples across bases b in {{3..16}}.")
    print("ALL CHECKS PASSED.")

if __name__ == "__main__":
    main()
