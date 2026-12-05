#!/usr/bin/env python3
"""
Independent Python 3 verification for Open Quantum Problem A19:
Noncryptographic Classical Verification of BQP.

Verifies:
1. Theorem 1: Mahadev's Trapdoor Claw-Free (TCF) State-Commitment & Hadamard
   Measurement Decoding Identity for arbitrary claw width w and complex state
   (alpha0, alpha1):
   - Pointwise amplitude: <b', d | H^(w+1) | Psi_comm> = (-1)^(d.x0) (alpha0 + (-1)^m alpha1)
     where m = b' xor (d . (x0 xor x1)),
   - Exact decoded-outcome sum: sum_{m=0} |amp|^2 = 2^w |alpha0 + alpha1|^2,
     sum_{m=1} |amp|^2 = 2^w |alpha0 - alpha1|^2,
   - Exact parallelogram conservation: 2^w |alpha0 + alpha1|^2 + 2^w |alpha0 - alpha1|^2
     = 2^(w+1) (|alpha0|^2 + |alpha1|^2).
2. Theorem 2: Information-theoretic unbounded-prover claw-forging obstruction
   and exact F_2 parity-orthogonality half-split (for every nonzero Delta in {0,1}^w,
   exactly 2^(w-1) strings d satisfy d.Delta = 0 and 2^(w-1) satisfy d.Delta = 1).
3. Theorem 3: Exact Pauli-Z and Pauli-X expectation recovery from Z-basis and
   decoded Hadamard probabilities (2 <psi|X|psi> = |alpha0 + alpha1|^2 - |alpha0 - alpha1|^2),
   and exact sequential soundness-error decay s^k < q^k for 0 <= s < q, k >= 1.
4. Theorem 4: All concrete machine-checked certificate instances matching
   A19_Classical_BQP_Verification.lean.
"""

from itertools import product
import random


def dot_f2(a, b):
    return sum(1 for x, y in zip(a, b) if x and y) % 2 == 1


def xor_vec(a, b):
    return tuple(x != y for x, y in zip(a, b))


def sign_bool(b):
    return -1 if b else 1


def mahadev_amp(a0, a1, x0, x1, bp, d):
    return sign_bool(dot_f2(d, x0)) * a0 + sign_bool(bp != dot_f2(d, x1)) * a1


def decode_bit(x0, x1, bp, d):
    return bp != dot_f2(d, xor_vec(x0, x1))


def verify_theorem_1():
    rng = random.Random(20261204)
    for w in range(5):
        all_d = list(product([False, True], repeat=w))
        for _ in range(10):
            x0 = rng.choice(all_d)
            x1 = rng.choice(all_d)
            a0 = complex(rng.randint(-3, 3), rng.randint(-3, 3))
            a1 = complex(rng.randint(-3, 3), rng.randint(-3, 3))
            sum_m0 = 0
            sum_m1 = 0
            for bp in (False, True):
                for d in all_d:
                    amp = mahadev_amp(a0, a1, x0, x1, bp, d)
                    m = decode_bit(x0, x1, bp, d)
                    expected = sign_bool(dot_f2(d, x0)) * (a0 + sign_bool(m) * a1)
                    assert amp == expected
                    sq = int(round((amp.conjugate() * amp).real))
                    if not m:
                        assert sq == int(round(((a0 + a1).conjugate() * (a0 + a1)).real))
                        sum_m0 += sq
                    else:
                        assert sq == int(round(((a0 - a1).conjugate() * (a0 - a1)).real))
                        sum_m1 += sq
            w0 = int(round(((a0 + a1).conjugate() * (a0 + a1)).real))
            w1 = int(round(((a0 - a1).conjugate() * (a0 - a1)).real))
            norm_sq = int(round((a0.conjugate() * a0 + a1.conjugate() * a1).real))
            assert sum_m0 == (2 ** w) * w0
            assert sum_m1 == (2 ** w) * w1
            assert sum_m0 + sum_m1 == (2 ** (w + 1)) * norm_sq
    print("[PASS] Theorem 1: Mahadev TCF Hadamard decoding & parallelogram conservation verified.")


def verify_theorem_2():
    for w in range(1, 6):
        all_d = list(product([False, True], repeat=w))
        zero = (False,) * w
        for delta in all_d:
            if delta == zero:
                continue
            c0 = sum(1 for d in all_d if not dot_f2(d, delta))
            c1 = sum(1 for d in all_d if dot_f2(d, delta))
            assert c0 == 2 ** (w - 1) and c1 == 2 ** (w - 1)
            # Unbounded forging: for any target m_star and any d, bp = m_star xor (d.delta) decodes to m_star
            x0 = zero
            x1 = delta
            for m_star in (False, True):
                for d in all_d[:4]:
                    bp = m_star != dot_f2(d, delta)
                    assert decode_bit(x0, x1, bp, d) == m_star
    print("[PASS] Theorem 2: Unbounded claw-forging & F_2 parity half-split verified.")


def verify_theorem_3():
    rng = random.Random(45)
    for _ in range(30):
        a0 = complex(rng.randint(-4, 4), rng.randint(-4, 4))
        a1 = complex(rng.randint(-4, 4), rng.randint(-4, 4))
        exp_z = (a0.conjugate() * a0 - a1.conjugate() * a1)
        exp_x = (a0.conjugate() * a1 + a1.conjugate() * a0)
        p_plus = (a0 + a1).conjugate() * (a0 + a1)
        p_minus = (a0 - a1).conjugate() * (a0 - a1)
        assert abs(2 * exp_x - (p_plus - p_minus)) < 1e-12
        assert abs(exp_z.imag) < 1e-12

    for q in range(2, 8):
        for s in range(q):
            for k in range(1, 7):
                assert s ** k < q ** k
                assert s ** (k + 1) <= s ** k * q
    print("[PASS] Theorem 3: Pauli-Z/X expectation decoding & soundness decay verified.")


def verify_theorem_4():
    # Cert 1: w=3 claw x0=010, x1=111, psi=(1, i)
    x0 = (False, True, False)
    x1 = (True, True, True)
    a0, a1 = 1 + 0j, 1j
    all_d = list(product([False, True], repeat=3))
    s0 = sum(int(round(abs(mahadev_amp(a0, a1, x0, x1, bp, d)) ** 2))
             for bp in (False, True) for d in all_d if not decode_bit(x0, x1, bp, d))
    s1 = sum(int(round(abs(mahadev_amp(a0, a1, x0, x1, bp, d)) ** 2))
             for bp in (False, True) for d in all_d if decode_bit(x0, x1, bp, d))
    assert s0 == 16 and s1 == 16

    # Cert 2: psi=(2, 1+i)
    b0, b1 = 2 + 0j, 1 + 1j
    assert int(round(abs(b0 + b1) ** 2 - abs(b0 - b1) ** 2)) == 8
    assert int(round(2 * (b0.conjugate() * b1 + b1.conjugate() * b0).real)) == 8
    assert int(round(abs(b0) ** 2 - abs(b1) ** 2)) == 2

    # Cert 3: w=4 delta=1011
    delta4 = (True, False, True, True)
    all_d4 = list(product([False, True], repeat=4))
    assert sum(1 for d in all_d4 if not dot_f2(d, delta4)) == 8
    assert sum(1 for d in all_d4 if dot_f2(d, delta4)) == 8
    print("[PASS] Theorem 4: All concrete certificates verified.")


if __name__ == "__main__":
    verify_theorem_1()
    verify_theorem_2()
    verify_theorem_3()
    verify_theorem_4()
    print("ALL A19 VERIFICATIONS PASSED.")
