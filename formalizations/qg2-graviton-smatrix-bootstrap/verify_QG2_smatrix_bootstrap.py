#!/usr/bin/env python3
"""
Independent exact-integer checks for the scoped QG2 Lean formalization.
These finite tests are supplementary examples, not proofs of the universal
Lean theorems or a solution of Open Quantum Problem QG2.
"""


def test_theorem1_mandelstam_ring():
    for s in range(-5, 6):
        for t in range(-5, 6):
            u = -(s + t)
            sig2 = s * s + t * t + u * u
            sig3 = s * t * u
            assert sig2 == -2 * (s * t + t * u + u * s)
            assert s ** 3 + t ** 3 + u ** 3 == 3 * sig3
            assert 2 * (s ** 4 + t ** 4 + u ** 4) == sig2 * sig2
    print("[PASS] Theorem 1: crossing-symmetric Mandelstam identities")


def moment(rhos, xs, n):
    return sum(r * (x ** n) for r, x in zip(rhos, xs))


def test_theorem2_efthedron_moments():
    spectra = [
        ([3, 5], [1, 2], 2),
        ([1, 2, 4, 3], [1, 2, 3, 5], 5),
        ([7, 0, 2], [3, 4, 1], 4),
    ]
    for rhos, xs, upper in spectra:
        for n in range(0, 5):
            m0 = moment(rhos, xs, n)
            m1 = moment(rhos, xs, n + 1)
            m2 = moment(rhos, xs, n + 2)
            assert m0 >= 0
            assert m1 <= upper * m0
            assert m1 * m1 <= m0 * m2
    print("[PASS] Theorem 2: finite discrete moment inequalities")


def test_theorem3_partial_wave_unitarity():
    for radius in range(1, 8):
        for a in range(-2 * radius, 2 * radius + 1):
            for b in range(-radius, 3 * radius + 1):
                disk = (radius - b) ** 2 + a * a <= radius * radius
                optical = a * a + b * b <= 2 * radius * b
                assert disk == optical
                if disk:
                    assert 0 <= b <= 2 * radius
                    assert a * a <= radius * radius
    print("[PASS] Theorem 3: partial-wave unitarity disk")


def test_theorem4_certificates():
    s, t, u = 2, 3, -5
    assert s * s + t * t + u * u == 38
    assert s ** 3 + t ** 3 + u ** 3 == -90 == 3 * (s * t * u)
    assert 2 * (s ** 4 + t ** 4 + u ** 4) == 1444 == 38 * 38

    assert moment([3, 5], [1, 2], 0) == 8
    assert moment([3, 5], [1, 2], 1) == 13
    assert moment([3, 5], [1, 2], 2) == 23
    assert 13 * 13 == 169 <= 184 == 8 * 23
    assert 23 <= 2 * 13

    assert (5 - 2) ** 2 + 4 * 4 == 25 == 5 * 5
    assert 4 * 4 + 2 * 2 == 20 == 2 * 5 * 2
    assert 124000 + 3000 < 138949
    print("[PASS] Theorem 4: three finite certificates")


if __name__ == "__main__":
    test_theorem1_mandelstam_ring()
    test_theorem2_efthedron_moments()
    test_theorem3_partial_wave_unitarity()
    test_theorem4_certificates()
    print("ALL QG2 VERIFICATION CHECKS PASSED.")
