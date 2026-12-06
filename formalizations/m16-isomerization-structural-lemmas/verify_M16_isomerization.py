#!/usr/bin/env python3
"""Exact-integer and randomized checks for the scoped M16 structural package.

These checks do not prove Born-Oppenheimer path compactness or solve official M16.
"""
import random
from fractions import Fraction


def dot3(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def sq3(u):
    return dot3(u, u)


def sub3(u, v):
    return tuple(u[i] - v[i] for i in range(3))


def add3(u, v):
    return tuple(u[i] + v[i] for i in range(3))


def scale3(s, u):
    return tuple(s * u[i] for i in range(3))


def w_dd(r, d1, d2):
    return sq3(r) * dot3(d1, d2) - 3 * dot3(d1, r) * dot3(d2, r)


def path_peak(energy, path):
    if not path:
        return 0
    peak = energy(path[0])
    for point in path[1:]:
        peak = max(peak, energy(point))
    return peak


def verify_theorem1_com():
    rng = random.Random(20261205)
    for _ in range(100):
        count = rng.randint(2, 6)
        charges = [rng.randint(1, 10) for _ in range(count)]
        positions = [
            (rng.randint(-8, 8), rng.randint(-8, 8), rng.randint(-8, 8))
            for _ in range(count)
        ]
        shift = (rng.randint(-10, 10), rng.randint(-10, 10), rng.randint(-10, 10))
        for j in range(count):
            for k in range(count):
                shifted = sub3(add3(positions[j], shift), add3(positions[k], shift))
                assert sq3(shifted) == sq3(sub3(positions[j], positions[k]))

        total = sum(charges)
        center_num = tuple(
            sum(charges[j] * positions[j][axis] for j in range(count))
            for axis in range(3)
        )
        centered = [
            sub3(scale3(total, positions[j]), center_num)
            for j in range(count)
        ]
        for axis in range(3):
            assert sum(charges[j] * centered[j][axis] for j in range(count)) == 0

        lhs = 2 * sum(charges[j] * sq3(centered[j]) for j in range(count))
        rhs = total * sum(
            charges[j] * charges[k] * sq3(sub3(positions[j], positions[k]))
            for j in range(count) for k in range(count)
        )
        assert lhs == rhs
        diameter_sq = max(
            sq3(sub3(positions[j], positions[k]))
            for j in range(count) for k in range(count)
        )
        assert lhs <= total**3 * diameter_sq

    print("[PASS] Theorem 1: translation invariance, 3D centering, Lagrange identity, diameter bound.")


def verify_theorem2_dipole():
    rng = random.Random(20261206)
    axes = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    for _ in range(150):
        d1 = tuple(rng.randint(-7, 7) for _ in range(3))
        d2 = tuple(rng.randint(-7, 7) for _ in range(3))
        r = tuple(rng.randint(-7, 7) for _ in range(3))
        scale = rng.randint(-5, 5)
        assert sum(w_dd(axis, d1, d2) for axis in axes) == 0
        assert w_dd(scale3(-1, r), d1, d2) == w_dd(r, d1, d2)
        assert w_dd(scale3(scale, r), d1, d2) == scale**2 * w_dd(r, d1, d2)
        assert w_dd(d1, d1, d1) == -2 * sq3(d1) ** 2
        if d1 != (0, 0, 0):
            assert w_dd(d1, d1, d1) < 0

    r, d = (1, 0, 0), (0, 1, 0)
    assert dot3(d, r) == 0
    assert w_dd(r, d, d) == sq3(r) * sq3(d) > 0
    print("[PASS] Theorem 2: orthonormal-axis trace identity, scaling, evenness, attraction and repulsion.")


def verify_theorem3_path():
    values = {0: -10, 1: -7, 2: -4, 3: -7, 4: -9}
    threshold = -2
    path = [0, 1, 2, 3, 4]
    peak = path_peak(values.__getitem__, path)
    assert peak == -4
    assert peak >= max(values[path[0]], values[path[-1]])
    assert peak < threshold
    assert all(values[x] < threshold for x in path)

    inside = set(path)
    energy = lambda x: values[x] if x in inside else threshold + 1
    assert all(energy(x) >= threshold for x in range(-20, 21) if x not in inside)
    assert all(x in inside for x in path if energy(x) < threshold)
    print("[PASS] Theorem 3: discrete endpoint bound and conditional confinement example.")


def verify_theorem4_certificates():
    charges = [1, 6, 7]
    positions = [(0, 0, 0), (2, 0, 0), (5, 0, 0)]
    total = sum(charges)
    center_num = tuple(
        sum(charges[j] * positions[j][axis] for j in range(3))
        for axis in range(3)
    )
    assert total == 14 and center_num == (47, 0, 0)
    assert Fraction(center_num[0], total) == Fraction(47, 14)

    centered = [
        sub3(scale3(total, positions[j]), center_num)
        for j in range(3)
    ]
    assert sum(charges[j] * centered[j][0] for j in range(3)) == 0
    lhs = 2 * sum(charges[j] * sq3(centered[j]) for j in range(3))
    rhs = total * sum(
        charges[j] * charges[k] * sq3(sub3(positions[j], positions[k]))
        for j in range(3) for k in range(3)
    )
    assert lhs == rhs == 16156

    d1, d2 = (2, -1, 3), (1, 4, -2)
    assert sum(w_dd(axis, d1, d2) for axis in [(1, 0, 0), (0, 1, 0), (0, 0, 1)]) == 0
    assert w_dd(d1, d1, d1) == -392
    path_values = {0: -10, 1: -7, 2: -4, 3: -7, 4: -9}
    assert path_peak(path_values.__getitem__, [0, 1, 2, 3, 4]) == -4 < -2
    print("[PASS] Theorem 4: HCN numerator/Lagrange, dipole, and finite path certificates.")


if __name__ == "__main__":
    verify_theorem1_com()
    verify_theorem2_dipole()
    verify_theorem3_path()
    verify_theorem4_certificates()
    print("ALL M16 STRUCTURAL-PACKAGE CHECKS PASSED.")
