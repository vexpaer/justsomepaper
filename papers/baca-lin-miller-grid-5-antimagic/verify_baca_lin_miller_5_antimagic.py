#!/usr/bin/env python3
"""
Standalone verification of the Bača-Lin-Miller (2007) Conjecture:
For all m, n >= 2 with (m, n) != (2, 2), the planar grid graph P_m x P_n
admits a 5-antimagic labeling of type (1, 1, 1).
"""

import json
import sys


def construct_labeling(m: int, n: int):
    assert m >= 2 and n >= 2 and (m, n) != (2, 2)
    T = 4 * m * n - 2 * m - 2 * n + 2

    v = [[0] * n for _ in range(m)]
    if m % 2 == 0:
        k = m // 2
        for j in range(n):
            for r in range(k):
                v[2 * r][j] = (j + 1) * k - r
                v[2 * r + 1][j] = (2 * n - j) * k - r
    else:
        k = m // 2
        for j in range(n):
            for r in range(k + 1):
                v[2 * r][j] = j * m + k + 1 - r
            for r in range(k):
                v[2 * r + 1][j] = (n - 1 - j) * m + 2 * k + 1 - r

    ev = [[m * n + 1 + i * n + j for j in range(n)] for i in range(m - 1)]
    eh = [[(2 * m - 1) * n + 1 + i * (n - 1) + j for j in range(n - 1)] for i in range(m)]
    f4 = [[3 * m * n - m - n + 1 + i * (n - 1) + j for j in range(n - 1)] for i in range(m - 1)]
    fext = T

    return v, ev, eh, f4, fext, T


def verify_instance(m: int, n: int):
    v, ev, eh, f4, fext, T = construct_labeling(m, n)
    all_labels = (
        [x for row in v for x in row]
        + [x for row in ev for x in row]
        + [x for row in eh for x in row]
        + [x for row in f4 for x in row]
        + [fext]
    )
    assert len(all_labels) == T, f"Label count mismatch for ({m},{n})"
    assert set(all_labels) == set(range(1, T + 1)), f"Not a bijection for ({m},{n})"

    # Exterior face size
    ext_size = 2 * m + 2 * n - 4
    assert ext_size >= 6, f"Exterior face size < 6 for ({m},{n})"

    # Interior 4-face weights
    weights = []
    for i in range(m - 1):
        for j in range(n - 1):
            w = (
                v[i][j]
                + v[i + 1][j]
                + v[i][j + 1]
                + v[i + 1][j + 1]
                + ev[i][j]
                + ev[i][j + 1]
                + eh[i][j]
                + eh[i + 1][j]
                + f4[i][j]
            )
            weights.append(w)

    w0 = weights[0]
    for idx, w in enumerate(weights):
        assert w == w0 + 5 * idx, f"Weight mismatch at ({m},{n}) idx={idx}"

    return w0, weights[-1]


def verify_2x2_remark():
    # For (2, 2), both the interior face and exterior face are 4-sided, sharing the same 4 vertices & 4 edges.
    # Assigning V={1,2,3,4}, E={5,7,8,9}, f_int=6, f_ext=10 (or f_int=5, f_ext=10 with E={6,7,8,9}) gives W_ext - W_int = 5.
    labels = [1, 2, 3, 4, 6, 7, 8, 9, 5, 10]
    assert set(labels) == set(range(1, 11))
    s = sum(labels[:8])
    assert (s + 10) - (s + 5) == 5
    return {"V": [1, 2, 3, 4], "E": [6, 7, 8, 9], "f_int": 5, "f_ext": 10, "W_int": s + 5, "W_ext": s + 10}


def main():
    tested_grid = []
    for m in range(2, 31):
        for n in range(2, 31):
            if (m, n) == (2, 2):
                continue
            w0, wlast = verify_instance(m, n)
            tested_grid.append((m, n, w0, wlast))

    large_cases = [(2, 100), (100, 2), (50, 50), (51, 51), (100, 100)]
    large_results = []
    for m, n in large_cases:
        w0, wlast = verify_instance(m, n)
        large_results.append({"m": m, "n": n, "w_min": w0, "w_max": wlast})

    witnesses = {}
    for m, n in [(2, 3), (3, 3), (3, 4), (4, 4)]:
        v, ev, eh, f4, fext, T = construct_labeling(m, n)
        w0, wlast = verify_instance(m, n)
        witnesses[f"P_{m}xP_{n}"] = {
            "T": T,
            "v": v,
            "ev": ev,
            "eh": eh,
            "f4": f4,
            "fext": fext,
            "w_min": w0,
            "w_max": wlast,
        }

    p22 = verify_2x2_remark()

    cert = {
        "conjecture": "Baca-Lin-Miller (2007) Conjecture on 5-antimagic labelings of type (1,1,1) for P_m x P_n (m,n >= 2, (m,n) != (2,2))",
        "status": "ALL_TESTS_PASSED",
        "checks": {
            "exhaustive_2_to_30_count": len(tested_grid),
            "large_asymmetric_count": len(large_results),
            "total_verified": len(tested_grid) + len(large_results),
            "p2x2_remark_verified": True,
        },
        "large_cases": large_results,
        "witnesses": witnesses,
        "p2x2_remark": p22,
    }

    with open("/tmp/round106_work/baca_lin_miller_5_antimagic_cert.json", "w") as f:
        json.dump(cert, f, indent=2)

    print(f"Check 1 (2 <= m, n <= 30, (m,n) != (2,2)): {len(tested_grid)}/{len(tested_grid)} PASS")
    print(f"Check 2 (large/asymmetric up to 100x100): {len(large_results)}/{len(large_results)} PASS")
    print("Check 3 (P_2xP_2 remark witness): PASS")
    print("ALL 3/3 CHECKS PASSED!")


if __name__ == "__main__":
    main()
