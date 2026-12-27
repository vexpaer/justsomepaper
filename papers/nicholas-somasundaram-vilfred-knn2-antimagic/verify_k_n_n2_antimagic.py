#!/usr/bin/env python3
"""
Independent verification of the inductive bordering construction resolving
the Nicholas-Somasundaram-Vilfred (2004) / Baca et al. (2019, Conjecture 5.1.3)
(a, d)-antimagic labeling conjecture for K_{n, n+2} for all odd n >= 3.

Checks for every odd n = 2k + 1 (1 <= k <= 50, i.e., 3 <= n <= 101):
  1. The shifted matrix M'_n has entries forming a bijection onto {-H_k, ..., +H_k}
     where H_k = 2k^2 + 4k + 1 = (n(n+2) - 1) / 2.
  2. M'_n is centrosymmetric: M'_n[n-1-i][n+1-j] = -M'_n[i][j].
  3. The positive matrix M_n = M'_n + H_k + 1 is a bijection onto {1, ..., n(n+2)}.
  4. Column weights are a + j*(n+1) for 0 <= j < n+2, and row weights are
     a + (n+2+i)*(n+1) for 0 <= i < n, where a = (n+1)*(n^2 - 1) // 2.
"""

from typing import List


def half_h(k: int) -> int:
    return 2 * k * k + 4 * k + 1


def lift_s(s: int, u: int) -> int:
    return s + u if u >= 0 else -s + u


def t_u(k: int, j: int) -> int:
    if j == 0:
        return -(3 * k + 5) if k % 2 == 1 else (k + 2)
    if j == 2 * k + 4:
        return -(k + 2) if k % 2 == 1 else -(3 * k + 5)
    if j == k + 2:
        return 2 * k + 4
    if 1 <= j <= k + 1:
        return -(2 * k + 4 - j) if j % 2 == 1 else j
    if k + 3 <= j <= 2 * k + 3:
        jp = 2 * k + 4 - j
        return -jp if jp % 2 == 1 else (2 * k + 4 - jp)
    raise ValueError(f"Invalid j={j} for k={k}")


def l_pair_pos(k: int, i: int) -> bool:
    if k % 2 == 1:
        return i % 2 == 0
    return i >= 3 and i % 2 == 0


def l_u(k: int, i: int) -> int:
    if i == 0:
        return t_u(k, 0)
    if i == 2 * k + 2:
        return -t_u(k, 2 * k + 4)
    if i == k + 1:
        return 4 * k + 6
    if 1 <= i <= k:
        return (2 * k + 4 + i) if l_pair_pos(k, i) else -(4 * k + 6 - i)
    if k + 2 <= i <= 2 * k + 1:
        ip = 2 * k + 2 - i
        return (4 * k + 6 - ip) if l_pair_pos(k, ip) else -(2 * k + 4 + ip)
    raise ValueError(f"Invalid i={i} for k={k}")


def base_matrix_k1() -> List[List[int]]:
    return [
        [-7, -1, 2, -3, 5],
        [4, -6, 0, 6, -4],
        [-5, 3, -2, 1, 7],
    ]


def extend_matrix(k: int, m_prev: List[List[int]]) -> List[List[int]]:
    s = half_h(k)
    rows = 2 * k + 3
    cols = 2 * k + 5
    out = [[0] * cols for _ in range(rows)]
    for i in range(rows):
        for j in range(cols):
            if i == 0:
                out[i][j] = lift_s(s, t_u(k, j))
            elif i == 2 * k + 2:
                out[i][j] = -lift_s(s, t_u(k, 2 * k + 4 - j))
            elif j == 0:
                out[i][j] = lift_s(s, l_u(k, i))
            elif j == 2 * k + 4:
                out[i][j] = -lift_s(s, l_u(k, 2 * k + 2 - i))
            else:
                out[i][j] = m_prev[i - 1][j - 1]
    return out


def verify_instance(k: int, m_shifted: List[List[int]]) -> None:
    n = 2 * k + 1
    rows, cols = n, n + 2
    h = half_h(k)
    assert len(m_shifted) == rows
    assert all(len(r) == cols for r in m_shifted)
    assert 2 * h + 1 == rows * cols

    # 1. Bijection onto {-h, ..., h}
    flat_shifted = [val for row in m_shifted for val in row]
    assert sorted(flat_shifted) == list(range(-h, h + 1)), f"Shifted bijection failed at n={n}"

    # 2. Centrosymmetry
    for i in range(rows):
        for j in range(cols):
            assert m_shifted[rows - 1 - i][cols - 1 - j] == -m_shifted[i][j], (
                f"Centrosymmetry failed at n={n}, ({i},{j})"
            )

    # 3. Positive edge labeling onto {1, ..., n(n+2)}
    m_pos = [[val + h + 1 for val in row] for row in m_shifted]
    flat_pos = [val for row in m_pos for val in row]
    assert sorted(flat_pos) == list(range(1, rows * cols + 1)), f"Positive bijection failed at n={n}"

    # 4. Vertex weights form (a, d)-AP
    a = (n + 1) * (n * n - 1) // 2
    d = n + 1
    col_weights = [sum(m_pos[i][j] for i in range(rows)) for j in range(cols)]
    row_weights = [sum(m_pos[i][j] for j in range(cols)) for i in range(rows)]

    expected_cols = [a + j * d for j in range(cols)]
    expected_rows = [a + (cols + i) * d for i in range(rows)]
    assert col_weights == expected_cols, f"Col weights mismatch at n={n}"
    assert row_weights == expected_rows, f"Row weights mismatch at n={n}"

    all_weights = sorted(col_weights + row_weights)
    assert all_weights == [a + r * d for r in range(rows + cols)], f"AP mismatch at n={n}"


def main() -> None:
    max_k = 50  # n up to 101
    m = base_matrix_k1()
    for k in range(1, max_k + 1):
        verify_instance(k, m)
        if k < max_k:
            m = extend_matrix(k, m)
    print(f"ALL_PASS: verified K_{{n, n+2}} for all {max_k} odd n in [3, {2 * max_k + 1}].")


if __name__ == "__main__":
    main()
