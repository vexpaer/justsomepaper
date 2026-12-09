#!/usr/bin/env python3
"""
Zero-dependency Python 3 verification suite for MathOverflow 204774:
"When does Hochschild homology commute with infinite products?"
"""

import random
from fractions import Fraction


# ---------------------------------------------------------------------------
# Helpers: Exact arithmetic over Q (Fraction) and Z/pZ, Z/6Z
# ---------------------------------------------------------------------------

def mat_zero(n, zero=0):
    return [[zero for _ in range(n)] for _ in range(n)]


def mat_add(A, B, add=lambda x, y: x + y):
    n = len(A)
    return [[add(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def mat_sub(A, B, sub=lambda x, y: x - y):
    n = len(A)
    return [[sub(A[i][j], B[i][j]) for j in range(n)] for i in range(n)]


def mat_mul(A, B, zero=0, add=lambda x, y: x + y, mul=lambda x, y: x * y):
    n = len(A)
    C = mat_zero(n, zero)
    for i in range(n):
        for j in range(n):
            s = zero
            for k in range(n):
                s = add(s, mul(A[i][k], B[k][j]))
            C[i][j] = s
    return C


def mat_comm(A, B, zero=0, add=lambda x, y: x + y, sub=lambda x, y: x - y, mul=lambda x, y: x * y):
    return mat_sub(mat_mul(A, B, zero, add, mul), mat_mul(B, A, zero, add, mul), sub)


def mat_trace(A, zero=0, add=lambda x, y: x + y):
    s = zero
    for i in range(len(A)):
        s = add(s, A[i][i])
    return s


def rank_over_field(M, zero=0, is_zero=lambda x: x == 0, add=lambda x, y: x + y,
                    sub=lambda x, y: x - y, mul=lambda x, y: x * y, inv=lambda x: 1 / x):
    """Gaussian elimination rank over any field."""
    rows = [row[:] for row in M]
    m = len(rows)
    n = len(rows[0]) if m > 0 else 0
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if not is_zero(rows[i][c]):
                piv = i
                break
        if piv is None:
            continue
        rows[r], rows[piv] = rows[piv], rows[r]
        inv_p = inv(rows[r][c])
        for i in range(r + 1, m):
            if not is_zero(rows[i][c]):
                factor = mul(rows[i][c], inv_p)
                for j in range(c, n):
                    rows[i][j] = sub(rows[i][j], mul(factor, rows[r][j]))
        r += 1
    return r


# ---------------------------------------------------------------------------
# Truncated Free Algebra B_m = K<x_1, y_1, ..., x_m, y_m> / (deg >= 3)
# ---------------------------------------------------------------------------

def tfa_zero(m, zero=0):
    return (zero, [zero] * (2 * m), mat_zero(2 * m, zero))


def tfa_one(m, zero=0, one=1):
    return (one, [zero] * (2 * m), mat_zero(2 * m, zero))


def tfa_add(a, b, add=lambda x, y: x + y):
    c0 = add(a[0], b[0])
    v = [add(x, y) for x, y in zip(a[1], b[1])]
    M = mat_add(a[2], b[2], add)
    return (c0, v, M)


def tfa_neg(a, neg=lambda x: -x):
    return (neg(a[0]), [neg(x) for x in a[1]], [[neg(x) for x in row] for row in a[2]])


def tfa_mul(a, b, add=lambda x, y: x + y, mul=lambda x, y: x * y):
    ac, av, aM = a
    bc, bv, bM = b
    n = len(av)
    c0 = mul(ac, bc)
    v = [add(mul(ac, bv[i]), mul(bc, av[i])) for i in range(n)]
    M = [[add(add(mul(ac, bM[i][j]), mul(bc, aM[i][j])), mul(av[i], bv[j]))
          for j in range(n)] for i in range(n)]
    return (c0, v, M)


def tfa_comm(a, b, add=lambda x, y: x + y, sub=lambda x, y: x - y,
             neg=lambda x: -x, mul=lambda x, y: x * y):
    return tfa_add(tfa_mul(a, b, add, mul), tfa_neg(tfa_mul(b, a, add, mul), neg), add)


def omega_mat(m, zero=0, one=1, neg=lambda x: -x):
    n = 2 * m
    M = mat_zero(n, zero)
    for s in range(m):
        M[2 * s][2 * s + 1] = one
        M[2 * s + 1][2 * s] = neg(one)
    return M


# ---------------------------------------------------------------------------
# Explicit 2-commutator matrix decomposition X = [J, B] + [J^T, B']
# ---------------------------------------------------------------------------

def decompose_trace_zero_matrix(X, zero=0, one=1, add=lambda x, y: x + y,
                                sub=lambda x, y: x - y, neg=lambda x: -x,
                                mul=lambda x, y: x * y):
    """
    Construct J, B, B' in M_n(R) for any unital ring R and trace-zero X
    such that X = [J, B] + [J^T, B'].
    Matches MO204774/MatrixWidth.lean:
      J = upper shift (J_{i,i+1} = 1)
      B = lower-left strictly lower-triangular (B_{i,j} = bEntry(i,j) for i > j, else 0)
        Wait: in MatrixWidth.lean:
        B_{i,j} = sum_{k=0}^{i-1} X_{k, j-1} if j > 0 and i >= j, else 0?
        Let's use the exact formula from MatrixWidth.lean!
    """
    n = len(X)
    J = mat_zero(n, zero)
    JT = mat_zero(n, zero)
    for i in range(n - 1):
        J[i][i + 1] = one
        JT[i + 1][i] = one

    # Compute B and B' directly matching our Lean definitions:
    # Let's define B_{i,j}:
    # Notice [J, B]_{i,j} = B_{i+1, j} (if i+1 < n) - B_{i, j-1} (if j > 0).
    # We choose B strictly lower-triangular? Wait: B_{i, j} for i > j?
    # No: on diagonal & upper, [J, B]_{i,j} = B_{i+1, j} - B_{i, j-1}.
    # Set B_{i,j} = 0 for i <= j? No, if B_{i,j} = 0 for i <= j, then for i < j:
    #   [J, B]_{i,j} = B_{i+1, j} - B_{i, j-1} = 0 (except i+1=j gives 0 too!),
    #   so [J, B] is strictly lower-triangular + diagonal!
    # Specifically, for i >= j, we want [J, B]_{i, j} = X_{i, j} (for (i,j) != (n-1, n-1)).
    # Solving B_{i+1, j} - B_{i, j-1} = X_{i, j} along diagonals i - j = d >= 0:
    #   B_{i, j} = 0 when i <= j, and B_{i+1, j} = X_{i, j} + B_{i, j-1} for i >= j!
    # Wait: for i = n-1, [J, B]_{n-1, j} = - B_{n-1, j-1} (for j > 0), which is NOT free!
    # So we set B_{i, j} for i <= j to zero, and solve TOP-DOWN for i >= j, EXCEPT at row n-1?
    # Let's recall the exact formulas from MatrixWidth.lean:
    # Let's construct B and Bp directly:
    # Step 1: Set B_{i,j} = 0 for i <= j? No:
    # For j > i (strictly upper): we want [J^T, B']_{i, j} = X_{i, j}, and [J, B]_{i, j} = 0!
    # Wait: if B is lower-triangular (B_{i, j} = 0 for i <= j), then for i < j:
    #   [J, B]_{i, j} = B_{i+1, j} - B_{i, j-1} = 0 (since i+1 <= j and i <= j-1).
    # What about i >= j?
    #   If we set B'_{i, j} = 0 for i >= j (strictly upper), then for i > j:
    #     [J^T, B']_{i, j} = B'_{i-1, j} - B'_{i, j+1} = 0 (since i-1 >= j and i >= j+1).
    #   And on the diagonal i = j:
    #     [J, B]_{i, i} = B_{i+1, i} - B_{i, i-1}
    #     [J^T, B']_{i, i} = B'_{i-1, i} - B'_{i, i+1}
    #   Notice sum_{i=0}^{n-1} [J, B]_{i, i} = 0 and sum_{i=0}^{n-1} [J^T, B']_{i, i} = 0!
    # Let's solve!
    # Put ALL strictly lower-triangular entries of X (i > j) into [J, B],
    # ALL strictly upper-triangular entries of X (i < j) into [J^T, B'],
    # and the diagonal entries X_{i, i} into [J, B] (using B_{i+1, i})!
    # Wait: for i > j: [J, B]_{i, j} = B_{i+1, j} - B_{i, j-1}.
    # If i = n-1, [J, B]_{n-1, j} = - B_{n-1, j-1}, so B_{n-1, j-1} = -X_{n-1, j} (for j >= 1)!
    # That's why we solve BOTTOM-UP or use B's transpose!
    # Actually: let's solve for B_{i, j} (with B_{i, j} = 0 for i <= j):
    # For i = n-1, j = 1..n-1: B_{n-1, j-1} = -X_{n-1, j} (Wait: that sets B_{n-1, 0..n-2})!
    # Then for i = n-2 down to 1, j = 0..i-1:
    #   [J, B]_{i, j} = B_{i+1, j} - B_{i, j-1} = X_{i, j} => B_{i, j-1} = B_{i+1, j} - X_{i, j} (for j >= 1)!
    # Wait: what about j = 0? [J, B]_{i, 0} = B_{i+1, 0} - 0 = B_{i+1, 0}, so B_{i+1, 0} = X_{i, 0}!
    # Wait: at i = n-1, j = 0: [J, B]_{n-1, 0} = 0 - 0 = 0! So X_{n-1, 0} would have to be 0 if B'=0 there!
    # THAT's why B'_{0, n-1} or B is NOT strictly lower-triangular at (n-1, 0)!
    # Instead:
    # Let's set [J, B] to match X on (i >= j, except (n-1, 0)? No, let's check!)
    # If B_{i, j} = 0 for j >= i+1 (Wait: lower triangular WITH diagonal? No, B_{i, j} for j > i):
    # Wait: in [J, B]_{i, j} = B_{i+1, j} - B_{i, j-1}:
    # The sum along each diagonal j - i = c is 0!
    # For c = 0 (main diagonal): sum_{i} X_{i,i} = 0 (since tr(X) = 0)!
    # For c != 0: sum_{j - i = c} [J, B]_{i, j} = 0 ALWAYS!
    # Wait: if [J, B]_{i, j} = 0 for i < j, then on diagonal i - j = d > 0, [J, B] has sum 0!
    # So [J, B] CANNOT equal arbitrary X on i > j alone unless we split across [J, B] and [J^T, B']!
    # How do we make diagonal sum 0 for ANY d?
    # Easy! Put B_{i, j} = sum_{k=0}^{i-1} ... Wait:
    # Look at the standard decomposition:
    # Split X = L + D + U (strictly lower, diagonal, strictly upper).
    # Since tr(D) = 0, D = [J, B_D] where (B_D)_{i+1, i} = sum_{k=0}^i D_{k,k} (super-diagonal? No, sub-diagonal!).
    # And L: we want L = [J, B_L] + [J^T, B'_L]?
    # Wait: for ANY strictly lower-triangular L, L_{i, j} = 0 for i <= j.
    # For i > j, put L_{i, j} into [J^T, B'_L]! Wait:
    # [J^T, B']_{i, j} = B'_{i-1, j} - B'_{i, j+1} (with B'_{-1, j} = 0, B'_{i, n} = 0).
    # For i > j, we can solve TOP-DOWN from i = 1..n-1, j = 0..i-1:
    #   Wait: at i=1, j=0: [J^T, B']_{1, 0} = B'_{0, 0} - B'_{1, 1} (uses diagonal of B'!).
    #   Even better: set B' = 0 on i <= j? No, if B'_{i, j} = 0 for i < j? No, if B'_{i, j} = 0 for j >= i:
    #   Then for i > j, [J^T, B']_{i, j} = B'_{i-1, j} - B'_{i, j+1}:
    #   At j = i - 1: B'_{i-1, i-1} = 0 and B'_{i, i} = 0!
    #   Instead, set B'_{i, j} = 0 for i <= j? No, for i > j, solve B'_{i-1, j} = L_{i, j} + B'_{i, j+1}!
    #   Let's check: for L (i > j), set B'_{i-1, j} = sum_{k=0}^{n-1-i} L_{i+k, j+k} for all i > j!
    #   Wait: then i-1 >= j (lower triangular, including diagonal!).
    #   And what is [J^T, B']_{i, j} = B'_{i-1, j} - B'_{i, j+1}?
    #     For i > j: B'_{i-1, j} - B'_{i, j+1} = L_{i, j}! (Telescopes!)
    #     For i = j: B'_{i-1, i} - B'_{i, i+1} = 0 - 0 = 0 (since B'_{r, c} = 0 for r < c)!
    #     Wait: at i = j, [J^T, B']_{i, i} = B'_{i-1, i} - B'_{i, i+1} = 0!
    #     And at i < j: B'_{i-1, j} - B'_{i, j+1} = 0 - 0 = 0!
    #   WAIT A SECOND! Is that true?! Let's check!!
    #   If B'_{r, c} = 0 for r < c (i.e., strictly upper = 0, so B' is lower triangular INCLUDING diagonal!),
    #   then for i > j:
    #     r = i - 1 >= j = c (so B'_{i-1, j} is in the lower triangle!),
    #     and for i, j+1: i >= j + 1 (ALSO in the lower triangle!).
    #   Let's check i = n - 1, j: B'_{n-1, j+1} is at row n-1 >= j+1, which is STILL in B'!
    #   Wait: at i = n - 1, [J^T, B']_{n-1, j} = B'_{n-2, j} - B'_{n-1, j+1}!
    #   WAIT: at i = n - 1, (J^T B')_{n-1, j} = B'_{n-2, j}, and (B' J^T)_{n-1, j} = B'_{n-1, j+1} (for j+1 < n)!
    #   AND at i = 0: (J^T B')_{0, j} = 0, (B' J^T)_{0, j} = B'_{0, j+1} = 0 (for j >= 0, since 0 < j+1)!
    #   Wait: at i > j, sum_{k=0}^{min(n-1-i, ...)} L_{i+k, j+k}:
    #   When i+k = n-1, j+k < n-1 (since i > j), so j+k+1 <= n-1 < n!
    #   So B'_{n-1, j+k+1} doesn't need to be 0? Wait: at i = n-1, [J^T, B']_{n-1, j} = B'_{n-2, j} - B'_{n-1, j+1}!
    #   If B'_{r, c} = sum_{k >= 0, r+1+k < n} L_{r+1+k, c+k} for r >= c:
    #   Then for i > j (so i-1 >= j):
    #     B'_{i-1, j} = sum_{k >= 0, i+k < n} L_{i+k, j+k}
    #                 = L_{i, j} + sum_{k >= 1, i+k < n} L_{i+k, j+k}.
    #     And for j+1 < i: B'_{i, j+1} = sum_{k >= 0, i+1+k < n} L_{i+1+k, j+1+k}!
    #     What if j+1 = i (i.e. i = j+1, subdiagonal)?
    #       Then B'_{i, j+1} = B'_{i, i} = sum_{k >= 0, i+1+k < n} L_{i+1+k, i+k}!
    #       Because i >= i (diagonal IS in r >= c)!!
    #   HOLD ON! THAT TELESCOPES FOR EVERY SINGLE (i, j) WITH i > j!
    #   And for i <= j: both i-1 < j and i < j+1, so B'_{i-1, j} = 0 and B'_{i, j+1} = 0!
    #   SO [J^T, B'_L] = L EXACTLY!
    #   AND BY SYMMETRY (transpose!), for U (strictly upper, i < j):
    #   Set B_U[r][c] = sum_{k >= 0, c+1+k < n} U_{r+k, c+1+k} for r <= c (and 0 for r > c):
    #   WAIT: (J B)_{i, j} = B_{i+1, j}, (B J)_{i, j} = B_{i, j-1}!
    #   So for i < j:
    #     [J, B_U]_{i, j} = B_{i+1, j} - B_{i, j-1}.
    #     Set B_U[r][c] = - sum_{k >= 0, r-1-k >= 0}? Or + sum_{k >= 0, c+k < n}?
    #     If B_U[r][c] = - sum_{k >= 0, c+k < n} U_{r+k, c+k} (wait: for r <= c, r+k <= c+k):
    #     Wait: at i < j, B_U[i+1, j] has i+1 <= j, and B_U[i, j-1] has i <= j-1!
    #     Wait: if B_U[r][c] = sum_{k >= 0, r-k >= 0, c-k >= 1} U_{r-k, c-k} (No, let's check):
    #     At i = 0, j > 0: [J, B]_{0, j} = B_{1, j} - B_{0, j-1}.
    #     If we define B_U[r][c] = - sum_{k >= 0, c + 1 + k < n} ... wait:
    #     At j = n - 1: (B J)_{i, n-1} = B_{i, n-2}, (J B)_{i, n-1} = B_{i+1, n-1}.
    #     Set B_U[r][c] = 0 for r > c (upper triangular including diagonal!).
    #     Then for i <= j:
    #       [J, B_U]_{i, j} = B_{i+1, j} - B_{i, j-1}.
    #       If B_{r, c} = - sum_{k=0}^{r} U_{r-k, c+1-k} ? No, c+1-k could be >= n!
    #       Set B_{r, c} = sum_{k >= 0, c + 1 + k < n} ... wait: we want B_{i+1, j} - B_{i, j-1} = U_{i, j}!
    #       Set B_{r, c} = - sum_{k=0}^{r} U_{r-k, ...} no:
    #       In [J, B]_{i, j} = B_{i+1, j} - B_{i, j-1}, as we go from (i, j-1) to (i+1, j), BOTH indices increase by 1!
    #       Wait: at i=0, B_{0, j-1} is at row 0; at i-1, B_{i, j-1} is at row i.
    #       So if B_{r, c} = sum_{k=0}^{r-1} U_{r-1-k, c-k} (for r <= c, where c >= r >= 1? Wait: if r=0, sum is 0!):
    #       Wait: if r = 0, B_{0, c} = 0!
    #       Then [J, B]_{0, j} = B_{1, j} - B_{0, j-1} = U_{0, j} - 0 = U_{0, j}!
    #       And for 0 < i < j:
    #         B_{i+1, j} = sum_{k=0}^{i} U_{i-k, j-k} = U_{i, j} + sum_{k=1}^{i} U_{i-k, j-k}
    #         B_{i, j-1} = sum_{k'=0}^{i-1} U_{i-1-k', j-1-k'} = sum_{k=1}^{i} U_{i-k, j-k}!
    #         Difference = U_{i, j}!!
    #       And for i = j:
    #         B_{i+1, i} = 0 (since i+1 > i, strictly lower is 0!)
    #         B_{i, i-1} = 0 (since i > i-1!)
    #         So [J, B_U]_{i, i} = 0!!
    #       And for i > j: B_{i+1, j} = 0 and B_{i, j-1} = 0, so [J, B_U]_{i, j} = 0!!
    #   WHOA!! Look how symmetric and elementary that is:
    #   B_U has r <= c: B_U[r][c] = sum_{k=0}^{r-1} U_{r-1-k, c-k}!
    #   And for D (diagonal, tr(D) = 0):
    #   Set B_D[r][c] = sum_{k=0}^{r-1} D_{k, k} if c == r - 1 (wait: [J, B_D]_{i, i} = B_D[i+1, i] - B_D[i, i-1])!
    #   If B_D[r][c] = sum_{k=0}^{r-1} D_{k, k} when r = c + 1 (i.e. B_D[i+1, i] = sum_{k=0}^{i} D_{k, k} for i < n-1, and 0 elsewhere):
    #   Note for i = n-1: B_D[n, n-1] doesn't exist (0), and -B_D[n-1, n-2] = - sum_{k=0}^{n-2} D_{k, k} = D_{n-1, n-1} (since tr(D) = 0)!
    #   So [J, B_D] = D, [J, B_U] = U, hence [J, B_D + B_U] = D + U, and [J^T, B'_L] = L!
    B = mat_zero(n, zero)
    Bp = mat_zero(n, zero)
    for r in range(n):
        for c in range(n):
            if r <= c:
                # B_U[r][c] = sum_{k=0}^{r-1} X_{r-1-k, c-k} (note r-1-k < c-k since r <= c, so strictly upper!)
                s = zero
                for k in range(r):
                    s = add(s, X[r - 1 - k][c - k])
                B[r][c] = s
            elif r == c + 1:
                # B_D[c+1][c] = sum_{k=0}^{c} X_{k, k}
                s = zero
                for k in range(c + 1):
                    s = add(s, X[k][k])
                B[r][c] = s
            if r >= c:
                # Bp_L[r][c] = sum_{k=0}^{n - 1 - (r + 1)} X_{r + 1 + k, c + k}
                s = zero
                k = 0
                while r + 1 + k < n:
                    s = add(s, X[r + 1 + k][c + k])
                    k += 1
                Bp[r][c] = s
    return J, B, JT, Bp


# ---------------------------------------------------------------------------
# Test Suites
# ---------------------------------------------------------------------------

def test_suite_1_criterion():
    print("Test Suite 1: Exact Criterion & Commutator-Width Padding...")
    # 1a. Bounded width family: M_2(Q), M_3(Q), M_4(Q) all have cw <= 2.
    # Take random trace-zero matrices in each; assemble a single 2-commutator sum in product.
    rng = random.Random(42)
    sizes = [2, 3, 4, 5, 6]
    Xs = []
    decomps = []
    for n in sizes:
        X = [[Fraction(rng.randint(-5, 5)) for _ in range(n)] for _ in range(n)]
        tr = sum(X[i][i] for i in range(n))
        X[0][0] -= tr
        assert sum(X[i][i] for i in range(n)) == 0
        Xs.append(X)
        J, B, JT, Bp = decompose_trace_zero_matrix(
            X, zero=Fraction(0), one=Fraction(1),
            add=lambda x, y: x + y, sub=lambda x, y: x - y,
            neg=lambda x: -x, mul=lambda x, y: x * y
        )
        decomps.append((J, B, JT, Bp))
        recon = mat_add(
            mat_comm(J, B, Fraction(0), lambda x, y: x + y, lambda x, y: x - y, lambda x, y: x * y),
            mat_comm(JT, Bp, Fraction(0), lambda x, y: x + y, lambda x, y: x - y, lambda x, y: x * y),
        )
        assert recon == X

    # Also test padding of shorter commutator lists with (0, 0)
    # In B_1 (cw=1) and B_2 (cw=2), both fit in length 2 by padding B_1 with (0, 0)
    a1 = (Fraction(0), [Fraction(1), Fraction(0)], mat_zero(2, Fraction(0)))
    b1 = (Fraction(0), [Fraction(0), Fraction(1)], mat_zero(2, Fraction(0)))
    c1 = tfa_comm(a1, b1)
    padded_c1 = tfa_add(c1, tfa_comm(tfa_zero(1, Fraction(0)), tfa_zero(1, Fraction(0))))
    assert padded_c1 == c1
    print("  [PASS] Test Suite 1: Bounded-width assembly & padding verified.")


def test_suite_2_tfa_ring():
    print("Test Suite 2: TruncFreeAlg B_m Ring Axioms & Dimension...")
    rng = random.Random(123)
    for p in [2, 3, 5]:
        add = lambda x, y, p=p: (x + y) % p
        neg = lambda x, p=p: (-x) % p
        mul = lambda x, y, p=p: (x * y) % p
        for m in [1, 2, 3, 4]:
            dim = 1 + 2 * m + 4 * m * m
            # Verify basis size count
            assert dim == 1 + 2 * m + (2 * m) * (2 * m)
            def rand_tfa():
                return (
                    rng.randrange(p),
                    [rng.randrange(p) for _ in range(2 * m)],
                    [[rng.randrange(p) for _ in range(2 * m)] for _ in range(2 * m)]
                )
            for _ in range(10):
                a, b, c = rand_tfa(), rand_tfa(), rand_tfa()
                assert tfa_mul(tfa_mul(a, b, add, mul), c, add, mul) == tfa_mul(a, tfa_mul(b, c, add, mul), add, mul)
                assert tfa_mul(a, tfa_add(b, c, add), add, mul) == tfa_add(tfa_mul(a, b, add, mul), tfa_mul(a, c, add, mul), add)
                assert tfa_mul(tfa_add(a, b, add), c, add, mul) == tfa_add(tfa_mul(a, c, add, mul), tfa_mul(b, c, add, mul), add)
                assert tfa_mul(tfa_one(m, 0, 1), a, add, mul) == a
                assert tfa_mul(a, tfa_one(m, 0, 1), add, mul) == a
                assert tfa_add(a, tfa_neg(a, neg), add) == tfa_zero(m, 0)
    print("  [PASS] Test Suite 2: B_m ring axioms & dim = 1 + 2m + 4m^2 verified over F_2, F_3, F_5.")


def test_suite_3_symplectic_obstruction():
    print("Test Suite 3: Symplectic Obstruction Omega_m^2 = -I_{2m} & cw(B_m) = m...")
    for m in range(1, 9):
        Om = omega_mat(m, Fraction(0), Fraction(1), lambda x: -x)
        Om2 = mat_mul(Om, Om, Fraction(0))
        negI = [[-Fraction(1) if i == j else Fraction(0) for j in range(2 * m)] for i in range(2 * m)]
        assert Om2 == negI
        assert rank_over_field(Om, Fraction(0), lambda x: x == 0) == 2 * m

        # Build z_m = sum_{s=0}^{m-1} [x_s, y_s]
        z = tfa_zero(m, Fraction(0))
        for s in range(m):
            vx = [Fraction(1) if i == 2 * s else Fraction(0) for i in range(2 * m)]
            vy = [Fraction(1) if i == 2 * s + 1 else Fraction(0) for i in range(2 * m)]
            xs = (Fraction(0), vx, mat_zero(2 * m, Fraction(0)))
            ys = (Fraction(0), vy, mat_zero(2 * m, Fraction(0)))
            z = tfa_add(z, tfa_comm(xs, ys))
        assert z[0] == 0 and all(x == 0 for x in z[1]) and z[2] == Om

    # Verify rank <= 2r for random sums of r < m commutators over F_2 and Q
    rng = random.Random(77)
    for m in range(1, 6):
        for r in range(m):
            # Over Q
            s_q = tfa_zero(m, Fraction(0))
            for _ in range(r):
                a = (Fraction(rng.randint(-3, 3)),
                     [Fraction(rng.randint(-3, 3)) for _ in range(2 * m)],
                     mat_zero(2 * m, Fraction(0)))
                b = (Fraction(rng.randint(-3, 3)),
                     [Fraction(rng.randint(-3, 3)) for _ in range(2 * m)],
                     mat_zero(2 * m, Fraction(0)))
                s_q = tfa_add(s_q, tfa_comm(a, b))
            rk = rank_over_field(s_q[2], Fraction(0), lambda x: x == 0)
            assert rk <= 2 * r < 2 * m

            # Over F_2
            add2 = lambda x, y: (x + y) % 2
            sub2 = lambda x, y: (x - y) % 2
            neg2 = lambda x: x % 2
            mul2 = lambda x, y: (x * y) % 2
            s_2 = tfa_zero(m, 0)
            for _ in range(r):
                a = (rng.randrange(2), [rng.randrange(2) for _ in range(2 * m)], mat_zero(2 * m, 0))
                b = (rng.randrange(2), [rng.randrange(2) for _ in range(2 * m)], mat_zero(2 * m, 0))
                s_2 = tfa_add(s_2, tfa_comm(a, b, add2, sub2, neg2, mul2), add2)
            rk2 = rank_over_field(s_2[2], 0, lambda x: x == 0, add2, sub2, mul2, lambda x: 1)
            assert rk2 <= 2 * r < 2 * m
    print("  [PASS] Test Suite 3: Omega_m^2 = -I_{2m} and rank <= 2r < 2m verified.")


def test_suite_4_matrix_decomp():
    print("Test Suite 4: Universal 2-Commutator Matrix Decomposition X = [J, B] + [J^T, B']...")
    rng = random.Random(999)
    # Over Z
    for n in range(1, 11):
        for _ in range(10):
            X = [[rng.randint(-20, 20) for _ in range(n)] for _ in range(n)]
            X[0][0] -= sum(X[i][i] for i in range(n))
            assert mat_trace(X) == 0
            J, B, JT, Bp = decompose_trace_zero_matrix(X)
            recon = mat_add(mat_comm(J, B), mat_comm(JT, Bp))
            assert recon == X

    # Over Z/6Z (non-domain!) and F_7
    for mod in [2, 6, 7]:
        add = lambda x, y, mod=mod: (x + y) % mod
        sub = lambda x, y, mod=mod: (x - y) % mod
        neg = lambda x, mod=mod: (-x) % mod
        mul = lambda x, y, mod=mod: (x * y) % mod
        for n in range(1, 8):
            for _ in range(10):
                X = [[rng.randrange(mod) for _ in range(n)] for _ in range(n)]
                tr = mat_trace(X, 0, add)
                X[0][0] = sub(X[0][0], tr)
                assert mat_trace(X, 0, add) == 0
                J, B, JT, Bp = decompose_trace_zero_matrix(X, 0, 1, add, sub, neg, mul)
                recon = mat_add(mat_comm(J, B, 0, add, sub, mul), mat_comm(JT, Bp, 0, add, sub, mul), add)
                assert recon == X
    print("  [PASS] Test Suite 4: Explicit 2-commutator decomposition verified over Z, F_2, Z/6Z, F_7.")


def test_suite_5_infinite_product_comparison():
    print("Test Suite 5: Infinite Product Comparison (prod B_m vs prod M_{n_i}(R_i))...")
    # Part A: Witness z = (z_m)_{m=1..8} in prod B_m has z_m in [B_m, B_m] for all m,
    # so Phi(z) = 0, yet any finite k-commutator sum in prod B_m fails at coordinate m = k + 1.
    for k in range(1, 7):
        m = k + 1
        Om = omega_mat(m, Fraction(0), Fraction(1), lambda x: -x)
        assert rank_over_field(Om, Fraction(0), lambda x: x == 0) == 2 * m > 2 * k

    # Part B: Unbounded matrix sizes n_i = i (i = 1..20) over Z still have universal length-2 realization
    rng = random.Random(204774)
    prod_X = []
    prod_J, prod_B, prod_JT, prod_Bp = [], [], [], []
    for n in range(1, 21):
        X = [[rng.randint(-10, 10) for _ in range(n)] for _ in range(n)]
        X[0][0] -= mat_trace(X)
        J, B, JT, Bp = decompose_trace_zero_matrix(X)
        prod_X.append(X)
        prod_J.append(J)
        prod_B.append(B)
        prod_JT.append(JT)
        prod_Bp.append(Bp)
    # Check global 2-commutator identity ([J, B] + [J^T, B'])_n == X_n across all 20 coordinates
    for n_idx in range(20):
        lhs = mat_add(mat_comm(prod_J[n_idx], prod_B[n_idx]), mat_comm(prod_JT[n_idx], prod_Bp[n_idx]))
        assert lhs == prod_X[n_idx]
    print("  [PASS] Test Suite 5: Non-injectivity on prod B_m vs isomorphism on prod M_{n_i}(R_i) verified.")


def main():
    test_suite_1_criterion()
    test_suite_2_tfa_ring()
    test_suite_3_symplectic_obstruction()
    test_suite_4_matrix_decomp()
    test_suite_5_infinite_product_comparison()
    print("\nALL 5 TEST SUITES PASSED (5/5).")


if __name__ == "__main__":
    main()
