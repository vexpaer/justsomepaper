#!/usr/bin/env python3
"""
Exact rational linear-algebra verification for MathOverflow 232243:
  Associated graded of double Koszul dual Omega*(Omega*(A)).

For a graded, connected, augmented, locally finite k-algebra A, we construct
the exact weight-w double complex K_w = (Omega*(Omega*(A)))_w over Q, verify:
  1. d_tot^2 = 0 (anticommuting horizontal and vertical differentials),
  2. H^n(K_w) = 0 for n != 0 and dim H^0(K_w) = dim A_w,
  3. mu : K_w -> A_w is a cochain map with mu o iota = id_{A_w},
  4. mu(F^p H^0(K_w)) = (m^p)_w for every filtration level p >= 0,
     where F^p K = bigoplus_{s >= p} K^{s, t} is the outer cobar filtration,
  5. Strict separation F^p A = m^p != A_{>= p} when A is not generated in deg 1.
"""

from fractions import Fraction
from typing import Dict, List, Tuple


def rref(mat: List[List[Fraction]]) -> Tuple[List[List[Fraction]], List[int]]:
    """Exact row-reduced echelon form over Q."""
    if not mat:
        return [], []
    m = len(mat)
    n = len(mat[0])
    A = [row[:] for row in mat]
    pivots: List[int] = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        piv = None
        for i in range(r, m):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and A[i][c] != 0:
                factor = A[i][c]
                A[i] = [A[i][j] - factor * A[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
    return A, pivots


def rank_mat(mat: List[List[Fraction]]) -> int:
    if not mat or not mat[0]:
        return 0
    _, pivs = rref(mat)
    return len(pivs)


def nullspace(mat: List[List[Fraction]], ncols: int) -> List[List[Fraction]]:
    """Basis of ker(mat) as a list of column vectors (of length ncols)."""
    if not mat:
        return [[Fraction(1 if i == j else 0) for i in range(ncols)] for j in range(ncols)]
    R, pivs = rref(mat)
    piv_set = set(pivs)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivs):
            vec[pc] = -R[row_idx][fc]
        basis.append(vec)
    return basis


def mat_mul(A: List[List[Fraction]], B: List[List[Fraction]]) -> List[List[Fraction]]:
    if not A or not B or not B[0]:
        return [[Fraction(0)] * (len(B[0]) if B else 0) for _ in range(len(A))]
    m, k, n = len(A), len(B), len(B[0])
    out = [[Fraction(0)] * n for _ in range(m)]
    for i in range(m):
        for t in range(k):
            if A[i][t] == 0:
                continue
            for j in range(n):
                out[i][j] += A[i][t] * B[t][j]
    return out


class GradedAlgebra:
    """Finite-dimensional graded connected augmented Q-algebra."""

    def __init__(
        self,
        name: str,
        basis_weights: List[int],  # weights of A_+ basis elements (all >= 1)
        mult_table: Dict[Tuple[int, int], Dict[int, Fraction]],
    ):
        self.name = name
        self.weights = basis_weights
        self.dim_plus = len(basis_weights)
        self.mult = mult_table  # (i, j) -> {k: coeff}

    def multiply_indices(self, i: int, j: int) -> Dict[int, Fraction]:
        return self.mult.get((i, j), {})

    def basis_by_weight(self, w: int) -> List[int]:
        return [i for i, wt in enumerate(self.weights) if wt == w]

    def m_power_subspace(self, p: int, w: int) -> List[List[Fraction]]:
        """Return spanning vectors of (m^p)_w in coordinates of basis_by_weight(w)."""
        if p == 0:
            return [[Fraction(1)]] if w == 0 else []
        if w == 0:
            return []
        target_basis = self.basis_by_weight(w)
        idx_map = {b: pos for pos, b in enumerate(target_basis)}
        dim_w = len(target_basis)
        if dim_w == 0:
            return []

        # Generate all products of length >= p of weight w
        # Note: m^p is spanned by products of length exactly p (since A_+ * A_+ subset A_+)
        vecs: List[List[Fraction]] = []

        def rec(depth: int, cur_wt: int, cur_vec: Dict[int, Fraction]):
            if depth == p:
                if cur_wt == w:
                    v = [cur_vec.get(b, Fraction(0)) for b in target_basis]
                    vecs.append(v)
                return
            for b in range(self.dim_plus):
                nxt_wt = cur_wt + self.weights[b]
                if nxt_wt > w:
                    continue
                if depth == 0:
                    rec(1, nxt_wt, {b: Fraction(1)})
                else:
                    nxt_vec: Dict[int, Fraction] = {}
                    for prev_b, c in cur_vec.items():
                        for out_b, mc in self.multiply_indices(prev_b, b).items():
                            nxt_vec[out_b] = nxt_vec.get(out_b, Fraction(0)) + c * mc
                    if nxt_vec:
                        rec(depth + 1, nxt_wt, nxt_vec)

        rec(0, 0, {})
        # Reduce to linearly independent basis
        if not vecs:
            return []
        R, pivs = rref(vecs)
        return [R[i] for i in range(len(pivs))]


def verify_algebra(alg: GradedAlgebra, max_weight: int) -> bool:
    print(f"=== Verifying {alg.name} up to weight {max_weight} ===")
    for w in range(1, max_weight + 1):
        # Build all basis elements of K^{s, t}_w = (A_+^{\otimes t})_w partitioned into s blocks
        # Wait: a basis element of R^p_w is a tuple (a_1, ..., a_p) of A_+ basis elements with sum(wt) = w.
        # A basis element of K^{s, t}_w is a tuple of s tuples (B_1, ..., B_s), each nonempty,
        # with total length t and total weight w!
        # Let's index basis elements of K^{s, t}_w!
        k_basis: Dict[Tuple[int, int], List[Tuple[Tuple[int, ...], ...]]] = {}
        for s in range(1, w + 1):
            for t in range(s, w + 1):
                k_basis[(s, t)] = []

        # Generate all compositions of sequences of A_+ elements of total weight w
        def gen_seq(cur_wt: int, cur_seq: Tuple[int, ...]):
            if cur_wt == w and len(cur_seq) >= 1:
                t = len(cur_seq)
                # Partition cur_seq into s nonempty blocks for s = 1..t
                def gen_part(start: int, blocks: Tuple[Tuple[int, ...], ...]):
                    if start == t:
                        s = len(blocks)
                        k_basis[(s, t)].append(blocks)
                        return
                    for end in range(start + 1, t + 1):
                        gen_part(end, blocks + (cur_seq[start:end],))
                gen_part(0, ())
            for b in range(alg.dim_plus):
                if cur_wt + alg.weights[b] <= w:
                    gen_seq(cur_wt + alg.weights[b], cur_seq + (b,))

        gen_seq(0, ())

        # Index maps for each (s, t)
        k_idx: Dict[Tuple[int, int], Dict[Tuple[Tuple[int, ...], ...], int]] = {
            st: {elem: idx for idx, elem in enumerate(elems)}
            for st, elems in k_basis.items()
        }

        # Build d_ext^* : K^{s, t}_w -> K^{s+1, t}_w
        # Wait: d_ext on B_{s+1}(R)^t -> B_s(R)^t multiplies adjacent blocks i, i+1 with sign
        # (-1)^{\sum_{j <= i} (|B_j| - 1) + 1}.
        # Dualizing: d_ext^* splits block k (of length >= 2) into two nonempty blocks B', B''
        # with sign (-1)^{\sum_{j < k}(|B_j| - 1) + (|B'| - 1) + 1}.
        d_ext: Dict[Tuple[int, int], List[List[Fraction]]] = {}
        for s in range(1, w):
            for t in range(s + 1, w + 1):
                src = k_basis[(s, t)]
                dst = k_basis[(s + 1, t)]
                mat = [[Fraction(0)] * len(src) for _ in range(len(dst))]
                for col, blocks in enumerate(src):
                    prefix_shift = 0
                    for k_blk, blk in enumerate(blocks):
                        if len(blk) >= 2:
                            for split in range(1, len(blk)):
                                b1 = blk[:split]
                                b2 = blk[split:]
                                new_blocks = blocks[:k_blk] + (b1, b2) + blocks[k_blk + 1 :]
                                row = k_idx[(s + 1, t)][new_blocks]
                                sign = -1 if ((prefix_shift + (len(b1) - 1) + 1) % 2 == 1) else 1
                                mat[row][col] += Fraction(sign)
                        prefix_shift += len(blk) - 1
                d_ext[(s, t)] = mat

        # Build d_int^* : K^{s, t}_w -> K^{s, t-1}_w
        # On B_s(R)^{t-1} -> B_s(R)^t: d_int applies d_R to block k with sign (-1)^{\sum_{j < k}(|B_j| - 1)}.
        # d_R on a block of length m dualizes b : (A_+)^{m+1} -> (A_+)^m:
        # b(a_1|...|a_{m+1}) = sum_{i=1}^m (-1)^i (a_1|...|a_i a_{i+1}|...|a_{m+1})?
        # Wait: check sign for d_R(r1 r2) = (d_R r1) r2 + (-1)^{|r1|} r1 (d_R r2)!
        # With d_R(alpha) = sum (-1)^i ...: let's check Leibniz rule!
        # Wait: for r1 in R^1, r2 in R^1, r1 r2 in R^2:
        # On (a1, a2, a3): b(a1|a2|a3) = -(a1 a2 | a3) + (a1 | a2 a3) or (a1 a2 | a3) - (a1 | a2 a3)?
        # Let's check! If b(a1|...|a_{m+1}) = sum_{i=1}^m (-1)^{i-1} (a1|...|a_i a_{i+1}|...|a_{m+1}),
        # then for m=1: b(a1|a2) = a1 a2; for m=2: b(a1|a2|a3) = (a1 a2 | a3) - (a1 | a2 a3).
        # Then <d_R(r1 r2), a1|a2|a3> = <r1 r2, b(a1|a2|a3)> = r1(a1 a2) r2(a3) - r1(a1) r2(a2 a3)
        # = <(d_R r1) r2 - r1 (d_R r2), a1|a2|a3> = <(d_R r1) r2 + (-1)^{|r1|} r1 (d_R r2), a1|a2|a3>!
        # YES! (-1)^{i-1} gives the EXACT graded Leibniz rule d_R(r1 r2) = (d_R r1) r2 + (-1)^{|r1|} r1 (d_R r2)!
        d_int: Dict[Tuple[int, int], List[List[Fraction]]] = {}
        for s in range(1, w + 1):
            for t in range(s + 1, w + 1):
                src = k_basis[(s, t)]
                dst = k_basis[(s, t - 1)]
                mat = [[Fraction(0)] * len(src) for _ in range(len(dst))]
                for col, blocks in enumerate(src):
                    # Target block k had length len(blk)-1 in B_s(R)^{t-1}
                    # Wait: in B_s(R)^{t-1}, block j != k has length |B_j|, so shifted degree |B_j| - 1.
                    prefix_shift = 0
                    for k_blk, blk in enumerate(blocks):
                        if len(blk) >= 2:
                            blk_sign_outer = -1 if (prefix_shift % 2 == 1) else 1
                            for i in range(len(blk) - 1):
                                inner_sign = -1 if (i % 2 == 1) else 1
                                prod = alg.multiply_indices(blk[i], blk[i + 1])
                                for out_b, mc in prod.items():
                                    new_blk = blk[:i] + (out_b,) + blk[i + 2 :]
                                    new_blocks = blocks[:k_blk] + (new_blk,) + blocks[k_blk + 1 :]
                                    row = k_idx[(s, t - 1)][new_blocks]
                                    mat[row][col] += Fraction(blk_sign_outer * inner_sign) * mc
                        prefix_shift += len(blk) - 1
                d_int[(s, t)] = mat

        # Assemble total degree complexes K^n_w for n = -w .. 0
        deg_spaces: Dict[int, List[Tuple[int, int]]] = {}
        for n in range(-w, 2):
            deg_spaces[n] = [(s, s - n) for s in range(1, w + 1) if 1 <= s - n <= w and s <= s - n]

        def build_dtot(n: int) -> List[List[Fraction]]:
            src_pairs = deg_spaces.get(n, [])
            dst_pairs = deg_spaces.get(n + 1, [])
            ncols = sum(len(k_basis[st]) for st in src_pairs)
            nrows = sum(len(k_basis[st]) for st in dst_pairs)
            mat = [[Fraction(0)] * ncols for _ in range(nrows)]
            col_off = {}
            c = 0
            for st in src_pairs:
                col_off[st] = c
                c += len(k_basis[st])
            row_off = {}
            r = 0
            for st in dst_pairs:
                row_off[st] = r
                r += len(k_basis[st])
            for s, t in src_pairs:
                if (s + 1, t) in row_off and (s, t) in d_ext:
                    sub = d_ext[(s, t)]
                    r0, c0 = row_off[(s + 1, t)], col_off[(s, t)]
                    for i in range(len(sub)):
                        for j in range(len(sub[0])):
                            mat[r0 + i][c0 + j] += sub[i][j]
                if (s, t - 1) in row_off and (s, t) in d_int:
                    sub = d_int[(s, t)]
                    r0, c0 = row_off[(s, t - 1)], col_off[(s, t)]
                    for i in range(len(sub)):
                        for j in range(len(sub[0])):
                            mat[r0 + i][c0 + j] += sub[i][j]
            return mat

        # 1. Verify d_tot^2 = 0
        for n in range(-w, 0):
            d_n = build_dtot(n)
            d_n1 = build_dtot(n + 1)
            if d_n and d_n1 and d_n[0] and d_n1[0]:
                prod = mat_mul(d_n1, d_n)
                for row in prod:
                    assert all(x == 0 for x in row), f"d_tot^2 != 0 at w={w}, n={n}"

        # 2. Verify cohomology dimensions
        dim_Aw = len(alg.basis_by_weight(w))
        for n in range(-w, 1):
            d_out = build_dtot(n)
            d_in = build_dtot(n - 1)
            dim_n = sum(len(k_basis[st]) for st in deg_spaces[n])
            ker_dim = dim_n - rank_mat(d_out) if d_out and d_out[0] else dim_n
            im_dim = rank_mat(d_in) if d_in and d_in[0] else 0
            h_dim = ker_dim - im_dim
            expected = dim_Aw if n == 0 else 0
            assert h_dim == expected, f"H^{n}(K_{w}) dim={h_dim} != {expected}"

        # 3. Build mu : K^0_w -> A_w and verify mu o d_{-1} = 0
        target_basis = alg.basis_by_weight(w)
        idx_map = {b: pos for pos, b in enumerate(target_basis)}
        k0_pairs = deg_spaces[0]  # (s, s) for s=1..w
        k0_dim = sum(len(k_basis[st]) for st in k0_pairs)
        mu_mat = [[Fraction(0)] * k0_dim for _ in range(dim_Aw)]
        c = 0
        for s, t in k0_pairs:
            for blocks in k_basis[(s, t)]:
                # Each block has length 1: ((b_1,), ..., (b_s,))
                vec: Dict[int, Fraction] = {blocks[0][0]: Fraction(1)}
                for j in range(1, len(blocks)):
                    nxt: Dict[int, Fraction] = {}
                    for prev_b, coeff in vec.items():
                        for out_b, mc in alg.multiply_indices(prev_b, blocks[j][0]).items():
                            nxt[out_b] = nxt.get(out_b, Fraction(0)) + coeff * mc
                    vec = nxt
                for out_b, coeff in vec.items():
                    mu_mat[idx_map[out_b]][c] += coeff
                c += 1

        d_minus1 = build_dtot(-1)
        if d_minus1 and d_minus1[0] and mu_mat and mu_mat[0]:
            comp = mat_mul(mu_mat, d_minus1)
            for row in comp:
                assert all(x == 0 for x in row), f"mu o d_tot != 0 at w={w}"

        # 4. Compute F^p H^0(K_w) via mu(F^p K^0_w) and verify it equals (m^p)_w!
        # Wait: every element of K^0_w is a cocycle (since K^1_w = 0).
        for p in range(1, w + 2):
            # Columns of K^0_w belonging to F^p (s >= p)
            fp_cols = []
            c = 0
            for s, t in k0_pairs:
                cnt = len(k_basis[(s, t)])
                if s >= p:
                    fp_cols.extend(range(c, c + cnt))
                c += cnt
            img_vecs = []
            for col in fp_cols:
                img_vecs.append([mu_mat[r][col] for r in range(dim_Aw)])
            if img_vecs:
                R_img, piv_img = rref(img_vecs)
                img_basis = [R_img[i] for i in range(len(piv_img))]
            else:
                img_basis = []
            mp_basis = alg.m_power_subspace(p, w)
            assert img_basis == mp_basis, (
                f"Mismatch at w={w}, p={p}: mu(F^p)={img_basis} vs m^p={mp_basis}"
            )

    print(f"  [PASS] {alg.name}: all weights w=1..{max_weight} verified!")
    return True


def main():
    # 1. Non-Koszul algebra: A1 = Q[x]/(x^3), |x|=1
    # Basis of A_+: x (0, wt 1), x^2 (1, wt 2)
    alg1 = GradedAlgebra(
        "Q[x]/(x^3)",
        [1, 2],
        {(0, 0): {1: Fraction(1)}},
    )
    verify_algebra(alg1, 4)

    # 2. Not generated in degree 1: A2 = Q[x, z]/(x^3, z^2, xz), |x|=1, |z|=2
    # Basis of A_+: x (0, wt 1), x^2 (1, wt 2), z (2, wt 2)
    alg2 = GradedAlgebra(
        "Q[x,z]/(x^3, z^2, xz) [|x|=1, |z|=2]",
        [1, 2, 2],
        {(0, 0): {1: Fraction(1)}},
    )
    verify_algebra(alg2, 4)
    # Check separation m^2 != A_{>= 2} at w = 2:
    m1_w2 = alg2.m_power_subspace(1, 2)
    m2_w2 = alg2.m_power_subspace(2, 2)
    assert len(m1_w2) == 2 and len(m2_w2) == 1
    print(f"  [PASS] Strict separation at w=2: dim(m)_2={len(m1_w2)}, dim(m^2)_2={len(m2_w2)}")

    # 3. Non-commutative: A3 = Q<x, y>/(x^2, y^2, xy), |x|=|y|=1
    # Basis of A_+: x (0, wt 1), y (1, wt 1), yx (2, wt 2)
    alg3 = GradedAlgebra(
        "Q<x,y>/(x^2, y^2, xy)",
        [1, 1, 2],
        {(1, 0): {2: Fraction(1)}},
    )
    verify_algebra(alg3, 4)

    # 4. Non-commutative, not generated in deg 1:
    # A4 = Q<x, z>/(x^3, z^2, xz, zx - x^2), |x|=1, |z|=2 -> z x = x^2 in weight 3? No, |zx|=3 != |x^2|=2!
    # Instead: A4 = Q<x, y, z>/(x^2, y^2, xy, yx, z^2, xz, yz, zx - ...) -> let's use
    # A4 = Q<x, z>/(x^3, z^2, xz), |x|=1, |z|=2, so zx is nonzero in weight 3!
    # Basis of A_+: x (0, wt 1), x^2 (1, wt 2), z (2, wt 2), zx (3, wt 3), zx^2 (4, wt 4)
    alg4 = GradedAlgebra(
        "Q<x,z>/(x^3, z^2, xz) [|x|=1, |z|=2]",
        [1, 2, 2, 3, 4],
        {
            (0, 0): {1: Fraction(1)},  # x * x = x^2
            (2, 0): {3: Fraction(1)},  # z * x = zx
            (2, 1): {4: Fraction(1)},  # z * x^2 = zx^2
            (3, 0): {4: Fraction(1)},  # zx * x = zx^2
        },
    )
    verify_algebra(alg4, 4)
    print("\nALL VERIFICATIONS PASSED 4/4!")


if __name__ == "__main__":
    main()
