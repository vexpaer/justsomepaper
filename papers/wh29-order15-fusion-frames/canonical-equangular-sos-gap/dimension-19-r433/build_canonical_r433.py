#!/usr/bin/env python3
"""
Builds the canonical integer-scaled payload for Round 433 (p = 19, V_0(19), r = 7):
  - Theorem 1 (Order-6 symmetry sector Herm_1(V_0(19))^{T_19}, dim 8):
      1a) L_2^SDP >= 1.673000 (dual strictly PD)
      1b) L_2^SDP <= 1.673100 < sqrt(3) (primal strictly PD + 21-coord Neumann inverse)
      1c) Pure Global Degree-4 Positivstellensatz: E_eq(Herm_1(V_0(19))^{T_19}) = empty (L_eq = +inf)
  - Theorem 2 (Order-3 symmetry sector Herm_1(V_0(19))^{T_19^2}, dim 16):
      2a) L_2^SDP >= 1.669200 (dual strictly PD)
      2b) L_2^SDP <= 1.669300 < sqrt(3) (primal strictly PD + 21-coord Neumann inverse)
      2c) Global Degree-4 Putinar Refutation: L_eq(Herm_1(V_0(19))^{T_19^2}) > 1.900000 > sqrt(3)
All bases are built via deterministic Gram-Schmidt on canonical column indices so
verify_round433.py reproduces them identically in zero-float S = 10^40 interval arithmetic.
"""

import json
import time
import numpy as np
import scipy.sparse as sp
import scipy.linalg as la
import clarabel

t0 = time.time()
p = 19
inv2 = pow(2, -1, p)  # 10
r = 7
D_scale = 10**12
omega = np.exp(2j * np.pi * np.arange(p) / p)


def D_mat(a, b):
    M = np.zeros((p, p), dtype=np.complex128)
    base = (a * b * inv2) % p
    for x in range(p):
        M[(x + a) % p, x] = omega[(base + b * x) % p]
    return M


def build_cl(F):
    a, b, c, d = int(F[0][0]) % p, int(F[0][1]) % p, int(F[1][0]) % p, int(F[1][1]) % p
    inv_b = pow(b, -1, p)
    return np.array(
        [[omega[(inv2 * inv_b * (d * x * x - 2 * x * y + a * y * y)) % p] / np.sqrt(p) for y in range(p)] for x in range(p)]
    )


FZ = np.array([[0, 18], [1, 18]])
FT = np.array([[2, 12], [7, 14]])
FT2 = (FT @ FT) % p
FJ_sym = np.array([[0, 1], [1, 0]])

U_Z_raw = build_cl(FZ)
U_Z = (-1j) * U_Z_raw
U_T = build_cl(FT)
U_J = build_cl([[0, 18], [1, 0]])
P0 = (np.eye(p) + U_Z + U_Z @ U_Z) / 3.0

# Deterministic GS on columns of P0 to get canonical V_0(19) (19 x 7)
v0_cols = []
v0_col_idx = []
for j in range(p):
    v = P0[:, j].copy()
    for u in v0_cols:
        v -= np.vdot(u, v) * u
    nrm = np.linalg.norm(v)
    if nrm > 0.1:
        v0_cols.append(v / nrm)
        v0_col_idx.append(j)
        if len(v0_cols) == r:
            break
V0 = np.column_stack(v0_cols)
assert len(v0_col_idx) == r and np.linalg.norm(V0.conj().T @ V0 - np.eye(r)) < 1e-13
print("V0 canonical col indices:", v0_col_idx)

UT_V0 = V0.conj().T @ U_T @ V0
UJ_V0 = V0.conj().T @ U_J @ V0.conj()

H_std = []
for k in range(1, r):
    d = np.zeros(r)
    d[:k] = 1.0
    d[k] = -k
    d /= np.linalg.norm(d)
    H_std.append(np.diag(d).astype(np.complex128))
for a in range(r):
    for b in range(a + 1, r):
        A = np.zeros((r, r), dtype=np.complex128)
        A[a, b] = A[b, a] = 1.0 / np.sqrt(2.0)
        B = np.zeros((r, r), dtype=np.complex128)
        B[a, b] = -1j / np.sqrt(2.0)
        B[b, a] = 1j / np.sqrt(2.0)
        H_std.extend([A, B])
assert len(H_std) == 48

R_T = np.array([[np.trace(H_std[i] @ (UT_V0 @ H_std[j] @ UT_V0.conj().T)).real for j in range(48)] for i in range(48)])
R_J = np.array([[np.trace(H_std[i] @ (UJ_V0 @ H_std[j].conj() @ UJ_V0.conj().T)).real for j in range(48)] for i in range(48)])
R_T2 = R_T @ R_T
R_P = R_T2 @ R_T  # parity involution on Herm_0(V0(19))

P_T2 = (np.eye(48) + R_T2 + R_T2 @ R_T2) / 3.0


def det_gs_real(P_mat, dim_exp):
    cs = []
    idx_l = []
    for j in range(P_mat.shape[1]):
        v = P_mat[:, j].copy()
        for u in cs:
            v -= np.dot(u, v) * u
        nrm = np.linalg.norm(v)
        if nrm > 0.1:
            cs.append(v / nrm)
            idx_l.append(j)
            if len(cs) == dim_exp:
                break
    assert len(cs) == dim_exp
    return np.column_stack(cs), idx_l


# Canonical (P, J)-adapted basis of Fix(T^2) (dim 16):
# Projectors P_{sp, sj} = P_T2 * (I + sp*R_P)/2 * (I + sj*R_J)/2
# Note: (P=+1, J=+1) [dim 7] and (P=+1, J=-1) [dim 1] together span Fix(T) [dim 8]!
B_blocks = []
col_indices_16 = {}
signs_16 = []
exp_dims = {(1, 1): 7, (1, -1): 1, (-1, 1): 4, (-1, -1): 4}
for sp_, sj_ in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
    P_ss = P_T2 @ (0.5 * (np.eye(48) + sp_ * R_P)) @ (0.5 * (np.eye(48) + sj_ * R_J))
    B_ss, idx_ss = det_gs_real(P_ss, exp_dims[(sp_, sj_)])
    B_blocks.append(B_ss)
    col_indices_16[f"{sp_},{sj_}"] = idx_ss
    signs_16.extend([[sp_, sj_]] * exp_dims[(sp_, sj_)])

B_16 = np.hstack(B_blocks)  # 48 x 16 orthonormal!
assert np.linalg.norm(B_16.T @ B_16 - np.eye(16)) < 1e-13
# First 8 columns of B_16 span Fix(T) (P=+1)!
H_16 = [sum(B_16[i, j] * H_std[i] for i in range(48)) for j in range(16)]
H_8 = H_16[:8]
print("B_16 canonical column indices:", col_indices_16)

# Orbits under <-I, FZ> (60) and T^2 (20)
seen = set()
orbs = []
for a in range(p):
    for b in range(p):
        if (a, b) == (0, 0) or (a, b) in seen:
            continue
        orb = []
        cur = (a, b)
        for _ in range(3):
            for sgn in (1, -1):
                pt = ((sgn * cur[0]) % p, (sgn * cur[1]) % p)
                if pt not in seen:
                    seen.add(pt)
                    orb.append(pt)
            cur = ((-cur[1]) % p, (cur[0] - cur[1]) % p)
        orbs.append(orb)
pt2orb = {pt: idx for idx, orb in enumerate(orbs) for pt in orb}
seen_o = set()
t2_orbs = []
for o in range(len(orbs)):
    if o in seen_o:
        continue
    cur_s = set()
    pt0 = np.array(orbs[o][0])
    for tp in range(3):
        M = np.linalg.matrix_power(FT2, tp) % p
        cur_s.add(pt2orb[tuple((M @ pt0) % p)])
    seen_o |= cur_s
    t2_orbs.append(sorted(cur_s))
assert len(t2_orbs) == 20
orb2t2 = {o: idx for idx, og in enumerate(t2_orbs) for o in og}
j_perm = [orb2t2[pt2orb[tuple((FJ_sym @ np.array(orbs[og[0]][0])) % p)]] for og in t2_orbs]
j_reps = []
seen_j = set()
for k in range(20):
    if k in seen_j:
        continue
    seen_j.add(k)
    seen_j.add(j_perm[k])
    j_reps.append(k)
assert len(j_reps) == 19

I_r = np.eye(r, dtype=np.complex128) / r
Qts_16 = []
q_all_16 = []
Qts_8 = []
q_all_8 = []
for og in t2_orbs:
    Du = V0.conj().T @ D_mat(*orbs[og[0]][0]) @ V0
    c0 = np.trace(I_r @ Du)
    a16 = np.array([np.trace(B @ Du) for B in H_16], dtype=np.complex128)
    cr, ci = c0.real, c0.imag
    ar, ai = a16.real, a16.imag
    Qt16 = np.zeros((17, 17))
    Qt16[0, 0] = float(cr * cr + ci * ci)
    Qt16[0, 1:] = Qt16[1:, 0] = cr * ar + ci * ai
    Qt16[1:, 1:] = np.outer(ar, ar) + np.outer(ai, ai)
    Qts_16.append(Qt16)
    Qt8 = Qt16[:9, :9].copy()
    Qts_8.append(Qt8)
    pd16 = {(): float(cr * cr + ci * ci)}
    for i in range(16):
        v = float(2 * (cr * ar[i] + ci * ai[i]))
        if abs(v) > 1e-13:
            pd16[(i,)] = v
    for i in range(16):
        v = float(ar[i] ** 2 + ai[i] ** 2)
        if abs(v) > 1e-13:
            pd16[(i, i)] = v
        for j in range(i + 1, 16):
            v = float(2 * (ar[i] * ar[j] + ai[i] * ai[j]))
            if abs(v) > 1e-13:
                pd16[(i, j)] = v
    q_all_16.append(pd16)
    pd8 = {m: v for m, v in pd16.items() if all(idx < 8 for idx in m)}
    q_all_8.append(pd8)

s2 = np.sqrt(2.0)


def svec(M):
    return np.array([M[i, j] * (1.0 if i == j else s2) for i in range(M.shape[0]) for j in range(i + 1)])


def unsvec(v, n):
    M = np.zeros((n, n))
    inv_s2 = 1.0 / np.sqrt(2.0)
    for i in range(n):
        for j in range(i + 1):
            val = v[i * (i + 1) // 2 + j]
            if i == j:
                M[i, i] = val
            else:
                M[i, j] = M[j, i] = val * inv_s2
    return M


def pack_sym_int(M, scale):
    n = M.shape[0]
    return [str(int(round(M[i, j] * scale))) for i in range(n) for j in range(i + 1)]


def solve_t2_bracket(Qts, n_dim, L_lb_num, L_ub_num, label):
    L_den = 1000000
    n = n_dim + 1
    ns = n * (n + 1) // 2
    m_orbs = len(Qts)
    # 1) Solve primal min mu2 to extract dual w_try
    rows = []
    rhs = []
    r0 = np.zeros(ns + 1)
    r0[0] = 1.0
    rows.append(r0)
    rhs.append(1.0)
    for k in range(m_orbs):
        rk = np.zeros(ns + 1)
        rk[:ns] = svec(Qts[k])
        rk[ns] = -1.0
        rows.append(rk)
        rhs.append(0.0)
    A = sp.vstack(
        [sp.csc_matrix(np.array(rows)), sp.hstack([-sp.eye(ns, format="csc"), sp.csc_matrix((ns, 1))], format="csc")],
        format="csc",
    )
    b = np.concatenate([np.array(rhs), np.zeros(ns)])
    P_m = sp.csc_matrix((ns + 1, ns + 1))
    q_v = np.zeros(ns + 1)
    q_v[ns] = 1.0
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-12
    st.tol_gap_rel = 1e-12
    st.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(P_m, q_v, A, b, [clarabel.ZeroConeT(m_orbs + 1), clarabel.PSDTriangleConeT(n)], st).solve()
    w_try = np.array(sol.z[1 : m_orbs + 1], dtype=np.float64)
    gam_lb = (L_lb_num / (float(p) * L_den)) ** 2
    E00 = np.diag([1.0] + [0.0] * n_dim)
    best_me, best_w = -1e9, None
    for alpha in (0.0, 1e-5, 5e-5, 1e-4, 2e-4, 5e-4, 1e-3, 2e-3, 5e-3):
        w_mix = (1.0 - alpha) * w_try + alpha / m_orbs
        M_d = sum(w_mix[k] * Qts[k] for k in range(m_orbs)) - gam_lb * E00
        me = np.linalg.eigvalsh(M_d)[0]
        if me > best_me:
            best_me, best_w = me, w_mix
    w_int = [int(round(best_w[k] * D_scale)) for k in range(m_orbs)]
    w_int[0] += D_scale - sum(w_int)
    M_d_int = sum((w_int[k] / D_scale) * Qts[k] for k in range(m_orbs)) - gam_lb * E00
    print(f"[{label}] Dual LB (L={L_lb_num/L_den}): min_eig={np.linalg.eigvalsh(M_d_int)[0]:+.4e}")

    # 2) Solve primal UB at L_ub_num maximizing min_eig(M)
    mu2_ub = (L_ub_num / (float(p) * L_den)) ** 2
    rows_u = []
    rhs_u = []
    r0 = np.zeros(ns + 1)
    r0[0] = 1.0
    rows_u.append(r0)
    rhs_u.append(1.0)
    for k in range(m_orbs):
        rk = np.zeros(ns + 1)
        rk[:ns] = svec(Qts[k])
        rows_u.append(rk)
        rhs_u.append(mu2_ub)
    svI = svec(np.eye(n))
    A_u = sp.vstack(
        [
            sp.csc_matrix(np.array(rows_u)),
            sp.hstack([-sp.eye(ns, format="csc"), sp.csc_matrix(svI.reshape(-1, 1))], format="csc"),
        ],
        format="csc",
    )
    b_u = np.concatenate([np.array(rhs_u), np.zeros(ns)])
    q_u = np.zeros(ns + 1)
    q_u[ns] = -1.0
    sol_u = clarabel.DefaultSolver(P_m, q_u, A_u, b_u, [clarabel.ZeroConeT(m_orbs + 1), clarabel.PSDTriangleConeT(n)], st).solve()
    M_ub = unsvec(sol_u.x[:ns], n)
    M_ub = 0.5 * (M_ub + M_ub.T)
    print(f"[{label}] Primal UB (L={L_ub_num/L_den}): status={sol_u.status}, min_eig={np.linalg.eigvalsh(M_ub)[0]:+.4e}")

    if n_dim == 8:
        # Symmetrize M_ub under J (coord 8 has J=-1, coords 0..7 have J=+1):
        # exact J-invariance makes <Qt_13, M> == <Qt_15, M> identically, leaving 20 eqs (M[0,0]=1 + 19 j_reps)!
        for i in range(8):
            M_ub[i, 8] = M_ub[8, i] = 0.0
        sym_pairs = [(i, j) for i in range(n) for j in range(i + 1) if not (i == 8 and j < 8)]
        use_orbs = list(j_reps)
    else:
        sym_pairs = [(i, j) for i in range(n) for j in range(i + 1)]
        use_orbs = list(range(m_orbs))
    n_eq = len(use_orbs) + 1
    C_raw = np.zeros((n_eq, len(sym_pairs)))
    C_raw[0, 0] = 1.0
    for r_i, k in enumerate(use_orbs):
        for ci_idx, (ii, jj) in enumerate(sym_pairs):
            C_raw[r_i + 1, ci_idx] = Qts[k][ii, jj] * (1.0 if ii == jj else 2.0)
    _, _, piv = la.qr(C_raw, pivoting=True, mode="economic")
    coords = [list(sym_pairs[int(idx)]) for idx in sorted(piv[:n_eq])]
    if [0, 0] not in coords:
        coords[0] = [0, 0]
    A_c = np.zeros((n_eq, n_eq))
    for cc, (ic, jc) in enumerate(coords):
        if ic == 0 and jc == 0:
            A_c[0, cc] = 1.0
        for r_i, k in enumerate(use_orbs):
            A_c[r_i + 1, cc] = Qts[k][ic, jc] * (1.0 if ic == jc else 2.0)
    if n_dim == 8:
        U_svd, s_svd, _ = np.linalg.svd(C_raw)
        print(f"[{label}] C_raw svals (last 3): {s_svd[-3:]}, nullvec:", np.round(U_svd[:, -1], 6))
    print(f"[{label}] {n_eq}-coord Neumann: cond={np.linalg.cond(A_c):.2f}, ||A^-1||_inf={np.linalg.norm(np.linalg.inv(A_c), np.inf):.4f}, min_eig(M_ub)={np.linalg.eigvalsh(M_ub)[0]:+.4e}")
    return {
        "L_lb_num": L_lb_num,
        "L_lb_den": L_den,
        "w_lb_int": [str(x) for x in w_int],
        "L_ub_num": L_ub_num,
        "L_ub_den": L_den,
        "coords": coords,
        "use_orbs": use_orbs,
        "M_ub_flat": pack_sym_int(M_ub, D_scale),
    }


t1_bracket = solve_t2_bracket(Qts_8, 8, 1673000, 1673100, "Thm1 Fix(T_19)")
t2_bracket = solve_t2_bracket(Qts_16, 16, 1669200, 1669300, "Thm2 Fix(T_19^2)")


def mul_mon(m1, m2):
    return tuple(sorted(m1 + m2))


# ==============================================================================
# Theorem 1c: Pure Global Degree-4 Positivstellensatz on Fix(T_19) (dim 8)
# Maximize t s.t. sum lam * m * d_k - sum b^T G b == 1, G_blk - t I >= 0, ||G|| bounded
# ==============================================================================
def solve_deg4_sign_sdp(q_all, d_dim, signs_d, L0_num, label):
    mons1 = [()] + [(i,) for i in range(d_dim)]
    mons2 = mons1 + [(i, j) for i in range(d_dim) for j in range(i, d_dim)]
    mons4 = sorted({mul_mon(a, b) for a in mons2 for b in mons2})

    def mon_sign(m):
        sp_, sj_ = 1, 1
        for idx in m:
            sp_ *= signs_d[idx][0]
            sj_ *= signs_d[idx][1]
        return (sp_, sj_)

    inv_mons4 = [m for m in mons4 if mon_sign(m) == (1, 1)]
    inv_idx = {m: i for i, m in enumerate(inv_mons4)}
    n_inv = len(inv_mons4)

    keys = [(1, 1), (1, -1)] if d_dim == 8 else [(1, 1), (1, -1), (-1, 1), (-1, -1)]
    blk2 = {k: [m for m in mons2 if mon_sign(m) == k] for k in keys}
    blk1 = {k: [m for m in mons1 if mon_sign(m) == k] for k in keys}

    qbar = {m: float(np.mean([q.get(m, 0.0) for q in q_all])) for m in mons2}
    qbar = {m: v for m, v in qbar.items() if abs(v) > 1e-13}
    d_reps = []
    for k in j_reps:
        dk = {m: q_all[k].get(m, 0.0) - qbar.get(m, 0.0) for m in mons2}
        dk = {m: v for m, v in dk.items() if abs(v) > 1e-13}
        d_reps.append(dk)

    # Homogenized max-margin formulation:
    # sum lam * m * d_k - sum b^T G b - g * sum l^T S1 l == c_val (const),
    # with Tr(sum G) + Tr(sum S1) = 1 (or c_val maximized with G - t I >= 0, S1 - t I >= 0!)
    # Even simpler & better: fix sum_k (Tr(G_k) + Tr(S1_k)) <= 100 and maximize t with
    #   R(...) == 1, G_k - t I >= 0, S1_k - t I >= 0!
    # Wait: maximizing c_val (the constant term) with G_k - I >= 0, S1_k - I >= 0 (or Tr bound)
    # guarantees HUGE minimum eigenvalues when we divide by c_val!
    # Exact formulation from Round 431/432:
    # Maximize c_val s.t.
    #   R(sum lam * m * d_k - sum G - g*sum S1) == c_val * 1
    #   G_k >= t_min * I  (using unit-trace normalization: sum Tr(G_k) + sum Tr(S1_k) == 1000,
    #   and maximize t_margin with c_val == 1? No, maximizing c_val with Tr <= 1 and G_k - 1e-3*I >= 0
    #   is identical to Round 432!)
    # Let's use Round 432's exact proven formulation:
    #   Variables: [lam, svec(G_k), svec(S1_k), c_val]
    #   Constraints:
    #     1) Polynomial identity: R(...) - c_val * e_const == 0
    #     2) Trace cap: sum Tr(G_k) + sum Tr(S1_k) == 1.0
    #     3) G_k - (1e-4)*I >= 0, S1_k - (1e-4)*I >= 0  (Wait: if sum Tr == 1 and sum dim ~ 170,
    #        average diagonal is ~ 1/170 = 5.8e-3, so G_k >= 0 and maximize min_eig? Even better:
    #        variables [lam, svec(G_k), svec(S1_k), c_val], maximize c_val with G_k >= eps_0*I, S1_k >= eps_0*I
    #        with eps_0 = 1e-4 for dim 16 or 1e-3 for dim 8!)
    p_even_m2 = blk2[(1, 1)] + blk2[(1, -1)]
    m2_idx = {m: i for i, m in enumerate(mons2)}
    rows_c, cols_c, vals_c = [], [], []
    col = 0
    lam_meta = []
    for di, dk in enumerate(d_reps):
        for m in p_even_m2:
            for pm, v in dk.items():
                iid = inv_idx.get(mul_mon(m, pm))
                if iid is not None:
                    rows_c.append(iid)
                    cols_c.append(col)
                    vals_c.append(v)
            lam_meta.append((di, m2_idx[m]))
            col += 1
    n_lam = col

    g_slices = {}
    tr_cols = []
    psd_specs = []
    for key in keys:
        ms = blk2[key]
        nb = len(ms)
        start = col
        for i in range(nb):
            for j in range(i + 1):
                mult = 1.0 if i == j else s2
                iid = inv_idx[mul_mon(ms[i], ms[j])]
                rows_c.append(iid)
                cols_c.append(col)
                vals_c.append(-mult)
                if i == j:
                    tr_cols.append(col)
                col += 1
        g_slices[key] = (start, col, nb)
        psd_specs.append((start, col, nb))

    s1_slices = {}
    if L0_num is not None:
        mu2 = (L0_num / (float(p) * 1000000.0)) ** 2
        g_poly = {m: -v for m, v in qbar.items()}
        g_poly[()] = g_poly.get((), 0.0) + mu2
        for key in keys:
            ms = blk1[key]
            nb = len(ms)
            start = col
            for i in range(nb):
                for j in range(i + 1):
                    mult = 1.0 if i == j else s2
                    mij = mul_mon(ms[i], ms[j])
                    for pm, gv in g_poly.items():
                        iid = inv_idx.get(mul_mon(mij, pm))
                        if iid is not None:
                            rows_c.append(iid)
                            cols_c.append(col)
                            vals_c.append(-mult * gv)
                    if i == j:
                        tr_cols.append(col)
                    col += 1
            s1_slices[key] = (start, col, nb)
            psd_specs.append((start, col, nb))

    # Last variable: c_val (maximize c_val)
    c_col = col
    rows_c.append(inv_idx[()])
    cols_c.append(c_col)
    vals_c.append(-1.0)
    col += 1
    n_vars = col

    # Equality 1: n_inv polynomial eqs (= 0)
    # Equality 2: sum Tr(G) + sum Tr(S1) == 1.0
    A_poly = sp.csc_matrix((vals_c, (rows_c, cols_c)), shape=(n_inv, n_vars))
    A_tr = sp.csc_matrix(([1.0] * len(tr_cols), ([0] * len(tr_cols), tr_cols)), shape=(1, n_vars))

    # PSD cones: G_k - eps_floor * I >= 0 (so every block is strictly PD!)
    eps_floor = 1e-3 if d_dim == 8 else 1e-5
    n_psd_total = sum(c1 - c0 for c0, c1, _ in psd_specs)
    psd_rows, psd_cols_sp, psd_vals = [], [], []
    b_psd_list = []
    r_off = 0
    cones = [clarabel.ZeroConeT(n_inv + 1)]
    for c0, c1, nb in psd_specs:
        cones.append(clarabel.PSDTriangleConeT(nb))
        svI = svec(np.eye(nb))
        for k_i in range(c1 - c0):
            psd_rows.append(r_off + k_i)
            psd_cols_sp.append(c0 + k_i)
            psd_vals.append(-1.0)
        b_psd_list.append(-eps_floor * svI)
        r_off += c1 - c0
    A_psd = sp.csc_matrix((psd_vals, (psd_rows, psd_cols_sp)), shape=(n_psd_total, n_vars))
    A = sp.vstack([A_poly, A_tr, A_psd], format="csc")
    b = np.concatenate([np.zeros(n_inv), [1.0]] + b_psd_list)
    P_m = sp.csc_matrix((n_vars, n_vars))
    q_v = np.zeros(n_vars)
    q_v[c_col] = -1.0

    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-11
    st.tol_gap_rel = 1e-11
    st.tol_feas = 1e-11
    t1 = time.time()
    sol = clarabel.DefaultSolver(P_m, q_v, A, b, cones, st).solve()
    x_sol = np.array(sol.x, dtype=np.float64)
    c_val = x_sol[c_col]
    scale = 1.0 / c_val
    print(f"[{label}] status={sol.status}, c_val={c_val:+.6e}, scale={scale:.2f} ({time.time()-t1:.2f}s)")
    assert c_val > 0

    lam_entries = []
    for idx_l, (di, mi) in enumerate(lam_meta):
        v_int = int(round(x_sol[idx_l] * scale * D_scale))
        if v_int != 0:
            lam_entries.append([di, mi, str(v_int)])

    G_blocks = {}
    for key in keys:
        c0, c1, nb = g_slices[key]
        M = unsvec(x_sol[c0:c1] * scale, nb)
        M = 0.5 * (M + M.T)
        print(f"  G_{key} ({nb}x{nb}): min_eig = {np.linalg.eigvalsh(M)[0]:+.4e}")
        G_blocks[f"{key[0]},{key[1]}"] = pack_sym_int(M, D_scale)

    S1_blocks = {}
    if L0_num is not None:
        for key in keys:
            c0, c1, nb = s1_slices[key]
            M = unsvec(x_sol[c0:c1] * scale, nb)
            M = 0.5 * (M + M.T)
            print(f"  S1_{key} ({nb}x{nb}): min_eig = {np.linalg.eigvalsh(M)[0]:+.4e}")
            S1_blocks[f"{key[0]},{key[1]}"] = pack_sym_int(M, D_scale)

    out = {
        "L_num": L0_num,
        "L_den": 1000000 if L0_num is not None else None,
        "lam_entries": lam_entries,
        "G_blocks": G_blocks,
        "S1_blocks": S1_blocks,
    }
    return out


t1_empty = solve_deg4_sign_sdp(q_all_8, 8, signs_16[:8], None, "Thm1c Empty Variety Fix(T_19)")
t2_putinar = solve_deg4_sign_sdp(q_all_16, 16, signs_16, 1900000, "Thm2c Global Putinar Fix(T_19^2) L0=1.90")

payload = {
    "p": p,
    "r": r,
    "D_scale": str(D_scale),
    "v0_col_idx": v0_col_idx,
    "col_indices_16": col_indices_16,
    "signs_16": signs_16,
    "j_reps": j_reps,
    "t1_bracket": t1_bracket,
    "t1_empty": t1_empty,
    "t2_bracket": t2_bracket,
    "t2_putinar": t2_putinar,
}
with open("round433/r433_canonical_payload.json", "w", encoding="utf-8") as f:
    json.dump(payload, f)
print(f"Saved round433/r433_canonical_payload.json cleanly in {time.time()-t0:.2f}s!")
