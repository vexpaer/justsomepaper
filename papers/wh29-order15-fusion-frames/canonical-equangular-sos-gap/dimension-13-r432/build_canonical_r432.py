import json
import time
import numpy as np
import scipy.sparse as sp
import scipy.linalg as la
import clarabel

t0 = time.time()
p = 13; inv2 = 7; r = 5
omega = np.exp(2j * np.pi * np.arange(p) / p)

def D_mat(a, b):
    M = np.zeros((p, p), dtype=np.complex128)
    base = (a * b * inv2) % p
    for x in range(p): M[(x + a) % p, x] = omega[(base + b * x) % p]
    return M

def build_cl(F):
    a, b, c, d = F[0][0]%p, F[0][1]%p, F[1][0]%p, F[1][1]%p
    inv_b = pow(b, -1, p)
    return np.array([[omega[(inv2*inv_b*(d*x*x - 2*x*y + a*y*y))%p]/np.sqrt(p) for y in range(p)] for x in range(p)])

U_Z_raw = build_cl([[0, 12], [1, 12]])
U_T = build_cl([[3, 3], [10, 6]])
U_J = build_cl([[0, 12], [1, 0]])
P0 = (np.eye(p) - U_Z_raw + U_Z_raw @ U_Z_raw) / 3.0

# Canonical V_0(13) via deterministic GS on cols 0..4 of P0
cols = []
for j in range(5):
    v = P0[:, j].copy()
    for u in cols: v -= np.vdot(u, v) * u
    cols.append(v / np.linalg.norm(v))
V0 = np.column_stack(cols)
UT_V0 = V0.conj().T @ U_T @ V0
UJ_V0 = V0.conj().T @ U_J @ V0.conj()

H_std = []
for k in range(1, r):
    d = np.zeros(r); d[:k] = 1.0; d[k] = -k; d /= np.linalg.norm(d)
    H_std.append(np.diag(d).astype(np.complex128))
for a in range(r):
    for b in range(a + 1, r):
        A = np.zeros((r, r), dtype=np.complex128); A[a, b] = A[b, a] = 1/np.sqrt(2)
        B = np.zeros((r, r), dtype=np.complex128); B[a, b] = -1j/np.sqrt(2); B[b, a] = 1j/np.sqrt(2)
        H_std.extend([A, B])

R_T = np.zeros((24, 24)); R_J = np.zeros((24, 24))
for j in range(24):
    MT = UT_V0 @ H_std[j] @ UT_V0.conj().T; MJ = UJ_V0 @ H_std[j].conj() @ UJ_V0.conj().T
    for i in range(24):
        R_T[i, j] = np.trace(H_std[i] @ MT).real; R_J[i, j] = np.trace(H_std[i] @ MJ).real

G_24 = [np.linalg.matrix_power(R_T, t) for t in range(4)] + [R_J @ np.linalg.matrix_power(R_T, t) for t in range(4)]
P_A1 = sum(G_24)/8; P_A2 = (sum(G_24[:4])-sum(G_24[4:]))/8
P_B1 = (G_24[0]-G_24[1]+G_24[2]-G_24[3]+G_24[4]-G_24[5]+G_24[6]-G_24[7])/8
P_B2 = (G_24[0]-G_24[1]+G_24[2]-G_24[3]-G_24[4]+G_24[5]-G_24[6]+G_24[7])/8
P_Ep = (G_24[0]-G_24[2]+G_24[4]-G_24[6])/4

def det_gs(P_mat, dim_exp):
    cs = []; idx_l = []
    for j in range(24):
        v = P_mat[:, j].copy()
        for u in cs: v -= np.dot(u, v) * u
        nrm = np.linalg.norm(v)
        if nrm > 0.1:
            cs.append(v / nrm); idx_l.append(j)
            if len(cs) == dim_exp: break
    return np.column_stack(cs), idx_l

B_A1, idx_A1 = det_gs(P_A1, 5)
B_A2, idx_A2 = det_gs(P_A2, 1)
B_B1, idx_B1 = det_gs(P_B1, 3)
B_B2, idx_B2 = det_gs(P_B2, 3)
B_Ep, idx_Ep = det_gs(P_Ep, 6)
Q_24 = np.hstack([B_A1, B_A2, B_B1, B_B2, B_Ep, R_T @ B_Ep])

# Orbits
seen = set(); orbs = []
for a in range(p):
    for b in range(p):
        if (a, b) == (0, 0) or (a, b) in seen: continue
        orb = []; cur = (a, b)
        for _ in range(3):
            for sgn in (1, -1):
                pt = ((sgn*cur[0])%p, (sgn*cur[1])%p)
                if pt not in seen: seen.add(pt); orb.append(pt)
            cur = ((-cur[1])%p, (cur[0]-cur[1])%p)
        orbs.append(orb)
pt2orb = {pt: idx for idx, orb in enumerate(orbs) for pt in orb}
T_2 = np.array([[3, 3], [10, 6]]); J_2 = np.array([[0, 1], [1, 0]])
d4_reps = []; seen_o = set()
for o in range(28):
    if o in seen_o: continue
    d4_reps.append(o); pt0 = np.array(orbs[o][0])
    for jp in (0, 1):
        for tp in range(4):
            M = np.linalg.matrix_power(T_2, tp)
            if jp: M = J_2 @ M
            seen_o.add(pt2orb[tuple((M @ pt0) % p)])

# Build 25x25 Qt matrices in H_adapt basis (consistent across t=2 and t=4!)
H_adapt = [sum(Q_24[i, j] * H_std[i] for i in range(24)) for j in range(24)]
I_r = np.eye(r, dtype=np.complex128) / r
Qts = []; q_all = []
for o_idx in range(28):
    Du = V0.conj().T @ D_mat(*orbs[o_idx][0]) @ V0
    c0 = np.trace(I_r @ Du)
    a = np.array([np.trace(B @ Du) for B in H_adapt], dtype=np.complex128)
    cr, ci = c0.real, c0.imag; ar, ai = a.real, a.imag
    Q = np.outer(ar, ar) + np.outer(ai, ai); l = cr*ar + ci*ai; d = float(cr*cr + ci*ci)
    Qt = np.zeros((25, 25))
    Qt[0, 0] = d; Qt[0, 1:] = Qt[1:, 0] = l; Qt[1:, 1:] = Q
    Qts.append(Qt)
    pd = {(): d}
    for i in range(24):
        if abs(l[i]) > 1e-13: pd[(i,)] = float(2*l[i])
    for i in range(24):
        for j in range(i, 24):
            v = float(Q[i, j] if i == j else 2*Q[i, j])
            if abs(v) > 1e-13: pd[(i, j)] = v
    q_all.append(pd)

# ==============================================================================
# PART 1: Tight t=2 Bracket (L_lb = 1.582870, L_ub = 1.582875)
# ==============================================================================
n25 = 25; ns25 = n25*(n25+1)//2; s2 = np.sqrt(2.0)
def svec(M):
    return np.array([M[i,j]*(1.0 if i==j else s2) for i in range(M.shape[0]) for j in range(i+1)])
def unsvec(v, n):
    M = np.zeros((n, n)); inv_s2 = 1.0 / np.sqrt(2.0)
    for i in range(n):
        for j in range(i + 1):
            val = v[i*(i+1)//2 + j]
            if i == j: M[i, i] = val
            else: M[i, j] = M[j, i] = val * inv_s2
    return M

# 1a) Dual LB at L_lb = 1.582870: max t s.t. sum w_k Qt_k - gam_lb E00 - t I >= 0, sum w_k = 1
L_lb_num, L_lb_den = 1582870, 1000000
gam_lb = (L_lb_num / (13.0 * L_lb_den)) ** 2
# Vars: [w_0..w_27, t] (29 vars)
A_eq_1a = sp.csc_matrix(np.array([[1.0]*28 + [0.0]]))
b_eq_1a = np.array([1.0])
svI25 = svec(np.eye(25))
A_psd_1a_cols = [-svec(Qts[k]) for k in range(28)] + [svI25]
A_psd_1a = sp.csc_matrix(np.column_stack(A_psd_1a_cols))
b_psd_1a = -gam_lb * svec(np.diag([1.0] + [0.0]*24))
A_1a = sp.vstack([A_eq_1a, A_psd_1a], format='csc')
b_1a = np.concatenate([b_eq_1a, b_psd_1a])
P_1a = sp.csc_matrix((29, 29)); q_1a = np.zeros(29); q_1a[28] = -1.0
st_fast = clarabel.DefaultSettings(); st_fast.verbose = False
st_fast.tol_gap_abs = 1e-12; st_fast.tol_gap_rel = 1e-12; st_fast.tol_feas = 1e-12
sol_1a = clarabel.DefaultSolver(P_1a, q_1a, A_1a, b_1a, [clarabel.ZeroConeT(1), clarabel.PSDTriangleConeT(25)], st_fast).solve()
w_lb = sol_1a.x[:28]
M_dual_1a = sum(w_lb[k]*Qts[k] for k in range(28)) - gam_lb * np.diag([1.0]+[0.0]*24)
print(f"Thm1a Dual LB (L={L_lb_num/L_lb_den}): status={sol_1a.status}, min_eig={np.linalg.eigvalsh(M_dual_1a)[0]:+.4e}")

# 1b) Primal UB at L_ub = 1.582875: max t s.t. M - t I >= 0, M[0,0]=1, <Qt_k, M> = mu2_ub
L_ub_num, L_ub_den = 1582875, 1000000
mu2_ub = (L_ub_num / (13.0 * L_ub_den)) ** 2
# Vars: [svec(M), t] (326 vars)
rows_1b = []; rhs_1b = []
r0 = np.zeros(ns25 + 1); r0[0] = 1.0; rows_1b.append(r0); rhs_1b.append(1.0)
for k in range(28):
    rk = np.zeros(ns25 + 1); rk[:ns25] = svec(Qts[k]); rows_1b.append(rk); rhs_1b.append(mu2_ub)
A_eq_1b = sp.csc_matrix(np.array(rows_1b))
A_psd_1b = sp.hstack([-sp.eye(ns25, format='csc'), sp.csc_matrix(svI25.reshape(-1, 1))], format='csc')
A_1b = sp.vstack([A_eq_1b, A_psd_1b], format='csc')
b_1b = np.concatenate([np.array(rhs_1b), np.zeros(ns25)])
P_1b = sp.csc_matrix((ns25 + 1, ns25 + 1)); q_1b = np.zeros(ns25 + 1); q_1b[ns25] = -1.0
sol_1b = clarabel.DefaultSolver(P_1b, q_1b, A_1b, b_1b, [clarabel.ZeroConeT(29), clarabel.PSDTriangleConeT(25)], st_fast).solve()
M_ub = unsvec(sol_1b.x[:ns25], 25); M_ub = 0.5*(M_ub + M_ub.T)
print(f"Thm1b Primal UB (L={L_ub_num/L_ub_den}): status={sol_1b.status}, min_eig={np.linalg.eigvalsh(M_ub)[0]:+.4e}")

# Select 29 well-conditioned symmetric coordinates for Neumann inverse in H_adapt basis!
sym_pairs = [(i, j) for i in range(25) for j in range(i + 1)]
C_raw = np.zeros((29, len(sym_pairs)))
C_raw[0, 0] = 1.0
for k in range(28):
    for c_idx, (i, j) in enumerate(sym_pairs):
        C_raw[k + 1, c_idx] = Qts[k][i, j] * (1.0 if i == j else 2.0)
_, _, piv29 = la.qr(C_raw, pivoting=True, mode='economic')
coords29 = [list(sym_pairs[int(idx)]) for idx in sorted(piv29[:29])]
if [0, 0] not in coords29:
    coords29[0] = [0, 0]
A29 = np.zeros((29, 29))
for col_c, (ic, jc) in enumerate(coords29):
    if ic == 0 and jc == 0: A29[0, col_c] = 1.0
    for k in range(28): A29[k + 1, col_c] = Qts[k][ic, jc] * (1.0 if ic == jc else 2.0)
print(f"Thm1b 29-coord Neumann matrix: cond={np.linalg.cond(A29):.2f}, ||A29^-1||_inf={np.linalg.norm(np.linalg.inv(A29), np.inf):.4f}")

# ==============================================================================
# PART 2: Sharpened Global Putinar Degree-4 Refutation at L_0 = 1.790000
# ==============================================================================
def csp(M):
    perm = [int(np.argmax(np.abs(M[i, :]))) for i in range(24)]
    return perm, [1 if M[i, perm[i]] > 0 else -1 for i in range(24)]
pT, sT = csp(Q_24.T @ R_T @ Q_24); pJ, sJ = csp(Q_24.T @ R_J @ Q_24)
def comp(p1, s1, p2, s2): return [p2[p1[i]] for i in range(24)], [s1[i]*s2[p1[i]] for i in range(24)]
T_pows = [(list(range(24)), [1]*24)]
for _ in range(3): T_pows.append(comp(*T_pows[-1], pT, sT))
D4_sp = list(T_pows) + [comp(pJ, sJ, tp, ts) for tp, ts in T_pows]
def app(m, perm, sgn):
    if not m: return (), 1
    out = []; s = 1
    for i in m: out.append(perm[i]); s *= sgn[i]
    out.sort(); return tuple(out), s
def mul_mon(m1, m2): return tuple(sorted(m1 + m2))
mons1 = [()] + [(i,) for i in range(24)]
mons2 = mons1 + [(i, j) for i in range(24) for j in range(i, 24)]
mons4 = sorted({mul_mon(a, b) for a in mons2 for b in mons2})
m1_idx = {m: i for i, m in enumerate(mons1)}; m2_idx = {m: i for i, m in enumerate(mons2)}
mon4_to_inv = {}; inv_reps = []; seen_m4 = set()
for m in mons4:
    if m in seen_m4: continue
    om = {}; van = False
    for perm, sgn in D4_sp:
        gm, gs = app(m, perm, sgn)
        if gm in om:
            if om[gm] != gs: van = True
        else: om[gm] = gs
    for gm in om: seen_m4.add(gm)
    if not van:
        idx = len(inv_reps); inv_reps.append(m)
        for gm, gs in om.items(): mon4_to_inv[gm] = (idx, gs)
n_inv = len(inv_reps)

chars_1d = {"A1":[1,1,1,1,1,1,1,1],"A2":[1,1,1,1,-1,-1,-1,-1],"B1":[1,-1,1,-1,1,-1,1,-1],"B2":[1,-1,1,-1,-1,1,-1,1],"E":[1,0,-1,0,1,0,-1,0]}
def build_irrep_bases(mons_list, idx_map):
    seen_m = set(); orbs_m = []
    for m in mons_list:
        if m in seen_m: continue
        cur = {app(m, perm, sgn)[0] for perm, sgn in D4_sp}
        seen_m |= cur; orbs_m.append(sorted(cur))
    bases = {k: [] for k in chars_1d}
    for om in orbs_m:
        for name, ch in chars_1d.items():
            vecs = []
            for m in om:
                d = {}
                for gi, (perm, sgn) in enumerate(D4_sp):
                    if ch[gi] == 0: continue
                    gm, gs = app(m, perm, sgn)
                    d[idx_map[gm]] = d.get(idx_map[gm], 0.0) + ch[gi] * gs
                d = {k: v for k, v in d.items() if abs(v) > 1e-12}
                if not d: continue
                nrm = np.sqrt(sum(v*v for v in d.values()))
                d = {k: v / nrm for k, v in d.items()}
                for u in vecs:
                    ip = sum(d.get(k, 0.0)*v for k, v in u.items())
                    for k, v in u.items(): d[k] = d.get(k, 0.0) - ip * v
                d = {k: v for k, v in d.items() if abs(v) > 1e-11}
                if d:
                    nrm = np.sqrt(sum(v*v for v in d.values()))
                    vecs.append({k: v / nrm for k, v in d.items()})
            bases[name].extend(vecs)
    return bases
blk2 = build_irrep_bases(mons2, m2_idx); blk1 = build_irrep_bases(mons1, m1_idx)

qbar = {}
for pd in q_all:
    for m, v in pd.items(): qbar[m] = qbar.get(m, 0.0) + v / 28.0
qbar = {m: v for m, v in qbar.items() if abs(v) > 1e-13}
d_reps = []
for o_idx in d4_reps:
    dd = {}
    for m in set(q_all[o_idx]) | set(qbar):
        v = q_all[o_idx].get(m, 0.0) - qbar.get(m, 0.0)
        if abs(v) > 1e-13: dd[m] = v
    d_reps.append(dd)

A_psd2_blocks = []; cone2_sizes = []
for name in ("A1", "A2", "B1", "B2", "E"):
    vecs = blk2[name]; nb = len(vecs); cone2_sizes.append(nb)
    rl, cl, vl = [], [], []
    for a in range(nb):
        va = vecs[a]
        for b in range(a + 1):
            vb = vecs[b]; acc = {}
            for ii, wi in va.items():
                mi = mons2[ii]
                for jj, wj in vb.items():
                    info = mon4_to_inv.get(mul_mon(mi, mons2[jj]))
                    if info is not None: acc[info[0]] = acc.get(info[0], 0.0) + wi * wj * info[1]
            pos = a*(a+1)//2 + b; sc = -1.0 if a == b else -s2
            for iid, val in acc.items():
                if abs(val) > 1e-13: rl.append(pos); cl.append(iid); vl.append(sc * val)
    A_psd2_blocks.append(sp.csc_matrix((vl, (rl, cl)), shape=(nb*(nb+1)//2, n_inv)))
A_psd2_all = sp.vstack(A_psd2_blocks, format='csc')

L_num, L_den = 1790000, 1000000
mu2 = (L_num / (13.0 * L_den)) ** 2
g_poly = {m: -v for m, v in qbar.items()}; g_poly[()] = g_poly.get((), 0.0) + mu2
A_loc1_blocks = []; cone1_sizes = []
for name in ("A1", "A2", "B1", "B2", "E"):
    vecs = blk1[name]; nb = len(vecs); cone1_sizes.append(nb)
    rl, cl, vl = [], [], []
    for a in range(nb):
        va = vecs[a]
        for b in range(a + 1):
            vb = vecs[b]; acc = {}
            for ii, wi in va.items():
                mi = mons1[ii]
                for jj, wj in vb.items():
                    mij = mul_mon(mi, mons1[jj])
                    for pm, gc in g_poly.items():
                        info = mon4_to_inv.get(mul_mon(mij, pm))
                        if info is not None: acc[info[0]] = acc.get(info[0], 0.0) + wi * wj * gc * info[1]
            pos = a*(a+1)//2 + b; sc = -1.0 if a == b else -s2
            for iid, val in acc.items():
                if abs(val) > 1e-13: rl.append(pos); cl.append(iid); vl.append(sc * val)
    A_loc1_blocks.append(sp.csc_matrix((vl, (rl, cl)), shape=(nb*(nb+1)//2, n_inv)))
A_loc1_all = sp.vstack(A_loc1_blocks, format='csc')

eq_rows = []; eq_meta = []; rhs = [1.0]
r0 = np.zeros(n_inv); r0[mon4_to_inv[()][0]] = 1.0; eq_rows.append(r0); eq_meta.append((-1, -1))
for d_i, dd in enumerate(d_reps):
    for m_i, m in enumerate(mons2):
        rv = np.zeros(n_inv); nz = False
        for pm, c in dd.items():
            info = mon4_to_inv.get(mul_mon(m, pm))
            if info is not None: rv[info[0]] += c * info[1]; nz = True
        if nz: eq_rows.append(rv); rhs.append(0.0); eq_meta.append((d_i, m_i))
A_eq = np.array(eq_rows); b_eq = np.array(rhs)
_, R_qr, piv = la.qr(A_eq.T, pivoting=True, mode='economic')
diag_R = np.abs(np.diag(R_qr))
rk = int(np.sum(diag_R > 1e-10 * diag_R[0]))
keep_rows = np.sort(piv[:rk])
if 0 not in keep_rows: keep_rows[0] = 0
A_eq_sp = sp.csc_matrix(A_eq[keep_rows, :]); b_eq_sp = b_eq[keep_rows]

svI_2 = np.concatenate([np.array([1.0 if i==j else 0.0 for i in range(nb) for j in range(i+1)]) for nb in cone2_sizes])
svI_1 = np.concatenate([np.array([1.0 if i==j else 0.0 for i in range(nb) for j in range(i+1)]) for nb in cone1_sizes])
svI_vec = np.concatenate([svI_2, svI_1])

# Strict-interior dual shift eps_shift = 2.0e-8 on all 5 G blocks (since t_max ~ 2.2e-6)
eps_shift = 2.0e-8
q = np.zeros(n_inv + 1)
q[:n_inv] = eps_shift * (A_psd2_all.T @ svI_2)
q[n_inv] = -1.0

all_cones = cone2_sizes + cone1_sizes
A_psd_tot = sp.vstack([A_psd2_all, A_loc1_all], format='csc')
A_top = sp.hstack([A_eq_sp, sp.csc_matrix((rk, 1))], format='csc')
A_bot = sp.hstack([A_psd_tot, sp.csc_matrix(svI_vec.reshape(-1, 1))], format='csc')
A_mat = sp.vstack([A_top, A_bot], format='csc')
b_vec = np.concatenate([b_eq_sp, np.zeros(A_psd_tot.shape[0])])
P = sp.csc_matrix((n_inv + 1, n_inv + 1))
cones = [clarabel.ZeroConeT(rk)] + [clarabel.PSDTriangleConeT(nb) for nb in all_cones]
st = clarabel.DefaultSettings()
st.verbose = False; st.time_limit = 260.0; st.max_iter = 45
st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-11; st.tol_feas = 1e-11
sol = clarabel.DefaultSolver(P, q, A_mat, b_vec, cones, st).solve()
print(f"\n=== STRICT-INTERIOR GLOBAL PUTINAR [0, {L_num/L_den:.6f}] ===")
print(f"status={sol.status}, obj={sol.obj_val:+.10e}, elapsed={time.time()-t0:.1f}s")

z = np.array(sol.z); scale = -1.0 / z[0]
z_eff = z.copy(); z_eff[rk:rk+len(svI_2)] += eps_shift * svI_2
res_vec = A_mat[:, :n_inv].T @ (z_eff * scale)
print(f"scale = {scale:.4f}, max poly residual = {np.max(np.abs(res_vec)):.4e}")

pos = rk; G_mats = {}; S1_mats = {}
for name, nb in zip(("A1", "A2", "B1", "B2", "E"), cone2_sizes):
    sz = nb*(nb+1)//2; M = unsvec(z_eff[pos:pos+sz]*scale, nb); M = 0.5*(M + M.T)
    G_mats[name] = M; pos += sz
    print(f"  G_{name:2s} ({nb:2d}x{nb:2d}): min_eig = {np.linalg.eigvalsh(M)[0]:+.4e}")
for name, nb in zip(("A1", "A2", "B1", "B2", "E"), cone1_sizes):
    sz = nb*(nb+1)//2; M = unsvec(z_eff[pos:pos+sz]*scale, nb); M = 0.5*(M + M.T)
    S1_mats[name] = M; pos += sz
    print(f"  S1_{name:2s} ({nb:2d}x{nb:2d}): min_eig = {np.linalg.eigvalsh(M)[0]:+.4e}")

D_scale = 10**12
lam_entries = []
for row_pos in range(1, rk):
    orig_idx = int(keep_rows[row_pos])
    d_i, m_i = eq_meta[orig_idx]
    val = int(round((z_eff[row_pos] * scale) * D_scale))
    if val != 0:
        lam_entries.append([d_i, m_i, str(val)])

payload = {
    "p": 13, "r": 5, "D_scale": str(D_scale),
    "sgn_Z": 1, "sgn_T": 1, "sgn_J": 1,
    "chosen_cols": [0, 1, 2, 3, 4],
    "Q24_cols": {"A1": idx_A1, "A2": idx_A2, "B1": idx_B1, "B2": idx_B2, "Ep": idx_Ep},
    "orbit_reps": [list(orb[0]) for orb in orbs],
    "d4_reps": [int(o) for o in d4_reps],
    "t1": {
        "L_lb_num": L_lb_num, "L_lb_den": L_lb_den,
        "w_lb_int": [str(int(round(v * D_scale))) for v in w_lb],
        "L_ub_num": L_ub_num, "L_ub_den": L_ub_den,
        "coords29": coords29,
        "M_ub_flat": [str(int(round(M_ub[i, j] * D_scale))) for i in range(25) for j in range(i + 1)],
    },
    "t2": {
        "L_num": L_num, "L_den": L_den,
        "lam_entries": lam_entries,
        "G_blocks": {
            name: [str(int(round(G_mats[name][i, j] * D_scale))) for i in range(G_mats[name].shape[0]) for j in range(i + 1)]
            for name in ("A1", "A2", "B1", "B2", "E")
        },
        "S1_blocks": {
            name: [str(int(round(S1_mats[name][i, j] * D_scale))) for i in range(S1_mats[name].shape[0]) for j in range(i + 1)]
            for name in ("A1", "A2", "B1", "B2", "E")
        },
    },
}
with open("r432_canonical_payload.json", "w") as f:
    json.dump(payload, f)
print(f"\nSaved r432_canonical_payload.json ({len(lam_entries)} multipliers)!")
