import json
import time
import numpy as np
import scipy.sparse as sp
import scipy.linalg as la
import clarabel

t0 = time.time()
p = 13; inv2 = 7
omega = np.exp(2j * np.pi * np.arange(p) / p)
def D_mat(a, b):
    M = np.zeros((p, p), dtype=np.complex128)
    base = (a * b * inv2) % p
    for x in range(p): M[(x + a) % p, x] = omega[(base + b * x) % p]
    return M
D10, D01 = D_mat(1, 0), D_mat(0, 1)
def find_clifford(F):
    a, b, c, d = F[0][0]%p, F[0][1]%p, F[1][0]%p, F[1][1]%p
    T1, T2 = D_mat(a, c), D_mat(b, d); inv_b = pow(b, -1, p)
    for sgn in (1, -1):
        cand = np.zeros((p, p), dtype=np.complex128)
        for x in range(p):
            for y in range(p):
                cand[x, y] = omega[(sgn * inv2 * inv_b * (d*x*x - 2*x*y + a*y*y)) % p] / np.sqrt(p)
        if np.max(np.abs(cand @ D10 @ cand.conj().T - T1)) < 1e-10 and np.max(np.abs(cand @ D01 @ cand.conj().T - T2)) < 1e-10:
            return cand, sgn
    raise RuntimeError("not found")

# Deterministic canonical construction (reproducible in zero-float verifier!)
U_Z_raw, sgn_Z = find_clifford([[0, 12], [1, 12]])
U3_raw = np.linalg.matrix_power(U_Z_raw, 3)
print(f"U_Z: sgn={sgn_Z}, U3_raw[0,0]={U3_raw[0,0]:.6f}")
U_Z = U_Z_raw * np.exp(-1j * np.angle(U3_raw[0, 0]) / 3.0)
assert np.max(np.abs(np.linalg.matrix_power(U_Z, 3) - np.eye(p))) < 1e-12

U_T, sgn_T = find_clifford([[3, 3], [10, 6]])
U_J, sgn_J = find_clifford([[0, 12], [1, 0]])
print(f"U_T: sgn={sgn_T}, U_J: sgn={sgn_J}")

w3 = np.exp(2j * np.pi / 3.0)
for k in range(3):
    Pk = (np.eye(p) + (w3**(-k))*U_Z + (w3**(-2*k))*(U_Z @ U_Z)) / 3.0
    if round(np.trace(Pk).real) == 5: P0 = Pk; best_k = k; break

# Deterministic Gram-Schmidt on columns of P0 for V0 (so zero-float verifier reproduces V0 EXACTLY!)
cols = []; chosen_cols = []
for j in range(p):
    v = P0[:, j].copy()
    for u in cols: v -= np.vdot(u, v) * u
    nrm = np.linalg.norm(v)
    if nrm > 0.1:
        cols.append(v / nrm); chosen_cols.append(j)
        if len(cols) == 5: break
V0 = np.column_stack(cols)
print(f"Canonical V_0(13): best_k={best_k}, chosen_cols={chosen_cols}")

UT_V0 = V0.conj().T @ U_T @ V0
UJ_V0 = V0.conj().T @ U_J @ V0.conj()
assert np.max(np.abs(UT_V0.conj().T @ UT_V0 - np.eye(5))) < 1e-12
assert np.max(np.abs(UJ_V0.conj().T @ UJ_V0 - np.eye(5))) < 1e-12

r = 5; H_std = []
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

# Deterministic Gram-Schmidt on columns of each projector (so zero-float verifier reproduces Q_24 EXACTLY!)
def det_gs(P_mat, dim_exp):
    cs = []; idx_l = []
    for j in range(24):
        v = P_mat[:, j].copy()
        for u in cs: v -= np.dot(u, v) * u
        nrm = np.linalg.norm(v)
        if nrm > 0.1:
            cs.append(v / nrm); idx_l.append(j)
            if len(cs) == dim_exp: break
    assert len(cs) == dim_exp
    return np.column_stack(cs), idx_l

B_A1, idx_A1 = det_gs(P_A1, 5)
B_A2, idx_A2 = det_gs(P_A2, 1)
B_B1, idx_B1 = det_gs(P_B1, 3)
B_B2, idx_B2 = det_gs(P_B2, 3)
B_Ep, idx_Ep = det_gs(P_Ep, 6)
Q_24 = np.hstack([B_A1, B_A2, B_B1, B_B2, B_Ep, R_T @ B_Ep])
assert np.max(np.abs(Q_24.T @ Q_24 - np.eye(24))) < 1e-12
print(f"Deterministic Q_24 cols: A1={idx_A1}, A2={idx_A2}, B1={idx_B1}, B2={idx_B2}, Ep={idx_Ep}")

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
m1_idx = {m: i for i, m in enumerate(mons1)}
m2_idx = {m: i for i, m in enumerate(mons2)}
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

chars_1d = {
    "A1": [1,1,1,1, 1,1,1,1], "A2": [1,1,1,1,-1,-1,-1,-1],
    "B1": [1,-1,1,-1, 1,-1,1,-1], "B2": [1,-1,1,-1,-1, 1,-1, 1],
    "E":  [1, 0,-1, 0, 1, 0,-1, 0],
}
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

blk2 = build_irrep_bases(mons2, m2_idx)
blk1 = build_irrep_bases(mons1, m1_idx)

H_adapt = [sum(Q_24[i, j] * H_std[i] for i in range(24)) for j in range(24)]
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

I_r = np.eye(r, dtype=np.complex128) / r
q_all = []
for o_idx in range(28):
    Du = V0.conj().T @ D_mat(*orbs[o_idx][0]) @ V0
    c0 = np.trace(I_r @ Du)
    a = np.array([np.trace(B @ Du) for B in H_adapt], dtype=np.complex128)
    cr, ci = c0.real, c0.imag; ar, ai = a.real, a.imag
    Q = np.outer(ar, ar) + np.outer(ai, ai); l = cr*ar + ci*ai; d = float(cr*cr + ci*ci)
    pd = {(): d}
    for i in range(24):
        if abs(l[i]) > 1e-13: pd[(i,)] = float(2*l[i])
    for i in range(24):
        for j in range(i, 24):
            v = float(Q[i, j] if i == j else 2*Q[i, j])
            if abs(v) > 1e-13: pd[(i, j)] = v
    q_all.append(pd)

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

sqrt2 = np.sqrt(2.0)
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
            pos = a*(a+1)//2 + b; sc = -1.0 if a == b else -sqrt2
            for iid, val in acc.items():
                if abs(val) > 1e-13: rl.append(pos); cl.append(iid); vl.append(sc * val)
    A_psd2_blocks.append(sp.csc_matrix((vl, (rl, cl)), shape=(nb*(nb+1)//2, n_inv)))
A_psd2_all = sp.vstack(A_psd2_blocks, format='csc')

L_num, L_den = 1732100, 1000000
mu2 = (L_num / (13.0 * L_den)) ** 2
g_poly = {m: -v for m, v in qbar.items()}
g_poly[()] = g_poly.get((), 0.0) + mu2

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
                        if info is not None:
                            acc[info[0]] = acc.get(info[0], 0.0) + wi * wj * gc * info[1]
            pos = a*(a+1)//2 + b; sc = -1.0 if a == b else -sqrt2
            for iid, val in acc.items():
                if abs(val) > 1e-13: rl.append(pos); cl.append(iid); vl.append(sc * val)
    A_loc1_blocks.append(sp.csc_matrix((vl, (rl, cl)), shape=(nb*(nb+1)//2, n_inv)))
A_loc1_all = sp.vstack(A_loc1_blocks, format='csc')

eq_rows = []; eq_meta = []
r0 = np.zeros(n_inv); r0[mon4_to_inv[()][0]] = 1.0
eq_rows.append(r0); rhs = [1.0]; eq_meta.append((-1, -1))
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
A_eq_sp = sp.csc_matrix(A_eq[keep_rows, :])
b_eq_sp = b_eq[keep_rows]

# Strict-interior dual shift eps = 2e-7 on all 5 G blocks!
# Adding q_y = eps * (A_psd2_all^T @ svI_2) shifts dual G_chi -> Z_{2,chi} + eps * I_chi!
svI_2 = np.concatenate([np.array([1.0 if i==j else 0.0 for i in range(nb) for j in range(i+1)]) for nb in cone2_sizes])
svI_1 = np.concatenate([np.array([1.0 if i==j else 0.0 for i in range(nb) for j in range(i+1)]) for nb in cone1_sizes])
svI_vec = np.concatenate([svI_2, svI_1])

eps_shift = 2.0e-7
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
st.verbose = True; st.time_limit = 300.0; st.max_iter = 45
st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-11; st.tol_feas = 1e-11
sol = clarabel.DefaultSolver(P, q, A_mat, b_vec, cones, st).solve()
print(f"\n=== STRICT-INTERIOR GLOBAL PUTINAR [0, {L_num/L_den:.6f}] ===")
print(f"status={sol.status}, obj={sol.obj_val:+.10e}, elapsed={time.time()-t0:.2f}s")

z = np.array(sol.z)
scale = -1.0 / z[0]
# Effective dual vector with shift absorbed into z_G:
z_eff = z.copy()
z_eff[rk:rk+len(svI_2)] += eps_shift * svI_2
res_vec = A_mat[:, :n_inv].T @ (z_eff * scale)
print(f"scale = {scale:.4f}, max poly residual = {np.max(np.abs(res_vec)):.4e}, L2 res = {np.linalg.norm(res_vec):.4e}")

def unsvec(v, n):
    M = np.zeros((n, n)); inv_s2 = 1.0 / np.sqrt(2.0)
    for i in range(n):
        for j in range(i + 1):
            val = v[i*(i+1)//2 + j]
            if i == j: M[i, i] = val
            else: M[i, j] = M[j, i] = val * inv_s2
    return M

pos = rk
G_mats = {}; S1_mats = {}
for name, nb in zip(("A1", "A2", "B1", "B2", "E"), cone2_sizes):
    sz = nb*(nb+1)//2
    M = unsvec(z_eff[pos:pos+sz] * scale, nb); M = 0.5*(M + M.T)
    G_mats[name] = M; pos += sz
    eigs = np.linalg.eigvalsh(M)
    print(f"  G_{name:2s} ({nb:2d}x{nb:2d}): min_eig = {eigs[0]:+.4e}, max_eig = {eigs[-1]:.4e}")
for name, nb in zip(("A1", "A2", "B1", "B2", "E"), cone1_sizes):
    sz = nb*(nb+1)//2
    M = unsvec(z_eff[pos:pos+sz] * scale, nb); M = 0.5*(M + M.T)
    S1_mats[name] = M; pos += sz
    eigs = np.linalg.eigvalsh(M)
    print(f"  S1_{name:2s} ({nb:2d}x{nb:2d}): min_eig = {eigs[0]:+.4e}, max_eig = {eigs[-1]:.4e}")

# Save full canonical payload for zero-float verifier!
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
    "L_num": L_num, "L_den": L_den,
    "sgn_Z": int(sgn_Z), "sgn_T": int(sgn_T), "sgn_J": int(sgn_J),
    "best_k": int(best_k),
    "chosen_cols": [int(c) for c in chosen_cols],
    "Q24_cols": {"A1": idx_A1, "A2": idx_A2, "B1": idx_B1, "B2": idx_B2, "Ep": idx_Ep},
    "orbit_reps": [list(orb[0]) for orb in orbs],
    "d4_reps": [int(o) for o in d4_reps],
    "lam_entries": lam_entries,
    "G_blocks": {
        name: [str(int(round(G_mats[name][i, j] * D_scale))) for i in range(G_mats[name].shape[0]) for j in range(i + 1)]
        for name in ("A1", "A2", "B1", "B2", "E")
    },
    "S1_blocks": {
        name: [str(int(round(S1_mats[name][i, j] * D_scale))) for i in range(S1_mats[name].shape[0]) for j in range(i + 1)]
        for name in ("A1", "A2", "B1", "B2", "E")
    },
}
with open("r431_canonical_payload.json", "w") as f:
    json.dump(payload, f)
print(f"\nSaved r431_canonical_payload.json ({len(lam_entries)} multipliers)!")
