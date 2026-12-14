#!/usr/bin/env python3
"""
Independent symbolic & 60-digit mpmath verification for Round 18:
Asymptotic Rank and Asymptotic SLOCC Irreversibility for All Five
Exceptional Simple Lie Algebras (G2, F4, E6, E7, E8) via Long-Root
Parabolic Tight-Block Geometry.
"""

import numpy as np
from collections import Counter
from fractions import Fraction
import mpmath as mp

mp.mp.dps = 60

# ==============================================================================
# 1. Construct exact root systems in simple-root coordinates
# ==============================================================================

def build_G2():
    # Cartan matrix [[2, -1], [-3, 2]]; alpha_1 short, alpha_2 long.
    pos = [(1, 0), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2)]
    coords = np.array(pos + [(-x, -y) for (x, y) in pos], dtype=int)
    # Gram matrix of simple roots: <a1,a1>=2/3, <a2,a2>=2, <a1,a2>=-1
    G = np.array([[2.0/3.0, -1.0], [-1.0, 2.0]])
    return coords, G, 2, 14, 4, 1  # rank, dim, h^v, long_idx

def build_F4():
    # Standard F4 roots in R^4
    roots = []
    for i in range(4):
        for s in (-1, 1):
            v = np.zeros(4); v[i] = s; roots.append(v)
    for i in range(4):
        for j in range(i + 1, 4):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = np.zeros(4); v[i] = s1; v[j] = s2; roots.append(v)
    for mask in range(16):
        roots.append(np.array([-0.5 if ((mask >> k) & 1) else 0.5 for k in range(4)]))
    R = np.array(roots)
    # Bourbaki simple roots: a1, a2 long (norm^2 = 2); a3, a4 short (norm^2 = 1)
    S = np.array([
        [0.0, 1.0, -1.0, 0.0],
        [0.0, 0.0, 1.0, -1.0],
        [0.0, 0.0, 0.0, 1.0],
        [0.5, -0.5, -0.5, -0.5],
    ])
    coords = np.round(R @ np.linalg.inv(S)).astype(int)
    assert np.allclose(coords @ S, R, atol=1e-12)
    G = S @ S.T
    return coords, G, 4, 52, 9, 0  # long_idx = 0 (alpha_1)

def build_E_series():
    roots = []
    for i in range(8):
        for j in range(i + 1, 8):
            for s1 in (-1, 1):
                for s2 in (-1, 1):
                    v = np.zeros(8); v[i] = s1; v[j] = s2; roots.append(v)
    for mask in range(256):
        bits = [(mask >> k) & 1 for k in range(8)]
        if sum(bits) % 2 == 0:
            roots.append(np.array([-0.5 if b else 0.5 for b in bits]))
    R = np.array(roots)
    S = np.array([
        [0.5, -0.5, -0.5, -0.5, -0.5, -0.5, -0.5, 0.5],
        [1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [-1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.0, 0.0, 0.0, -1.0, 1.0, 0.0],
    ])
    coords_E8 = np.round(R @ np.linalg.inv(S)).astype(int)
    assert np.allclose(coords_E8 @ S, R, atol=1e-12)
    G8 = S @ S.T
    coords_E7 = coords_E8[coords_E8[:, 7] == 0][:, :7]
    coords_E6 = coords_E8[(coords_E8[:, 7] == 0) & (coords_E8[:, 6] == 0)][:, :6]
    return (
        (coords_E6, G8[:6, :6], 6, 78, 12, 0),
        (coords_E7, G8[:7, :7], 7, 133, 18, 0),
        (coords_E8, G8, 8, 248, 30, 0),
    )

# ==============================================================================
# 2. Verify Long-Root Parabolic Z^(r-1)-Grading Structure
# ==============================================================================

def verify_grading(name, coords, G, rank, dim, hv, long_idx):
    n_roots = len(coords)
    assert n_roots + rank == dim, f"{name}: root count mismatch"
    cut = [i for i in range(rank) if i != long_idx]
    grade_roots = {}
    for r in coords:
        g = tuple(int(r[i]) for i in cut)
        grade_roots.setdefault(g, []).append(tuple(int(x) for x in r))
    zero = tuple([0] * len(cut))
    assert len(grade_roots[zero]) == 2, f"{name}: zero grade should have exactly +-alpha"
    grade_dims = {g: len(v) for g, v in grade_roots.items()}
    grade_dims[zero] = rank + 2

    singlets = sorted([g for g, d in grade_dims.items() if g != zero and d == 1])
    doublets = sorted([g for g, d in grade_dims.items() if g != zero and d == 2])
    others = [g for g, d in grade_dims.items() if g != zero and d not in (1, 2)]
    assert len(others) == 0, f"{name}: non-1,2 grades found!"

    N1, N2 = len(singlets), len(doublets)
    assert N2 == 2 * (hv - 2), f"{name}: N2={N2} != 2(h^v-2)={2*(hv-2)}"
    assert N1 == dim - rank - 4 * hv + 6, f"{name}: N1 mismatch"

    # Verify every doublet is an exact length-2 alpha-string {beta, beta+alpha}
    for g in doublets:
        r1, r2 = sorted(grade_roots[g])
        diff = tuple(r2[i] - r1[i] for i in range(rank))
        expected = tuple(1 if i == long_idx else 0 for i in range(rank))
        assert diff == expected, f"{name}: doublet {g} is not an alpha-string"

    # Enumerate unordered nonzero triples {g1, g2, g3} with g1 + g2 + g3 = 0
    grades = sorted(grade_dims.keys())
    triples_111 = []
    triples_122 = []
    for idx1, g1 in enumerate(grades):
        if g1 == zero: continue
        for idx2 in range(idx1, len(grades)):
            g2 = grades[idx2]
            if g2 == zero: continue
            g3 = tuple(-(g1[t] + g2[t]) for t in range(len(cut)))
            if g3 < g2 or g3 == zero or g3 not in grade_dims: continue
            neg_g3 = tuple(-x for x in g3)
            r3_set = set(grade_roots[neg_g3])
            hits = sum(1 for r1 in grade_roots[g1] for r2 in grade_roots[g2]
                       if tuple(r1[t] + r2[t] for t in range(rank)) in r3_set)
            if hits > 0:
                ds = tuple(sorted([grade_dims[g1], grade_dims[g2], grade_dims[g3]]))
                if ds == (1, 1, 1):
                    assert hits == 1
                    triples_111.append((g1, g2, g3))
                elif ds == (1, 2, 2):
                    assert hits == 2, f"{name}: (1,2,2) triple did not have exact rank-2 wire!"
                    triples_122.append((g1, g2, g3))
                else:
                    raise AssertionError(f"{name}: unexpected block dims {ds}")

    return {
        "name": name, "rank": rank, "dim": dim, "hv": hv,
        "N1": N1, "N2": N2, "zero": zero,
        "singlets": singlets, "doublets": doublets,
        "grade_roots": grade_roots, "grade_dims": grade_dims,
        "triples_111": triples_111, "triples_122": triples_122,
        "G": G,
    }

# ==============================================================================
# 3. Exact 60-digit mpmath evaluation of S_3-symmetric tight-block bound
# ==============================================================================

def eval_tight_bound_mp(info, orbit_weights_mp):
    """
    orbit_weights_mp: list of ( (g1, g2, g3), weight_mp, phi_lower_mp )
    Verifies:
      - all weights >= 0, sum == 1 (to 1e-55)
      - g1 + g2 + g3 == 0 for every orbit
      - computes exact marginal P_1(g) = sum_o w_o * (# of g in o)/3
      - returns exp(H(P_1) + sum_o w_o * log(phi_o))
    """
    total_w = mp.mpf(0)
    p1 = {g: mp.mpf(0) for g in info["grade_dims"]}
    log_phi = mp.mpf(0)
    for (g1, g2, g3), w, phi_val in orbit_weights_mp:
        assert w >= 0, f"Negative weight {w}"
        # Check tightness g1 + g2 + g3 == 0
        assert all(g1[t] + g2[t] + g3[t] == 0 for t in range(len(g1)))
        total_w += w
        for g in (g1, g2, g3):
            p1[g] += w / 3
        log_phi += w * mp.log(phi_val)
    assert abs(total_w - 1) < mp.mpf('1e-55'), f"Weights sum to {total_w}"
    H = mp.mpf(0)
    for g, prob in p1.items():
        if prob > 0:
            H -= prob * mp.log(prob)
    return mp.exp(H + log_phi), p1

# ==============================================================================
# 4. Run all five exceptional Lie algebras!
# ==============================================================================

phi_022 = mp.power(2, mp.mpf(3) / 2)   # 2^(3/2) from <2, 2, 1>
phi_122 = mp.power(2, mp.mpf(3) / 4)   # 2^(3/4) from <2, 1, 1>
phi_111 = mp.mpf(1)

E6_data, E7_data, E8_data = build_E_series()
all_specs = [
    ("G2", *build_G2()),
    ("F4", *build_F4()),
    ("E6", *E6_data),
    ("E7", *E7_data),
    ("E8", *E8_data),
]

infos = {}
for spec in all_specs:
    info = verify_grading(*spec)
    infos[info["name"]] = info
    print(f"[PASS] {info['name']:2s}: dim={info['dim']:3d}, r={info['rank']}, h^v={info['hv']:2d}, "
          f"N1={info['N1']:3d}, N2={info['N2']:2d}, "
          f"#(111)={len(info['triples_111']):3d}, #(122)={len(info['triples_122']):3d}")

print("\n=== 60-digit Exact Gibbs & Balanced-Orbit Bounds ===")

# --- Case A: Simply-laced E6, E7, E8 (100% uniform weights on (022), (111), (122)) ---
for name in ["E6", "E7", "E8"]:
    info = infos[name]
    N1, N2, d = info["N1"], info["N2"], info["dim"]
    C0 = mp.power(2, mp.mpf(9) / 4)
    C1 = mp.mpf(N1)
    C2 = mp.power(2, mp.mpf(9) / 8) * N2
    Z = C0 + C1 + C2
    p0, p1_tot, p2_tot = C0 / Z, C1 / Z, C2 / Z
    b = 3 * p0
    e = mp.mpf(3) / 2 * p2_tot - 3 * p0
    c = p1_tot - mp.mpf(1) / 2 * p2_tot + p0
    assert b > 0 and c > 0 and e > 0, f"{name}: non-positive (b,c,e)={(b,c,e)}"
    assert abs(b + c + e - 1) < mp.mpf('1e-55')

    # Build explicit orbit-weight list (uniform within each of the 3 types)
    orbits = []
    # (022): N2/2 unordered pairs {0, g, -g}
    n_022 = N2 // 2
    for g in info["doublets"]:
        neg_g = tuple(-x for x in g)
        if g < neg_g:
            orbits.append(((info["zero"], g, neg_g), b / n_022, phi_022))
    # (111)
    n_111 = len(info["triples_111"])
    for t in info["triples_111"]:
        orbits.append((t, c / n_111, phi_111))
    # (122)
    n_122 = len(info["triples_122"])
    for t in info["triples_122"]:
        orbits.append((t, e / n_122, phi_122))

    val, marg = eval_tight_bound_mp(info, orbits)
    assert abs(val - Z) < mp.mpf('1e-50'), f"{name}: val != Z"
    assert val > d
    # Verify exact uniformity of marginals
    for g in info["singlets"]:
        assert abs(marg[g] - p1_tot / N1) < mp.mpf('1e-55')
    for g in info["doublets"]:
        assert abs(marg[g] - p2_tot / N2) < mp.mpf('1e-55')
    print(f"[PASS] {name}: exact bound = {mp.nstr(val, 20)} > {d} (margin = +{mp.nstr(val - d, 10)}, "
          f"b={mp.nstr(b,6)}, c={mp.nstr(c,6)}, e={mp.nstr(e,6)})")

# --- Case B: F4 (non-simply-laced: balance the 2 singlet orbits and 2 doublet orbits!) ---
info = infos["F4"]
N1, N2, d = info["N1"], info["N2"], info["dim"]
# Classify F4 singlets by root length (long: norm^2=2 -> 6 roots; short: norm^2=1 -> 12 roots)
G_F4 = info["G"]
def root_norm2(r, G):
    v = np.array(r, dtype=float)
    return float(v @ G @ v)

short_singlets = set()
long_singlets = set()
for g in info["singlets"]:
    n2 = root_norm2(info["grade_roots"][g][0], G_F4)
    if abs(n2 - 1.0) < 1e-6:
        short_singlets.add(g)
    else:
        long_singlets.add(g)
assert len(short_singlets) == 12 and len(long_singlets) == 6

# Classify F4 (111) triples into (short, short, long) vs (short, short, short)
t111_ssl = []
t111_sss = []
for t in info["triples_111"]:
    n_long = sum(1 for g in t if g in long_singlets)
    if n_long == 1:
        t111_ssl.append(t)
    elif n_long == 0:
        t111_sss.append(t)
    else:
        raise AssertionError(f"Unexpected long count {n_long}")
print(f"       F4 (111) split: #(short,short,long)={len(t111_ssl)}, #(short,short,short)={len(t111_sss)}")

# Classify F4 doublets by deg_122 (6 doublets have deg_122=10, 8 doublets have deg_122=6)
deg122_d = Counter()
for t in info["triples_122"]:
    for g in t:
        if info["grade_dims"][g] == 2:
            deg122_d[g] += 1
high_doublets = {g for g in info["doublets"] if deg122_d[g] == 10}
low_doublets = {g for g in info["doublets"] if deg122_d[g] == 6}
assert len(high_doublets) == 6 and len(low_doublets) == 8

# Now solve for exact Gibbs optimum (p0, p1_tot, p2_tot) with EXACTLY uniform marginals!
C0 = mp.power(2, mp.mpf(9) / 4)
C1 = mp.mpf(18)
C2 = mp.power(2, mp.mpf(9) / 8) * 14
Z = C0 + C1 + C2
p0, p1_tot, p2_tot = C0 / Z, C1 / Z, C2 / Z
b = 3 * p0
e = mp.mpf(3) / 2 * p2_tot - 3 * p0
c = p1_tot - mp.mpf(1) / 2 * p2_tot + p0

# 1. Singlets: every singlet has deg_122 = 3 (already uniform = e / 54 per singlet!).
#    In (111), total mass c = c_ssl + c_sss:
#    - Each of the 6 long singlets appears in 2 triples of t111_ssl (total 12), so each gets (c_ssl / 12) * (2/3) = c_ssl / 18!
#    - Wait: for uniform singlet marginal c/18 from (111), we need c_ssl / 18 = c / 18 => c_ssl = c, c_sss = 0!!
#    HOLD ON! Check short singlets when c_ssl = c and c_sss = 0:
#    Each of the 12 short singlets appears in 2 triples of t111_ssl (since 12 triples x 2 short = 24, 24/12 = 2)!
#    So each short singlet gets (c / 12) * (2/3) = c / 18!!
#    WHOA!! Putting c_sss = 0 and c_ssl = c makes ALL 18 singlets have EXACTLY marginal c/18 from (111)!!
c_ssl = c
c_sss = mp.mpf(0)

# 2. Doublets: total mass e uniformly over all 54 triples of (122):
#    - Each of the 6 high doublets (deg 10) gets (e/54) * (10/3) = 5e / 81 from (122).
#    - Each of the 8 low doublets (deg 6) gets (e/54) * (6/3) = 3e / 81 from (122).
#    We want EACH doublet to have total marginal p2_tot / 14 = (b + e) / 21!
#    Let b_high = total (022) weight on the 3 high-doublet pairs, b_low = total (022) weight on the 4 low-doublet pairs (b_high + b_low = b):
#    - Each high doublet gets (b_high / 3) * (1/3) = b_high / 9 from (022).
#      Set b_high / 9 + 5e / 81 = (b + e) / 21  =>  b_high = 9*(b+e)/21 - 5e/9 = (3/7)b - (8/63)e!
#    - Each low doublet gets (b_low / 4) * (1/3) = b_low / 12 from (022).
#      Set b_low / 12 + 3e / 81 = (b + e) / 21  =>  b_low = (4/7)b + (8/63)e!
b_high = mp.mpf(3) / 7 * b - mp.mpf(8) / 63 * e
b_low = mp.mpf(4) / 7 * b + mp.mpf(8) / 63 * e
assert b_high > 0 and b_low > 0, f"F4: b_high={b_high}, b_low={b_low}"

orbits_F4 = []
for g in info["doublets"]:
    neg_g = tuple(-x for x in g)
    if g < neg_g:
        w = (b_high / 3) if g in high_doublets else (b_low / 4)
        orbits_F4.append(((info["zero"], g, neg_g), w, phi_022))
for t in t111_ssl:
    orbits_F4.append((t, c_ssl / len(t111_ssl), phi_111))
for t in info["triples_122"]:
    orbits_F4.append((t, e / len(info["triples_122"]), phi_122))

val_F4, marg_F4 = eval_tight_bound_mp(info, orbits_F4)
assert abs(val_F4 - Z) < mp.mpf('1e-50')
for g in info["singlets"]:
    assert abs(marg_F4[g] - p1_tot / 18) < mp.mpf('1e-55')
for g in info["doublets"]:
    assert abs(marg_F4[g] - p2_tot / 14) < mp.mpf('1e-55')
print(f"[PASS] F4: exact bound = {mp.nstr(val_F4, 20)} > 52 (margin = +{mp.nstr(val_F4 - 52, 10)}, "
      f"b_high={mp.nstr(b_high,6)}, b_low={mp.nstr(b_low,6)}, c_ssl={mp.nstr(c_ssl,6)}, e={mp.nstr(e,6)})")

# --- Case C: G2 (7-grading: {-3, -2, -1, 0, 1, 2, 3}, c = 0, exact 1-parameter optimum!) ---
info = infos["G2"]
# In G2, N1 = 2 (grades +-2), N2 = 4 (grades +-1 with deg_122=3, grades +-3 with deg_122=1).
# Total (122) triples = 4: (-2, 1, 1), (-1, -1, 2), (-3, 1, 2), (-2, -1, 3).
# Notice:
# - With uniform weight e/4 on all 4 (122) triples:
#   - Each singlet (+-2) gets (e/4)*(2/3) = e/6.
#   - Each inner doublet (+-1) gets (e/4)*(3/3) = e/4.
#   - Each outer doublet (+-3) gets (e/4)*(1/3) = e/12.
# - Add (022) weight b = b_in + b_out (b_in on (0,1,-1), b_out on (0,3,-3)):
#   - Grade 0 gets p0 = b/3.
#   - Each singlet (+-2) gets e/6 (so p1 = e/3).
#   - Each inner doublet gets b_in/3 + e/4; each outer doublet gets b_out/3 + e/12.
#   To make all 4 doublets equal to p2/4 = (b+e)/6:
#   b_in/3 + e/4 = (b+e)/6  =>  b_in = b/2 - e/4,  b_out = b/2 + e/4!
#   Since c = 0, b + e = 1 => e = 1 - b, and b_in > 0 iff b > 1/3!
# - Now maximize F(b) with p0 = b/3, p1 = (1-b)/3, p2 = 2/3, exp = 3b/2 + 3(1-b)/4 = 3/4 + 3b/4:
#   log F(b) = - (b/3)log(b/3) - ((1-b)/3)log((1-b)/3) - (2/3)log(2/3) + ((1-b)/3)log(2) + (2/3)log(4) + (3/4 + 3b/4)log(2)
#   d/db log F(b) = -(1/3)log(b) + (1/3)log(1-b) - (1/3)log(2) + (3/4)log(2) = (1/3)log((1-b)/b) + (5/12)log(2) = 0
#   => b / (1 - b) = 2^(5/4)  =>  b* = 2^(5/4) / (1 + 2^(5/4))!!
#   WHOA!! EXACT CLOSED FORM FOR G2!!
#   Let's simplify F(b*)!!
#   At b* = 2^(5/4) / (1 + 2^(5/4)):
#   F(b*) = 3 * 2^(1/4) * (1 + 2^(5/4))^(1/3) * 2^(1/3) * ... let's check exact algebraic form!
r_G2 = mp.power(2, mp.mpf(5) / 4)
b_G2 = r_G2 / (1 + r_G2)
e_G2 = 1 - b_G2
b_in = b_G2 / 2 - e_G2 / 4
b_out = b_G2 / 2 + e_G2 / 4
assert b_in > 0 and b_out > 0

orbits_G2 = [
    ((info["zero"], (-1,), (1,)), b_in, phi_022),
    ((info["zero"], (-3,), (3,)), b_out, phi_022),
]
for t in info["triples_122"]:
    orbits_G2.append((t, e_G2 / 4, phi_122))

val_G2, marg_G2 = eval_tight_bound_mp(info, orbits_G2)
# Closed-form check: 3 * 2^(7/12) * (2^(5/4) + 1)^(1/3) * 2^(1/2) ? Let's compute exact formula:
# p0 = b/3, p1 = (1-b)/3, p2 = 2/3; N1=2, N2=4:
# F = (3/b)^(b/3) * (6/(1-b))^((1-b)/3) * (6)^(2/3) * 2^(3/4 + 3b/4)
#   = 3^(1/3) * 6^(2/3) * 2^(3/4 + 1/3) * [ (2^(5/4) / b)^(b/3) * (1/(1-b))^((1-b)/3) ]
#   = 3 * 2^(2/3 + 3/4 + 1/3) * (1 + 2^(5/4))^(1/3) = 3 * 2^(7/4) * (1 + 2^(5/4))^(1/3)!!
# Wait: 2/3 + 3/4 + 1/3 = 7/4! Let's check!
closed_G2 = 3 * mp.power(2, mp.mpf(7) / 4) * mp.power(1 + mp.power(2, mp.mpf(5) / 4), mp.mpf(1) / 3)
assert abs(val_G2 - closed_G2) < mp.mpf('1e-55'), f"G2 closed form mismatch: {val_G2} vs {closed_G2}"
print(f"[PASS] G2: exact bound = 3 * 2^(7/4) * (1 + 2^(5/4))^(1/3) = {mp.nstr(val_G2, 20)} > 14 "
      f"(margin = +{mp.nstr(val_G2 - 14, 10)}, b*={mp.nstr(b_G2,6)}, b_in={mp.nstr(b_in,6)}, b_out={mp.nstr(b_out,6)})")

# ==============================================================================
# 5. Direct 14x14x14 Chevalley/Octonion-Derivation check of G2 single-party marginal
# ==============================================================================
# Build the 14-dimensional Lie algebra g_2 = Der(O) as 7x7 skew-symmetric matrices
# annihilating the Fano-plane 3-form phi = sum_{(i,j,k) in Fano} e_i ^ e_j ^ e_k!
fano = [(0,1,2), (0,3,4), (0,5,6), (1,3,5), (1,6,4), (2,6,3), (2,5,4)]
# Build 3-form tensor phi_{ijk} (7x7x7 totally antisymmetric)
phi3 = np.zeros((7, 7, 7))
for (a, b, c) in fano:
    for (p, q, r), sgn in [
        ((a,b,c), 1), ((b,c,a), 1), ((c,a,b), 1),
        ((a,c,b), -1), ((c,b,a), -1), ((b,a,c), -1)
    ]:
        phi3[p, q, r] = sgn

# Linear constraints for A in so(7) (21 variables) to satisfy (A . phi3)_{ijk} = 0:
# sum_l (A_{il} phi_{ljk} + A_{jl} phi_{ilk} + A_{kl} phi_{ijl}) = 0
pairs = [(i, j) for i in range(7) for j in range(i + 1, 7)]
eqs = []
for i in range(7):
    for j in range(i + 1, 7):
        for k in range(j + 1, 7):
            row = np.zeros(21)
            for idx, (u, v) in enumerate(pairs):
                # Basis matrix E_{uv} - E_{vu}
                A = np.zeros((7, 7)); A[u, v] = 1.0; A[v, u] = -1.0
                val = (np.dot(A[i], phi3[:, j, k])
                       + np.dot(A[j], phi3[i, :, k])
                       + np.dot(A[k], phi3[i, j, :]))
                row[idx] = val
            eqs.append(row)
M_eq = np.array(eqs)
U, S_sv, Vt = np.linalg.svd(M_eq)
null_basis = Vt[np.sum(S_sv > 1e-10):]
assert null_basis.shape == (14, 21), f"Expected dim Der(O) = 14, got {null_basis.shape}"

# Construct 14 orthonormal basis matrices B_a of g_2 under inner product <X, Y> = -Tr(XY)/2
B = []
for k in range(14):
    A = np.zeros((7, 7))
    for idx, (u, v) in enumerate(pairs):
        A[u, v] = null_basis[k, idx]
        A[v, u] = -null_basis[k, idx]
    B.append(A)
# Gram-Schmidt with respect to <X, Y> = -Tr(XY)
G_ip = np.array([[-np.trace(B[a] @ B[b]) for b in range(14)] for a in range(14)])
L = np.linalg.cholesky(G_ip)
Linv = np.linalg.inv(L)
E = [sum(Linv[a, b] * B[b] for b in range(14)) for a in range(14)]

# Compute structure constants f_{abc} = <[E_a, E_b], E_c> = -Tr([E_a, E_b] E_c)
f = np.zeros((14, 14, 14))
for a in range(14):
    for b in range(14):
        comm = E[a] @ E[b] - E[b] @ E[a]
        for c in range(14):
            f[a, b, c] = -np.trace(comm @ E[c])

# Check total antisymmetry and normalized single-party reduced density matrix rho_A
assert np.max(np.abs(f + np.transpose(f, (1, 0, 2)))) < 1e-13
assert np.max(np.abs(f + np.transpose(f, (0, 2, 1)))) < 1e-13
norm2 = np.sum(f ** 2)
psi = f / np.sqrt(norm2)
rho_A = np.einsum("abc,dbc->ad", psi, psi)
err_rho = np.max(np.abs(rho_A - np.eye(14) / 14.0))
assert err_rho < 1e-13, f"rho_A error = {err_rho}"
print(f"\n[PASS] Direct 14x14x14 g_2 = Der(O) structure tensor check: ||rho_A - I_14/14||_inf = {err_rho:.2e}")
print("\nALL ROUND 18 VERIFICATIONS PASSED!")
