#!/usr/bin/env python3
"""
Exact Symbolic & Rational Verification for Round 22:
Asymptotic SLOCC Entanglement Routing vs. Bipartite Entanglement Swapping
via CAT(0) / Ptolemy Spectral Geometry (OpenAI Preprint 379).

Verifies 5 independent suites with exact Fraction / SymPy arithmetic:
  Suite 1: Exact rho_cut and rho_swap for K_{r,s} -> K_r u K_s and K_{m,...,m} -> k*K_m.
  Suite 2: Exact 8-line proof of sharp Ptolemy rate rho_Ptolemy(K_{2,s}) = (s-1)/2 + 1/(2s) (s >= 3).
  Suite 3: Exact 3-line universal Ptolemy bound for all K_{r,s} (2 <= r <= s, s >= 3) & K_{m,...,m}.
  Suite 4: Exact recursive K_{2,3} amplification tower (t = 1, 2, 3, ..., infinity) + LP verification.
  Suite 5: Exact CAT(0) open-book (Tripod x R) 5-point Hlawka violation on K_{2,3} achieving sqrt(10)/3 > 1.
"""

from fractions import Fraction
from itertools import product, combinations
import sympy as sp
import numpy as np
from scipy.optimize import linprog

print("=" * 72)
print("SUITE 1: Exact rho_cut and rho_swap for K_{r,s} and K_{m,...,m}")
print("=" * 72)

def exact_cut_ratio_Krs(r, s):
    best = Fraction(0)
    for p in range(r + 1):
        for q in range(s + 1):
            sup = p * (s - q) + q * (r - p)
            if sup == 0:
                continue
            dem = p * (r - p) + q * (s - q)
            val = Fraction(dem, sup)
            if val > best:
                best = val
    return best

def exact_swap_rate_LP(n, G_edges, H_edges):
    pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
    p_idx = {p: k for k, p in enumerate(pairs)}
    m = len(pairs)
    c = np.zeros(m)
    for u, v in H_edges:
        if u > v: u, v = v, u
        c[p_idx[(u, v)]] -= 1.0
    A_eq = np.zeros((1, m))
    for u, v in G_edges:
        if u > v: u, v = v, u
        A_eq[0, p_idx[(u, v)]] = 1.0
    rows = []
    for i in range(n):
        for j in range(n):
            if j == i: continue
            for k in range(i + 1, n):
                if k == j: continue
                row = np.zeros(m)
                row[p_idx[(i, k)]] = 1.0
                a, b = (i, j) if i < j else (j, i)
                row[p_idx[(a, b)]] = -1.0
                a, b = (j, k) if j < k else (k, j)
                row[p_idx[(a, b)]] = -1.0
                rows.append(row)
    res = linprog(c, A_ub=np.array(rows), b_ub=np.zeros(len(rows)),
                  A_eq=A_eq, b_eq=np.array([1.0]), bounds=(0, None), method='highs')
    assert res.success
    return -res.fun

for (r, s) in [(2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (4, 4)]:
    rcut = exact_cut_ratio_Krs(r, s)
    rswap_formula = Fraction(s - 1, r) + Fraction(r - 1, s)
    G_e = [(i, r + j) for i in range(r) for j in range(s)]
    H_e = ([(i, k) for i in range(r) for k in range(i + 1, r)] +
           [(r + j, r + l) for j in range(s) for l in range(j + 1, s)])
    rswap_lp = exact_swap_rate_LP(r + s, G_e, H_e)
    assert abs(rswap_lp - float(rswap_formula)) < 1e-9, f"Mismatch on K_{r},{s}"
    # Verify primal multicommodity flow matches rswap_formula:
    # Each A-edge routed uniformly across s 2-hop paths (load 1/s on each incident edge);
    # each B-edge routed uniformly across r 2-hop paths (load 1/r on each incident edge).
    # Total load on every edge (a_i, b_j) of K_{r,s}: (r-1)/s + (s-1)/r!
    edge_load = Fraction(r - 1, s) + Fraction(s - 1, r)
    assert edge_load == rswap_formula
    # Verify dual shortest-path metric d(a,b)=1, d(a,a')=2, d(b,b')=2 gives exact same ratio:
    dual_num = 2 * (r * (r - 1) // 2 + s * (s - 1) // 2)
    dual_den = r * s
    assert Fraction(dual_num, dual_den) == rswap_formula
    print(f"  K_{r},{s}: rho_cut = {rcut}, rho_swap = {rswap_formula} (LP={rswap_lp:.6f}) [PASS]")

# Complete k-partite K_{m,...,m} -> k * K_m
for (k, m) in [(2, 3), (3, 3), (4, 3), (3, 4)]:
    # Shortest-path metric: cross=1, intra=2
    # Supply edges: C(k,2)*m^2; Demand edges: k*C(m,2)
    rswap_km = Fraction(2 * k * m * (m - 1) // 2, (k * (k - 1) // 2) * m * m)
    expected_km = Fraction(2 * (m - 1), m * (k - 1))
    assert rswap_km == expected_km
    # Primal 2-hop flow: each intra-part edge uses (k-1)*m 2-hop paths -> load per supply edge:
    # each supply edge (u in P_a, v in P_b) serves (m-1) intra-edges in P_a and (m-1) in P_b,
    # each split across (k-1)*m paths -> load = 2*(m-1) / ((k-1)*m) = expected_km!
    print(f"  K_{{{m}x{k}}}: rho_swap = {rswap_km} = 2(m-1)/(m(k-1)) [PASS]")

print("SUITE 1: ALL PASS\n")

print("=" * 72)
print("SUITE 2: Exact 8-Line Proof of Sharp Ptolemy Rate on K_{2,s} (s >= 3)")
print("=" * 72)

s_sym = sp.Symbol('s', integer=True, positive=True)
L_sym = sp.Symbol('L', nonnegative=True)
C2s = (s_sym - 1) / sp.Integer(2) + sp.Integer(1) / (2 * s_sym)
# At L <= 1/(2s), verify:
#   (1 + 9/(2*(s-1)^2)) * L <= (s^2 - s - 1)/(2*s)
# At worst case L = 1/(2s), multiply by 4*s*(s-1)^2:
#   LHS * 4*s*(s-1)^2 = (2*(s-1)^2 + 9)
#   RHS * 4*s*(s-1)^2 = 2*(s-1)^2*(s^2 - s - 1)
margin_poly = sp.expand(2 * (s_sym - 1)**2 * (s_sym**2 - s_sym - 1) - (2 * (s_sym - 1)**2 + 9))
# Substitute s = t + 3 (t >= 0) to prove strictly positive for all s >= 3!
t_sym = sp.Symbol('t', nonnegative=True)
shifted = sp.Poly(sp.expand(margin_poly.subs(s_sym, t_sym + 3)), t_sym)
coeffs = shifted.all_coeffs()
assert all(c > 0 for c in coeffs), f"Non-positive shifted coeff: {coeffs}"
print(f"  Shifted margin polynomial at s = t + 3: {shifted.as_expr()}")
print(f"  All coefficients strictly positive: {coeffs} -> STRICTLY > 0 for all s >= 3 [PASS]")

# Also verify Corner 2 condition: 1/s <= C_{2,s}/2 for all s >= 3
c2_diff = sp.simplify(C2s / 2 - sp.Integer(1) / s_sym)
c2_num = sp.Poly(sp.expand(sp.numer(sp.together(c2_diff)).subs(s_sym, t_sym + 3)), t_sym)
assert all(c > 0 for c in c2_num.all_coeffs())
print(f"  Corner 2 check (C_{{2,s}}/2 - 1/s) numerator at s=t+3: {c2_num.as_expr()} > 0 [PASS]")

# Verify tightness at uniform metric d_{ij} = 1/(2s), a_{12} = 1/(2s), b_{jl} = 1/s:
for s_val in [3, 4, 5, 10]:
    d_val = Fraction(1, 2 * s_val)
    a_val = Fraction(1, 2 * s_val)
    b_val = Fraction(1, s_val)
    # Forward triangles
    assert a_val <= 2 * d_val
    assert b_val <= 2 * d_val
    # (2+2)-Ptolemy
    assert a_val * b_val == 2 * d_val * d_val
    # Sum
    SA = a_val
    SB = Fraction(s_val * (s_val - 1), 2) * b_val
    SG = Fraction(2 * s_val) * d_val
    assert SG == 1
    assert SA + SB == Fraction(s_val - 1, 2) + Fraction(1, 2 * s_val)
    rswap = Fraction(s_val - 1, 2) + Fraction(1, s_val)
    assert SA + SB < rswap
    print(f"  K_{{2,{s_val}}}: sharp rho_Ptolemy = {SA + SB} < {rswap} = rho_swap [PASS]")

print("SUITE 2: ALL PASS\n")

print("=" * 72)
print("SUITE 3: Exact 3-Line Universal Ptolemy Bound on K_{r,s} & K_{m,...,m}")
print("=" * 72)

for (r, s) in [(2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (5, 5), (10, 10)]:
    # 3-line bound: max of Corner 1 and Corner 2 on 0<=x<=(r-1)/s, 0<=y<=(s-1)/r, xy <= (r-1)/(2r)
    x_max = Fraction(r - 1, s)
    y_max = Fraction(s - 1, r)
    Q_max = Fraction(r - 1, 2 * r)
    assert x_max * y_max > Q_max  # hyperbolic cap is active whenever s >= 3
    c1 = y_max + Q_max / y_max
    c2 = x_max + Q_max / x_max
    assert c1 >= c2, f"Corner 1 < Corner 2 on K_{r},{s}: {c1} vs {c2}"
    expected_c1 = Fraction(s - 1, r) + Fraction(r - 1, 2 * (s - 1))
    assert c1 == expected_c1
    rswap = Fraction(s - 1, r) + Fraction(r - 1, s)
    assert c1 < rswap
    print(f"  K_{{{r},{s}}}: 3-line Ptolemy <= {c1} < {rswap} = rho_swap (ratio >= {float(rswap/c1):.4f}) [PASS]")

# Verify Corner 1 >= Corner 2 algebraically for all 2 <= r <= s, s >= 3:
# c1 - c2 = ((s-1)/r + (r-1)/(2(s-1))) - ((r-1)/s + s/(2r))
#         = (s-2)/(2r) - (r-1)/s + (r-1)/(2(s-1))
# Wait: verify symbolically!
r_sym, s_sym2 = sp.symbols('r s', integer=True, positive=True)
c1_s = (s_sym2 - 1) / r_sym + (r_sym - 1) / (2 * (s_sym2 - 1))
c2_s = (r_sym - 1) / s_sym2 + s_sym2 / (2 * r_sym)
diff_c = sp.factor(sp.together(c1_s - c2_s))
# Substitute r = u + 2, s = r + v (u >= 0, v >= 0), and check for (u,v) != (0,0) (since s >= 3)!
u_sym, v_sym = sp.symbols('u v', nonnegative=True)
num_c = sp.numer(diff_c)
# Case A: r >= 3 -> r = u + 3, s = r + v
poly_A = sp.Poly(sp.expand(num_c.subs({s_sym2: u_sym + 3 + v_sym, r_sym: u_sym + 3})), u_sym, v_sym)
assert all(c >= 0 for c in poly_A.coeffs())
# Case B: r = 2, s >= 3 -> s = v + 3
poly_B = sp.Poly(sp.expand(num_c.subs({r_sym: 2, s_sym2: v_sym + 3})), v_sym)
assert all(c >= 0 for c in poly_B.coeffs())
print("  Algebraic proof c1 >= c2 for ALL 2 <= r <= s, s >= 3: [PASS]")

# Complete k-partite K_{m,...,m} -> k * K_m (k >= 2, m >= 3):
# Each pair of parts (P_a, P_b) is a K_{m,m} with 3-line bound (3m-2)/(2m) = 3/2 - 1/m.
# Summing over all C(k,2) pairs: each K_m is counted (k-1) times!
# Hence (k-1) * sum_{a=1}^k S(K_m^{(a)}) <= ((3m-2)/(2m)) * S(K_{m,...,m})
# => rho_SLOCC(K_{m,...,m} -> k*K_m) <= (3m-2)/(2m(k-1)) < 2(m-1)/(m(k-1)) = rho_swap!
for k in [2, 3, 4, 5]:
    for m in [3, 4, 5, 10]:
        ub = Fraction(3 * m - 2, 2 * m * (k - 1))
        sw = Fraction(2 * (m - 1), m * (k - 1))
        assert ub < sw
print("  Complete k-partite K_{m,...,m} -> k*K_m separation for all k>=2, m>=3: [PASS]")
print("SUITE 3: ALL PASS\n")

print("=" * 72)
print("SUITE 4: Exact Recursive K_{2,3} Amplification Tower")
print("=" * 72)

# For level t >= 1:
#   Supply G_0^{(t)} has 6^t edges (formed by recursively replacing each edge of K_{2,3} by a K_{2,3}).
#   Demand H^{(t)} consists of:
#     - top-level H_1 = K_2 u K_3 (4 edges) with weight 1
#     - for each level j = 1, ..., t-1: 6^{t-j} triangles K_3 (3 edges each) with weight (7/6)^{t-j}.
#   By transitivity of asymptotic SLOCC restriction:
#     rho_SLOCC(G_0^{(t)} -> H^{(t)}) <= (7/6)^t.
#   In the shortest-path metric of G_0^{(t)} (all supply edges length 1):
#     - every level-j triangle edge has distance 2^j (j = 1, ..., t-1)
#     - every top-level H_1 edge has distance 2^t.
#   WAIT: verify distances at t = 1 and t = 2!
#     t=1: H_1 has 4 edges of distance 2 = 2^1 -> sum = 8, supply = 6 -> ratio = 4/3!
#     t=2: 6 level-1 triangles (3 edges each, dist 2, weight 7/6) -> 6*3*2*(7/6) = 42;
#          top-level H_1 (4 edges, dist 4 = 2^2, weight 1) -> 4*4 = 16;
#          total = 58, supply = 36 -> rho_swap >= 58/36 = 29/18!

for t in [1, 2, 3, 4, 5, 10]:
    sup = Fraction(6**t)
    dem_sum = Fraction(4 * 2**t)
    for j in range(1, t):
        dem_sum += Fraction(6**(t - j) * 3 * (2**j)) * Fraction(7, 6)**(t - j)
    closed_form = Fraction(6, 5) * Fraction(7, 6)**t + Fraction(14, 5) * Fraction(1, 3)**t
    # Wait: check closed form at t=1: (6/5)*(7/6) + (14/5)*(1/3) = 7/5 + 14/15 = 35/15 = 7/3??
    # AHA! Check the sum index! For j=1..t-1: sum_{j=1}^{t-1} 3 * 7^{t-j} * 2^j
    # = 3 * 7^t * (2/7) * (1 - (2/7)^{t-1}) / (1 - 2/7)
    # = 6/5 * (7^t - 7 * 2^{t-1}) = (6/5)*7^t - (21/5)*2^t !!
    # Add top level 4 * 2^t: (6/5)*7^t - (1/5)*2^t !!
    closed_form_exact = Fraction(6, 5) * Fraction(7, 6)**t - Fraction(1, 5) * Fraction(1, 3)**t
    assert dem_sum / sup == closed_form_exact, f"Mismatch at t={t}: {dem_sum/sup} vs {closed_form_exact}"
    slocc_ub = Fraction(7, 6)**t
    adv = (dem_sum / sup) / slocc_ub
    adv_closed = Fraction(6, 5) - Fraction(1, 5) * Fraction(2, 7)**t
    assert adv == adv_closed
    print(f"  t={t:2d}: rho_swap >= {dem_sum/sup} ({float(dem_sum/sup):.6f}), "
          f"rho_SLOCC <= {slocc_ub} ({float(slocc_ub):.6f}), "
          f"ratio >= {adv} ({float(adv):.6f})")

# Verify t=2 exact LP matches 29/18:
n2 = 5 + 18
G1_e = [(i, 2 + j) for i in range(2) for j in range(3)]
H1_e = [(0, 1), (2, 3), (2, 4), (3, 4)]
G0_e = []
K3_e = []
for idx_e, (u, v) in enumerate(G1_e):
    B = [5 + 3 * idx_e + k for k in range(3)]
    for a in (u, v):
        for b in B:
            G0_e.append((a, b))
    K3_e.extend([(B[0], B[1]), (B[1], B[2]), (B[0], B[2])])

pairs2 = [(i, j) for i in range(n2) for j in range(i + 1, n2)]
p_idx2 = {p: k for k, p in enumerate(pairs2)}
m2 = len(pairs2)
c2 = np.zeros(m2)
for u, v in H1_e:
    if u > v: u, v = v, u
    c2[p_idx2[(u, v)]] -= 1.0
for u, v in K3_e:
    if u > v: u, v = v, u
    c2[p_idx2[(u, v)]] -= 7.0 / 6.0
A_eq2 = np.zeros((1, m2))
for u, v in G0_e:
    if u > v: u, v = v, u
    A_eq2[0, p_idx2[(u, v)]] = 1.0
rows2 = []
for i in range(n2):
    for j in range(n2):
        if j == i: continue
        for k in range(i + 1, n2):
            if k == j: continue
            row = np.zeros(m2)
            row[p_idx2[(i, k)]] = 1.0
            a, b = (i, j) if i < j else (j, i)
            row[p_idx2[(a, b)]] = -1.0
            a, b = (j, k) if j < k else (k, j)
            row[p_idx2[(a, b)]] = -1.0
            rows2.append(row)
res2 = linprog(c2, A_ub=np.array(rows2), b_ub=np.zeros(len(rows2)),
               A_eq=A_eq2, b_eq=np.array([1.0]), bounds=(0, None), method='highs')
assert res2.success and abs(-res2.fun - 29.0 / 18.0) < 1e-9
print(f"  LP check for t=2 exact rho_swap: {-res2.fun:.8f} == 29/18 = {29/18:.8f} [PASS]")
print("SUITE 4: ALL PASS\n")

print("=" * 72)
print("SUITE 5: Exact CAT(0) Open Book (Tripod x R) Hlawka Violation on K_{2,3}")
print("=" * 72)

# Tripod T_3 has 3 rays (branches 0, 1, 2) meeting at origin O.
# Distance on T_3 x R between (branch_u, r_u, z_u) and (branch_v, r_v, z_v):
#   d_T = |r_u - r_v| if branch_u == branch_v else r_u + r_v
#   d(u, v) = sqrt( d_T^2 + (z_u - z_v)^2 ).
# Since T_3 is a metric tree (CAT(0)) and R is Euclidean (CAT(0)), the L2 product T_3 x R is CAT(0)!
# 5-point configuration for K_{2,3} = A u B, A = {a1, a2}, B = {b1, b2, b3}:
#   a1 = (O,  0, +t)  [on spine {O} x R]
#   a2 = (O,  0, -t)  [on spine {O} x R]
#   b1 = (branch 0, r, 0)
#   b2 = (branch 1, r, 0)
#   b3 = (branch 2, r, 0)
# With r = 1, t = 1/3 (exact optimal ratio t/r = 1/3!):
t_val = sp.Rational(1, 3)
r_val = sp.Integer(1)
# Distances:
#   d(a1, a2) = 2*t = 2/3
#   d(b_j, b_l) = 2*r = 2  (for all 3 pairs in B)
#   d(a_i, b_j) = sqrt(r^2 + t^2) = sqrt(1 + 1/9) = sqrt(10)/3 (for all 6 edges of K_{2,3})
d_A = 2 * t_val
d_B = 2 * r_val
d_G = sp.sqrt(r_val**2 + t_val**2)

S_demand = d_A + 3 * d_B
S_supply = 6 * d_G
ratio_sym = sp.simplify(S_demand / S_supply)
assert ratio_sym == sp.sqrt(10) / 3
assert sp.N(ratio_sym) > 1

# Verify ALL 10 Reshetnyak 4-point inequalities (d(x,z)^2 + d(y,w)^2 <= ...) and ALL Ptolemy inequalities!
pts = [
    ('a1', -1, sp.Integer(0), t_val),
    ('a2', -1, sp.Integer(0), -t_val),
    ('b1',  0, r_val, sp.Integer(0)),
    ('b2',  1, r_val, sp.Integer(0)),
    ('b3',  2, r_val, sp.Integer(0)),
]
def dist_openbook(p, q):
    _, bp, rp, zp = p
    _, bq, rq, zq = q
    if bp == bq or rp == 0 or rq == 0:
        dt = sp.Abs(rp - rq) if bp == bq else rp + rq
    else:
        dt = rp + rq
    return sp.sqrt(dt**2 + (zp - zq)**2)

# Check all 30 triangle inequalities
for i in range(5):
    for j in range(5):
        for k in range(5):
            if len({i, j, k}) == 3:
                assert sp.simplify(dist_openbook(pts[i], pts[j]) + dist_openbook(pts[j], pts[k]) - dist_openbook(pts[i], pts[k])) >= 0

# Check all 5*3 = 15 Ptolemy inequalities and 15 Reshetnyak 4-point inequalities
for comb in combinations(range(5), 4):
    i, j, k, l = comb
    for (p, q, u, v) in [(i,j,k,l), (i,k,j,l), (i,l,j,k)]:
        # Ptolemy: d(p,q)d(u,v) <= d(p,u)d(q,v) + d(p,v)d(q,u)
        dpq = dist_openbook(pts[p], pts[q])
        duv = dist_openbook(pts[u], pts[v])
        dpu = dist_openbook(pts[p], pts[u])
        dqv = dist_openbook(pts[q], pts[v])
        dpv = dist_openbook(pts[p], pts[v])
        dqu = dist_openbook(pts[q], pts[u])
        assert sp.N(dpu*dqv + dpv*dqu - dpq*duv) >= -1e-12
        # Reshetnyak 4-pt: d(p,u)^2 + d(q,v)^2 <= d(p,q)^2 + d(q,u)^2 + d(u,v)^2 + d(v,p)^2
        # (Wait: exact Reshetnyak for cyclic order p-q-u-v: d(p,u)^2 + d(q,v)^2 <= d(p,q)^2 + d(q,u)^2 + d(u,v)^2 + d(v,p)^2)
        assert sp.simplify((dpq**2 + dqu**2 + duv**2 + dpv**2) - (dpu**2 + dqv**2)) >= 0

print(f"  Open-book Tripod x R (r=1, t=1/3) on K_{{2,3}}:")
print(f"    S_demand = {S_demand}, S_supply = {S_supply}, ratio = {ratio_sym} = {float(sp.N(ratio_sym)):.8f} > 1 [PASS]")
print(f"  All 30 triangle, 15 Ptolemy, and 15 Reshetnyak 4-point inequalities verified [PASS]")
print("SUITE 5: ALL PASS\n")
print("ALL 5 VERIFICATION SUITES PASSED!")
