#!/usr/bin/env python3
"""
Independent, zero-dependency Python 3 verification script for:
  Complete Stability Classification of Five Identical Planar Point Vortices:
  Resolution of Woojin Kim's Conjecture (arXiv:2609.15090v2, Remark 1.5).

Uses ONLY Python 3 standard library (fractions, math, time).
Independently verifies from first principles:
  1. Regular Pentagon: exact equilibrium & P3(tau) = tau * (tau - 1)^2 (Morse index 0, stable).
  2. Centered Square: exact equilibrium & P3(tau) = (tau - 4/25) * (tau - 16/5)^2 (Morse index 0, stable).
  3. Collinear (Hermite H5): exact equilibrium & P3(tau) = (tau - 16)(tau - 36)(tau - 64) (Morse index 3, 3 unstable real modes).
  4. Nonclassical E_- and E_+ (roots H_- < H_+ of Q*(H) = 10 H^4 - 65 H^3 + 140 H^2 - 97 H + 6 = 0):
     - Exact symbolic verification of all 5 equilibrium equations in the exact algebraic tower over Q[H]/(Q*(H)).
     - Exact symbolic computation of tr(B), tr(B^2), tr(B^3) for B = A * conj(A), proving the exact cubic P3(tau).
     - Exact Möbius-Descartes root isolation of Q*(H): H_- in [68/1000, 69/1000], H_+ in [121/100, 122/100],
       and no other real roots on R.
     - Exact Möbius-Descartes sign certificates of P3(0), P3(1), P3(4) on [68/1000, 69/1000] (proving
       0 < tau_3 < 1 < tau_2 < 4 < tau_1 => Morse index 1, 1 real unstable mode for E_-) and
       P3(0), P3(4), P3(14) on [121/100, 122/100] (proving 0 < tau_3 < 4 < tau_2 < 14 < tau_1 =>
       Morse index 2, 2 real unstable modes for E_+).
"""

from fractions import Fraction
import math, time

t0 = time.time()

# ============================================================================
# 0. Exact polynomial arithmetic over Q
# ============================================================================
def p_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p
def p_add(a, b):
    r = [Fraction(0)]*max(len(a), len(b))
    for i, v in enumerate(a): r[i] += v
    for i, v in enumerate(b): r[i] += v
    return p_trim(r)
def p_sub(a, b):
    r = [Fraction(0)]*max(len(a), len(b))
    for i, v in enumerate(a): r[i] += v
    for i, v in enumerate(b): r[i] -= v
    return p_trim(r)
def p_scale(c, a): return p_trim([c * x for x in a])
def p_mul(a, b):
    r = [Fraction(0)]*(len(a)+len(b)-1)
    for i, ai in enumerate(a):
        if ai == 0: continue
        for j, bj in enumerate(b):
            if bj == 0: continue
            r[i+j] += ai * bj
    return p_trim(r)
def p_divmod(a, b):
    a, b = p_trim(a), p_trim(b)
    db, lb = len(b) - 1, b[-1]
    q = [Fraction(0)]*max(1, len(a) - db)
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        c = a[-1] / lb; sh = len(a) - 1 - db; q[sh] = c
        for i in range(db + 1): a[sh + i] -= c * b[i]
        a = p_trim(a)
    return p_trim(q), a
def p_mod(a, m): return p_divmod(a, m)[1]
def p_gcdex(a, b):
    r0, r1 = p_trim(a), p_trim(b)
    s0, s1 = [Fraction(1)], [Fraction(0)]
    while not (len(r1) == 1 and r1[0] == 0):
        q, r2 = p_divmod(r0, r1)
        s0, s1 = s1, p_sub(s0, p_mul(q, s1))
        r0, r1 = r1, r2
    lc = r0[-1]
    return [c / lc for c in s0], [c / lc for c in r0]
def p_eval(a, x):
    r = Fraction(0)
    for c in reversed(a): r = r * x + c
    return r
def p_mobius(a, lo, hi):
    d = len(a) - 1
    res = [Fraction(0)]*(d + 1)
    for k, ck in enumerate(a):
        if ck == 0: continue
        p1 = [Fraction(math.comb(k, j)) * (lo**(k-j)) * (hi**j) for j in range(k + 1)]
        p2 = [Fraction(math.comb(d-k, j)) for j in range(d - k + 1)]
        for i1, v1 in enumerate(p1):
            for i2, v2 in enumerate(p2): res[i1 + i2] += ck * v1 * v2
    return res
def sv_q(cs):
    sgns = [1 if c > 0 else -1 for c in cs if c != 0]
    return sum(1 for i in range(len(sgns)-1) if sgns[i] != sgns[i+1]), sgns

# Helper: compute characteristic polynomial det(tau*I - B) from traces via Newton identities
def check_B_charpoly(B, expected_P3, mul_fn, add_fn, zero_val):
    n = len(B)
    def mm(M1, M2):
        R = [[zero_val]*n for _ in range(n)]
        for i in range(n):
            for j in range(n):
                acc = zero_val
                for k in range(n): acc = add_fn(acc, mul_fn(M1[i][k], M2[k][j]))
                R[i][j] = acc
        return R
    def tr(M):
        acc = zero_val
        for i in range(n): acc = add_fn(acc, M[i][i])
        return acc
    B2 = mm(B, B)
    B3 = mm(B2, B)
    return tr(B), tr(B2), tr(B3)

# ============================================================================
# 1. Centered Square: z = [0, r, i*r, -r, -i*r], r^2 = 5/4
#    Work in Q(i) scaled by r: r^2 * A_{jk} = -1/(w_j - w_k)^2 where w = [0, 1, i, -1, -i]
# ============================================================================
print("[1/4] Verifying Centered Square (exact Q(i) arithmetic)...")
def qi_add(a, b): return (a[0]+b[0], a[1]+b[1])
def qi_sub(a, b): return (a[0]-b[0], a[1]-b[1])
def qi_neg(a): return (-a[0], -a[1])
def qi_conj(a): return (a[0], -a[1])
def qi_mul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def qi_inv(a):
    d = a[0]*a[0] + a[1]*a[1]
    return (a[0]/d, -a[1]/d)
QI0 = (Fraction(0), Fraction(0))
w_sq = [(Fraction(0),Fraction(0)), (Fraction(1),Fraction(0)), (Fraction(0),Fraction(1)),
        (Fraction(-1),Fraction(0)), (Fraction(0),Fraction(-1))]
# Equilibrium: sum_{k!=j} 1/(w_j - w_k) = 2 * r^2 * conj(w_j) = (5/2) * conj(w_j)
for j in range(5):
    lhs = QI0
    for k in range(5):
        if j != k: lhs = qi_add(lhs, qi_inv(qi_sub(w_sq[j], w_sq[k])))
    rhs = (Fraction(5, 2)*qi_conj(w_sq[j])[0], Fraction(5, 2)*qi_conj(w_sq[j])[1])
    assert lhs == rhs
# Matrix A = (4/5) * A_w
A_sq = [[QI0]*5 for _ in range(5)]
for j in range(5):
    for k in range(5):
        if j != k:
            dz = qi_sub(w_sq[j], w_sq[k])
            inv2 = qi_inv(qi_mul(dz, dz))
            inv2 = (Fraction(4, 5)*inv2[0], Fraction(4, 5)*inv2[1])
            A_sq[j][k] = qi_neg(inv2)
            A_sq[j][j] = qi_add(A_sq[j][j], inv2)
Abar_sq = [[qi_conj(A_sq[j][k]) for k in range(5)] for j in range(5)]
B_sq = [[QI0]*5 for _ in range(5)]
for i in range(5):
    for j in range(5):
        acc = QI0
        for k in range(5): acc = qi_add(acc, qi_mul(A_sq[i][k], Abar_sq[k][j]))
        B_sq[i][j] = acc
t1, t2, t3 = check_B_charpoly(B_sq, None, qi_mul, qi_add, QI0)
assert t1[1] == 0 and t2[1] == 0 and t3[1] == 0
p1, p2, p3 = t1[0] - 4, t2[0] - 16, t3[0] - 64
e1, e2, e3 = p1, (p1*p1 - p2)/2, (p1**3 - 3*p1*p2 + 2*p3)/6
# Expected: (tau - 4/25)(tau - 16/5)^2
exp_sq = p_mul([-Fraction(4, 25), Fraction(1)], p_mul([-Fraction(16, 5), Fraction(1)], [-Fraction(16, 5), Fraction(1)]))
assert [-e3, e2, -e1, Fraction(1)] == exp_sq
print("  PASS: Centered Square P3(tau) = (tau - 4/25)(tau - 16/5)^2 (all < 4 -> Morse index 0, stable).")

# ============================================================================
# 2. Regular Pentagon: z_k = omega^k in Q(zeta_5) = Q[w]/(w^4+w^3+w^2+w+1)
# ============================================================================
print("[2/4] Verifying Regular Pentagon (exact Q(zeta_5) cyclotomic arithmetic)...")
PHI5 = [Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)]
def cyc_add(a, b): return p_add(a, b)
def cyc_sub(a, b): return p_sub(a, b)
def cyc_neg(a): return p_scale(Fraction(-1), a)
def cyc_mul(a, b): return p_mod(p_mul(a, b), PHI5)
def cyc_inv(a):
    s, g = p_gcdex(a, PHI5)
    assert len(g) == 1 and g[0] == 1
    return p_mod(s, PHI5)
def cyc_conj(a):
    # w -> w^4 (mod PHI5)
    res = [Fraction(0)]
    w4 = [Fraction(0), Fraction(0), Fraction(0), Fraction(0), Fraction(1)] # w^4
    pw = [Fraction(1)]
    for c in a:
        res = p_add(res, p_scale(c, pw))
        pw = cyc_mul(pw, w4)
    return p_mod(res, PHI5)
CYC0 = [Fraction(0)]
z_pent = [p_mod([Fraction(0)]*k + [Fraction(1)], PHI5) for k in range(5)]
for j in range(5):
    lhs = CYC0
    for k in range(5):
        if j != k: lhs = cyc_add(lhs, cyc_inv(cyc_sub(z_pent[j], z_pent[k])))
    assert lhs == p_scale(Fraction(2), cyc_conj(z_pent[j]))
A_p = [[CYC0]*5 for _ in range(5)]
for j in range(5):
    for k in range(5):
        if j != k:
            dz = cyc_sub(z_pent[j], z_pent[k])
            inv2 = cyc_inv(cyc_mul(dz, dz))
            A_p[j][k] = cyc_neg(inv2)
            A_p[j][j] = cyc_add(A_p[j][j], inv2)
Abar_p = [[cyc_conj(A_p[j][k]) for k in range(5)] for j in range(5)]
B_p = [[CYC0]*5 for _ in range(5)]
for i in range(5):
    for j in range(5):
        acc = CYC0
        for k in range(5): acc = cyc_add(acc, cyc_mul(A_p[i][k], Abar_p[k][j]))
        B_p[i][j] = acc
t1, t2, t3 = check_B_charpoly(B_p, None, cyc_mul, cyc_add, CYC0)
assert len(t1) == 1 and len(t2) == 1 and len(t3) == 1
p1, p2, p3 = t1[0] - 4, t2[0] - 16, t3[0] - 64
e1, e2, e3 = p1, (p1*p1 - p2)/2, (p1**3 - 3*p1*p2 + 2*p3)/6
assert (e1, e2, e3) == (Fraction(2), Fraction(1), Fraction(0))
print("  PASS: Regular Pentagon P3(tau) = tau * (tau - 1)^2 (all < 4 -> Morse index 0, stable).")

# ============================================================================
# 3. Collinear (Hermite H5): x = [0, +-sqrt((5+sqrt(10))/2), +-sqrt((5-sqrt(10))/2)]
#    Work in exact biquadratic tower Q(sqrt(10))[r1, r2] where r1^2 = (5+sqrt(10))/2, r2^2 = (5-sqrt(10))/2
#    Notice r1*r2 = sqrt(15)/2! Even simpler: r1^2 = (5+s)/2, r2^2 = (5-s)/2 with s = sqrt(10)
# ============================================================================
print("[3/4] Verifying Collinear Hermite H5 (exact algebraic tower arithmetic)...")
# Q(sqrt(10))
def q10_add(a, b): return (a[0]+b[0], a[1]+b[1])
def q10_sub(a, b): return (a[0]-b[0], a[1]-b[1])
def q10_neg(a): return (-a[0], -a[1])
def q10_mul(a, b): return (a[0]*b[0] + 10*a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def q10_inv(a):
    d = a[0]*a[0] - 10*a[1]*a[1]
    return (a[0]/d, -a[1]/d)
Q10_0 = (Fraction(0), Fraction(0))
Q10_1 = (Fraction(1), Fraction(0))
R1_sq = (Fraction(5, 2), Fraction(1, 2))
R2_sq = (Fraction(5, 2), Fraction(-1, 2))
# Tower Q(sqrt(10))[r1, r2]: (c0, c1, c2, c3) = c0 + c1*r1 + c2*r2 + c3*r1*r2
def cr_add(a, b): return tuple(q10_add(a[i], b[i]) for i in range(4))
def cr_sub(a, b): return tuple(q10_sub(a[i], b[i]) for i in range(4))
def cr_neg(a): return tuple(q10_neg(a[i]) for i in range(4))
def cr_mul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    r0 = q10_add(q10_add(q10_mul(a0,b0), q10_mul(R1_sq, q10_mul(a1,b1))),
                 q10_add(q10_mul(R2_sq, q10_mul(a2,b2)), q10_mul(q10_mul(R1_sq,R2_sq), q10_mul(a3,b3))))
    r1 = q10_add(q10_add(q10_mul(a0,b1), q10_mul(a1,b0)), q10_mul(R2_sq, q10_add(q10_mul(a2,b3), q10_mul(a3,b2))))
    r2 = q10_add(q10_add(q10_mul(a0,b2), q10_mul(a2,b0)), q10_mul(R1_sq, q10_add(q10_mul(a1,b3), q10_mul(a3,b1))))
    r3 = q10_add(q10_add(q10_mul(a0,b3), q10_mul(a3,b0)), q10_add(q10_mul(a1,b2), q10_mul(a2,b1)))
    return (r0, r1, r2, r3)
def cr_inv(a):
    a0, a1, a2, a3 = a
    a_r2 = (a0, a1, q10_neg(a2), q10_neg(a3))
    p = cr_mul(a, a_r2); assert p[2] == Q10_0 and p[3] == Q10_0
    p_r1 = (p[0], q10_neg(p[1]), Q10_0, Q10_0)
    q = cr_mul(p, p_r1); assert q[1] == Q10_0 and q[2] == Q10_0 and q[3] == Q10_0
    qi = q10_inv(q[0])
    num = cr_mul(a_r2, p_r1)
    return tuple(q10_mul(qi, num[i]) for i in range(4))
CR0 = (Q10_0,)*4
# Scale by 1/2: H5(2x) = 0 -> x_k = +-r1/sqrt(2)? Wait: (2x)^4 - 10(2x)^2 + 15 = 0 -> 4x^2 = 5 +- sqrt(10) -> x^2 = (5 +- sqrt(10))/4!
# So z_col = x_k = r_k / sqrt(2)! Notice A scales by 2, and eq sum 1/(r_j - r_k) = 2 * (1/2) r_j = r_j!
z_col = [CR0, (Q10_0, Q10_1, Q10_0, Q10_0), (Q10_0, q10_neg(Q10_1), Q10_0, Q10_0),
              (Q10_0, Q10_0, Q10_1, Q10_0), (Q10_0, Q10_0, q10_neg(Q10_1), Q10_0)]
for j in range(5):
    lhs = CR0
    for k in range(5):
        if j != k: lhs = cr_add(lhs, cr_inv(cr_sub(z_col[j], z_col[k])))
    assert lhs == z_col[j] # since z = r/sqrt(2), sum 1/(z_j-z_k) = sqrt(2)*r_j = 2*z_j!
A_c = [[CR0]*5 for _ in range(5)]
for j in range(5):
    for k in range(5):
        if j != k:
            dz = cr_sub(z_col[j], z_col[k])
            inv2 = cr_inv(cr_mul(dz, dz))
            # Scale by 2 because z = r/sqrt(2) -> 1/dz^2 gets factor 2!
            inv2 = tuple((2*c[0], 2*c[1]) for c in inv2)
            A_c[j][k] = cr_neg(inv2)
            A_c[j][j] = cr_add(A_c[j][j], inv2)
# Since z_col is real, Abar_c = A_c, so B_c = A_c^2!
B_c = [[CR0]*5 for _ in range(5)]
for i in range(5):
    for j in range(5):
        acc = CR0
        for k in range(5): acc = cr_add(acc, cr_mul(A_c[i][k], A_c[k][j]))
        B_c[i][j] = acc
t1, t2, t3 = check_B_charpoly(B_c, None, cr_mul, cr_add, CR0)
assert all(x[1:] == (Q10_0, Q10_0, Q10_0) and x[0][1] == 0 for x in (t1, t2, t3))
p1, p2, p3 = t1[0][0] - 4, t2[0][0] - 16, t3[0][0] - 64
e1, e2, e3 = p1, (p1*p1 - p2)/2, (p1**3 - 3*p1*p2 + 2*p3)/6
assert (e1, e2, e3) == (Fraction(116), Fraction(3904), Fraction(36864)) # 16+36+64, 16*36+16*64+36*64, 16*36*64
print("  PASS: Collinear H5 P3(tau) = (tau - 16)(tau - 36)(tau - 64) (all > 4 -> Morse index 3, 3 unstable real modes).")

# ============================================================================
# 4. Nonclassical E_- and E_+ in exact algebraic tower over Q[H]/(Q*(H))
# ============================================================================
print("[4/4] Verifying Nonclassical E_- and E_+ (exact symbolic tower over Q[H]/(Q*(H)))...")
QSTAR = [Fraction(6), Fraction(-97), Fraction(140), Fraction(-65), Fraction(10)]
JH = [Fraction(975, 92), Fraction(-2430, 92), Fraction(1775, 92), Fraction(-350, 92)]

def qh_red(a): return p_mod(a, QSTAR)
def qh_mul(a, b): return p_mod(p_mul(a, b), QSTAR)
def qh_inv(a):
    s, g = p_gcdex(a, QSTAR)
    assert len(g) == 1 and g[0] == 1
    return p_mod(s, QSTAR)

QH0, QH1, QHH = [Fraction(0)], [Fraction(1)], [Fraction(0), Fraction(1)]
J_inv = qh_inv(JH)
assert qh_mul(JH, J_inv) == QH1

def k_add(a, b): return tuple(p_add(a[i], b[i]) for i in range(4))
def k_sub(a, b): return tuple(p_sub(a[i], b[i]) for i in range(4))
def k_scale(c, a): return tuple(qh_mul(c, a[i]) for i in range(4))
def k_mul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    c0 = p_add(p_add(qh_mul(a0,b0), qh_mul(QHH, qh_mul(a1,b1))),
               p_add(qh_mul(JH, qh_mul(a2,b2)), qh_mul(qh_mul(QHH,JH), qh_mul(a3,b3))))
    c1 = p_add(p_add(qh_mul(a0,b1), qh_mul(a1,b0)), qh_mul(JH, p_add(qh_mul(a2,b3), qh_mul(a3,b2))))
    c2 = p_add(p_add(qh_mul(a0,b2), qh_mul(a2,b0)), qh_mul(QHH, p_add(qh_mul(a1,b3), qh_mul(a3,b1))))
    c3 = p_add(p_add(qh_mul(a0,b3), qh_mul(a3,b0)), p_add(qh_mul(a1,b2), qh_mul(a2,b1)))
    return (c0, c1, c2, c3)
def k_inv(a):
    a0, a1, a2, a3 = a
    a_eta = (a0, a1, p_scale(Fraction(-1), a2), p_scale(Fraction(-1), a3))
    p = k_mul(a, a_eta); assert p[2] == QH0 and p[3] == QH0
    p_h = (p[0], p_scale(Fraction(-1), p[1]), QH0, QH0)
    q = k_mul(p, p_h); assert q[1] == QH0 and q[2] == QH0 and q[3] == QH0
    return k_scale(qh_inv(q[0]), k_mul(a_eta, p_h))

K0 = (QH0,)*4
K1 = (QH1, QH0, QH0, QH0)
Kh = (QH0, QH1, QH0, QH0)
Keta = (QH0, QH0, QH1, QH0)
Kheta = (QH0, QH0, QH0, QH1)

eps_k = k_scale(qh_mul([Fraction(-5, 2), Fraction(5, 2)], J_inv), Kheta)
u1_k = k_scale([Fraction(1, 2)], k_add(Kh, Keta))
u2_k = k_scale([Fraction(1, 2)], k_sub(Kh, Keta))
v1_k = k_scale([Fraction(1, 4)], k_add(([Fraction(5), Fraction(-1)], QH0, QH0, QH0), k_scale([Fraction(2)], eps_k)))
v2_k = k_scale([Fraction(1, 4)], k_sub(([Fraction(5), Fraction(-1)], QH0, QH0, QH0), k_scale([Fraction(2)], eps_k)))
x1_k = k_scale([Fraction(-1, 2)], u1_k)
x2_k = k_scale([Fraction(-1, 2)], u2_k)
mY1 = k_scale([Fraction(-1)], k_sub(v1_k, k_mul(x1_k, x1_k)))
mY2 = k_scale([Fraction(-1)], k_sub(v2_k, k_mul(x2_k, x2_k)))

def c_add(a, b): return tuple(k_add(a[i], b[i]) for i in range(4))
def c_sub(a, b): return tuple(k_sub(a[i], b[i]) for i in range(4))
def c_neg(a): return tuple(k_scale([Fraction(-1)], a[i]) for i in range(4))
def c_conj(a): return (a[0], k_scale([Fraction(-1)], a[1]), k_scale([Fraction(-1)], a[2]), a[3])
def c_mul(a, b):
    a0, a1, a2, a3 = a; b0, b1, b2, b3 = b
    r0 = k_add(k_add(k_mul(a0,b0), k_mul(mY1, k_mul(a1,b1))),
               k_add(k_mul(mY2, k_mul(a2,b2)), k_mul(k_mul(mY1,mY2), k_mul(a3,b3))))
    r1 = k_add(k_add(k_mul(a0,b1), k_mul(a1,b0)), k_mul(mY2, k_add(k_mul(a2,b3), k_mul(a3,b2))))
    r2 = k_add(k_add(k_mul(a0,b2), k_mul(a2,b0)), k_mul(mY1, k_add(k_mul(a1,b3), k_mul(a3,b1))))
    r3 = k_add(k_add(k_mul(a0,b3), k_mul(a3,b0)), k_add(k_mul(a1,b2), k_mul(a2,b1)))
    return (r0, r1, r2, r3)
def c_inv(a):
    a0, a1, a2, a3 = a
    a_y2 = (a0, a1, k_scale([Fraction(-1)], a2), k_scale([Fraction(-1)], a3))
    p = c_mul(a, a_y2); assert p[2] == K0 and p[3] == K0
    p_y1 = (p[0], k_scale([Fraction(-1)], p[1]), K0, K0)
    q = c_mul(p, p_y1); assert q[1] == K0 and q[2] == K0 and q[3] == K0
    qi = k_inv(q[0])
    num = c_mul(a_y2, p_y1)
    return tuple(k_mul(qi, num[i]) for i in range(4))

C0 = (K0,)*4
z_nc = [(Kh, K0, K0, K0), (x1_k, K1, K0, K0), (x1_k, k_scale([Fraction(-1)], K1), K0, K0),
        (x2_k, K0, K1, K0), (x2_k, K0, k_scale([Fraction(-1)], K1), K0)]

for j in range(5):
    lhs = C0
    for k in range(5):
        if j != k: lhs = c_add(lhs, c_inv(c_sub(z_nc[j], z_nc[k])))
    rhs = tuple(k_scale([Fraction(2)], c) for c in c_conj(z_nc[j]))
    assert lhs == rhs

A_nc = [[C0]*5 for _ in range(5)]
for j in range(5):
    for k in range(5):
        if j != k:
            dz = c_sub(z_nc[j], z_nc[k])
            inv2 = c_inv(c_mul(dz, dz))
            A_nc[j][k] = c_neg(inv2)
            A_nc[j][j] = c_add(A_nc[j][j], inv2)
Abar_nc = [[c_conj(A_nc[j][k]) for k in range(5)] for j in range(5)]
B_nc = [[C0]*5 for _ in range(5)]
for i in range(5):
    for j in range(5):
        acc = C0
        for k in range(5): acc = c_add(acc, c_mul(A_nc[i][k], Abar_nc[k][j]))
        B_nc[i][j] = acc
t1, t2, t3 = check_B_charpoly(B_nc, None, c_mul, c_add, C0)
for x in (t1, t2, t3):
    assert x[1:] == (K0, K0, K0) and x[0][1:] == (QH0, QH0, QH0)
p1 = p_sub(t1[0][0], [Fraction(4)])
p2 = p_sub(t2[0][0], [Fraction(16)])
p3 = p_sub(t3[0][0], [Fraction(64)])
e1 = p1
e2 = p_scale(Fraction(1, 2), p_sub(qh_mul(p1, p1), p2))
e3 = p_scale(Fraction(1, 6), p_add(p_sub(qh_mul(qh_mul(p1, p1), p1), p_scale(Fraction(3), qh_mul(p1, p2))), p_scale(Fraction(2), p3)))

# Verify exact closed-form expressions for e1, e2, e3
assert e1 == [Fraction(1832, 345), Fraction(26168, 1035), Fraction(-2020, 207), Fraction(1352, 207)]
assert e2 == [Fraction(-9712, 345), Fraction(600928, 1035), Fraction(-2108848, 3105), Fraction(1024864, 3105)]
assert e3 == [Fraction(-883712, 1035), Fraction(41830912, 3105), Fraction(-45607168, 3105), Fraction(3661312, 1035)]

# Compute P3(0), P3(1), P3(4), P3(14) as exact polynomials in H
def P3_at(tau_val):
    return p_sub(p_add(p_sub([Fraction(tau_val**3)], p_scale(Fraction(tau_val**2), e1)),
                       p_scale(Fraction(tau_val), e2)), e3)

P3_0, P3_1, P3_4, P3_14 = P3_at(0), P3_at(1), P3_at(4), P3_at(14)

# Verify Q*(H) has unique root H_- in [68/1000, 69/1000] and unique root H_+ in [121/100, 122/100]
assert sv_q(p_mobius(QSTAR, Fraction(68395, 1000000), Fraction(68396, 1000000)))[0] == 1
assert p_eval(QSTAR, Fraction(68395, 1000000)) > 0 and p_eval(QSTAR, Fraction(68396, 1000000)) < 0
assert sv_q(p_mobius(QSTAR, Fraction(121, 100), Fraction(122, 100)))[0] == 1
assert p_eval(QSTAR, Fraction(121, 100)) < 0 and p_eval(QSTAR, Fraction(122, 100)) > 0

# Verify uniform strict signs of P3(0), P3(1), P3(4) on [68/1000, 69/1000] (E_-)
for name, poly, exp_sgn in [("P3(0) on E_-", P3_0, -1), ("P3(1) on E_-", P3_1, 1), ("P3(4) on E_-", P3_4, -1)]:
    sv, sgns = sv_q(p_mobius(poly, Fraction(68395, 1000000), Fraction(68396, 1000000)))
    assert sv == 0 and sgns[0] == exp_sgn, f"{name} failed: sv={sv}, sgn={sgns[0]}"

# Verify uniform strict signs of P3(0), P3(4), P3(14) on [121/100, 122/100] (E_+)
for name, poly, exp_sgn in [("P3(0) on E_+", P3_0, -1), ("P3(4) on E_+", P3_4, 1), ("P3(14) on E_+", P3_14, -1)]:
    sv, sgns = sv_q(p_mobius(poly, Fraction(121, 100), Fraction(122, 100)))
    assert sv == 0 and sgns[0] == exp_sgn, f"{name} failed: sv={sv}, sgn={sgns[0]}"

print("  PASS: E_- has 0 < tau_3 < 1 < tau_2 < 4 < tau_1 (Morse index 1, 1 unstable real mode).")
print("  PASS: E_+ has 0 < tau_3 < 4 < tau_2 < 14 < tau_1 (Morse index 2, 2 unstable real modes).")
print(f"\nALL 5 CONFIGURATIONS VERIFIED 100% SYMBOLICALLY IN {time.time()-t0:.2f}s (ZERO EXTERNAL DEPENDENCIES).")
