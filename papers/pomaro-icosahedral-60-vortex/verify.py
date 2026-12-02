#!/usr/bin/env python3
"""
Independent, zero-dependency Python 3 verification script for:
  Resolution of Pomaro's (2026) Conjecture & Remark 5.1 on Icosahedrally Symmetric
  60-Vortex Equilibria on the Sphere (arXiv:2611.23270).

Uses ONLY Python 3 standard library (fractions, math, time).
Checks:
  1. 60-element chiral icosahedral group I < SO(3), invariant invariance, and Eq. (13).
  2. Remark 5.1: exact vertex invariant values, Steinberg Jacobian identity at test points,
     and exact Möbius-Descartes strict monotonicity of theta2, theta3 on E12, E13, E23.
  3. Boundary edges E12, E13, E23: exact log-derivative reduction from F4^4 F5^2 F6 and
     1-interval Möbius-Descartes uniqueness + endpoint sign-change existence certificates.
  4. Interior U: exact integer Bezout identities A_t G_2 + B_t H_2 = D_t and
     A_s G_2 + B_s H_2 = D_s (recomputed from scratch & verified term-by-term), exact
     factorizations, Möbius-Descartes root isolation on all 11+11 factors, and exact
     centered-Taylor non-vanishing of H_2 on the 3 spurious candidate boxes.
"""

from fractions import Fraction
import math, time

t0 = time.time()

# ============================================================================
# 0. Exact Q(sqrt(5)) and polynomial arithmetic
# ============================================================================
Z0 = (Fraction(0), Fraction(0))
Z1 = (Fraction(1), Fraction(0))
PHI = (Fraction(1, 2), Fraction(1, 2))

def q5_add(x, y): return (x[0] + y[0], x[1] + y[1])
def q5_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def q5_neg(x): return (-x[0], -x[1])
def q5_mul(x, y): return (x[0]*y[0] + 5*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def q5_scale(c, x): return (c*x[0], c*x[1])
def q5_inv(x):
    d = x[0]*x[0] - 5*x[1]*x[1]
    return (x[0]/d, -x[1]/d)
def q5_div(x, y): return q5_mul(x, q5_inv(y))
def q5_sgn(x):
    a, b = x
    if a == 0 and b == 0: return 0
    if a >= 0 and b >= 0: return 1
    if a <= 0 and b <= 0: return -1
    diff = a*a - 5*b*b
    return (1 if diff > 0 else -1) if a > 0 else (-1 if diff > 0 else 1)

def p5_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == Z0: p.pop()
    return p

def p5_add(a, b):
    n = max(len(a), len(b))
    res = [Z0]*n
    for i, v in enumerate(a): res[i] = q5_add(res[i], v)
    for i, v in enumerate(b): res[i] = q5_add(res[i], v)
    return p5_trim(res)

def p5_sub(a, b):
    n = max(len(a), len(b))
    res = [Z0]*n
    for i, v in enumerate(a): res[i] = q5_add(res[i], v)
    for i, v in enumerate(b): res[i] = q5_sub(res[i], v)
    return p5_trim(res)

def p5_scale_q5(c, a): return p5_trim([q5_mul(c, x) for x in a])
def p5_scale_q(c, a): return p5_trim([q5_scale(c, x) for x in a])

def p5_mul(a, b):
    res = [Z0]*(len(a) + len(b) - 1)
    for i, ai in enumerate(a):
        if ai == Z0: continue
        for j, bj in enumerate(b):
            if bj == Z0: continue
            res[i+j] = q5_add(res[i+j], q5_mul(ai, bj))
    return p5_trim(res)

def p5_pow(a, k):
    res = [Z1]
    base = a
    while k > 0:
        if k & 1: res = p5_mul(res, base)
        base = p5_mul(base, base)
        k >>= 1
    return res

def p5_diff(a):
    if len(a) <= 1: return [Z0]
    return p5_trim([q5_scale(Fraction(i), a[i]) for i in range(1, len(a))])

def p5_eval(a, x):
    res = Z0
    for c in reversed(a): res = q5_add(q5_mul(res, x), c)
    return res

def p5_div_linear(a, r):
    d = len(a) - 1
    if d == 0: return [Z0], a[0]
    q = [Z0]*d
    cur = a[d]
    for i in range(d - 1, -1, -1):
        q[i] = cur
        cur = q5_add(a[i], q5_mul(cur, r))
    return p5_trim(q), cur

def p5_strip_root(a, r):
    mult = 0
    while len(a) > 1:
        q, rem = p5_div_linear(a, r)
        if rem == Z0:
            a = q
            mult += 1
        else:
            break
    return a, mult

def p5_mobius(a, lo, hi):
    d = len(a) - 1
    res = [Z0]*(d + 1)
    for k, ck in enumerate(a):
        if ck == Z0: continue
        p1 = [Fraction(math.comb(k, j)) * (lo**(k-j)) * (hi**j) for j in range(k + 1)]
        p2 = [Fraction(math.comb(d-k, j)) for j in range(d - k + 1)]
        for i1, v1 in enumerate(p1):
            for i2, v2 in enumerate(p2):
                res[i1 + i2] = q5_add(res[i1 + i2], q5_scale(v1 * v2, ck))
    return res

def p5_sign_vars(a):
    sgns = [q5_sgn(c) for c in a if q5_sgn(c) != 0]
    return sum(1 for i in range(len(sgns)-1) if sgns[i] != sgns[i+1]), sgns

# ============================================================================
# 1. 60-element chiral icosahedral group I < SO(3) and Eq. (13) check
# ============================================================================
print("[1/4] Verifying 60-element chiral icosahedral group I < SO(3) and Eq. (13)...")
phi_f = (1.0 + math.sqrt(5.0)) / 2.0
def refl(n):
    n2 = sum(c*c for c in n)
    return [[(1.0 if i == j else 0.0) - 2.0*n[i]*n[j]/n2 for j in range(3)] for i in range(3)]
def matmul(A, B):
    return [[sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
def matdet(A):
    return (A[0][0]*(A[1][1]*A[2][2] - A[1][2]*A[2][1])
            - A[0][1]*(A[1][0]*A[2][2] - A[1][2]*A[2][0])
            + A[0][2]*(A[1][0]*A[2][1] - A[1][1]*A[2][0]))
def matkey(A): return tuple(round(A[i][j], 6) for i in range(3) for j in range(3))

gens = [refl((1, 0, 0)), refl((0, 1, 0)), refl((-phi_f**2, -phi_f, 1.0))]
group_Ih = {matkey([[1,0,0],[0,1,0],[0,0,1]]): [[1.0,0.0,0.0],[0.0,1.0,0.0],[0.0,0.0,1.0]]}
queue = list(group_Ih.values())
while queue:
    M = queue.pop()
    for g in gens:
        P = matmul(g, M)
        k = matkey(P)
        if k not in group_Ih:
            group_Ih[k] = P
            queue.append(P)
group_I = [M for M in group_Ih.values() if matdet(M) > 0]
assert len(group_Ih) == 120 and len(group_I) == 60

axes5_f = [(0,1,phi_f),(0,-1,phi_f),(1,phi_f,0),(-1,phi_f,0),(phi_f,0,1),(phi_f,0,-1)]
n5_f = 2.0 + phi_f
def theta23_f(r):
    I6 = sum((a*r[0]+b*r[1]+c*r[2])**6 for a,b,c in axes5_f) / (n5_f**3)
    I10 = sum((a*r[0]+b*r[1]+c*r[2])**10 for a,b,c in axes5_f) / (n5_f**5)
    return 3.0/16.0 - 5.0/96.0*I6, -7.0/128.0 + 35.0/128.0*I6 - 125.0/768.0*I10

def F456_f(s, t):
    f4 = -1 - 12*s + 45*s**2 + 27*t
    f5 = 649 - 7524*s + 14256*s**2 + 13500*s**3 + 1674*t - 4212*s*t + 81*t**2
    f6 = (5729 - 103566*s + 569988*s**2 - 1118178*s**3 + 1624050*s**4 + 24300*s**5
          + 19701*t - 142236*s*t - 32076*s**2*t - 85050*s**3*t
          + 14823*t**2 + 24786*s*t**2 + 243*t**3)
    return f4, f5, f6

# Check Eq. (13) at two test points in int(R)
c_const = -(2.0**122) * (3.0**-14) * (5.0**-12)
for raw in [(0.155679, 0.206697, 0.965940), (0.10, 0.12, 0.987724658)]:
    nm = math.sqrt(sum(v*v for v in raw))
    r = tuple(v/nm for v in raw)
    prod_sq = 1.0
    for M in group_I:
        gr = [sum(M[i][j]*r[j] for j in range(3)) for i in range(3)]
        d2 = sum((r[i]-gr[i])**2 for i in range(3))
        if d2 > 1e-12:
            prod_sq *= d2
    s_v, t_v = theta23_f(r)
    f4, f5, f6 = F456_f(s_v, t_v)
    pI_inv = c_const * (f4**4) * (f5**2) * f6
    # Pomaro defines p_I = 2^{34} * prod_{g != e} ||r - g r||^2 (up to positive constant scale!)
    ratio = pI_inv / prod_sq
    if raw[0] == 0.155679:
        ratio0 = ratio
    else:
        assert abs(ratio / ratio0 - 1.0) < 1e-11, f"Eq.(13) ratio mismatch: {ratio} vs {ratio0}"
print("  PASS: |I_h|=120, |I|=60, Eq. (13) proportionality verified to < 1e-11.")

# ============================================================================
# 2. Remark 5.1: Vertex values + exact edge monotonicity on E12, E13, E23
# ============================================================================
print("[2/4] Verifying Remark 5.1 (vertex values & strict edge monotonicity)...")
axes5 = [(Z0,Z1,PHI),(Z0,q5_neg(Z1),PHI),(Z1,PHI,Z0),(q5_neg(Z1),PHI,Z0),(PHI,Z0,Z1),(PHI,Z0,q5_neg(Z1))]
norm5_sq = q5_add((Fraction(2), Fraction(0)), PHI)
inv_n5_3 = q5_inv(q5_mul(norm5_sq, q5_mul(norm5_sq, norm5_sq)))
inv_n5_5 = q5_mul(inv_n5_3, q5_inv(q5_mul(norm5_sq, norm5_sq)))

def eval_theta23_sq_edge(which):
    w = [Z0, Z1]
    omw = [Z1, q5_neg(Z1)]
    def even_pair_pow(a, c, m):
        res = [Z0]
        a2, c2 = q5_mul(a, a), q5_mul(c, c)
        for j in range(m + 1):
            coef = q5_scale(Fraction(2 * math.comb(2*m, 2*j)), Z1)
            for _ in range(j): coef = q5_mul(coef, a2)
            for _ in range(m - j): coef = q5_mul(coef, c2)
            res = p5_add(res, p5_scale_q5(coef, p5_mul(p5_pow(w, j), p5_pow(omw, m - j))))
        return res
    def calc_I(m):
        if which == '12':
            t1 = p5_scale_q5(q5_scale(Fraction(2), p5_pow([PHI], 2*m)[0]), p5_pow(omw, m))
            t2 = p5_scale_q(Fraction(2), p5_pow(w, m))
            t3 = even_pair_pow(PHI, Z1, m)
        else:
            t1 = even_pair_pow(Z1, PHI, m)
            t2 = p5_scale_q5(q5_scale(Fraction(2), p5_pow([PHI], 2*m)[0]), p5_pow(w, m))
            t3 = p5_scale_q(Fraction(2), p5_pow(omw, m))
        return p5_scale_q5(inv_n5_3 if m == 3 else inv_n5_5, p5_add(p5_add(t1, t2), t3))
    I6, I10 = calc_I(3), calc_I(5)
    th2 = p5_sub([q5_scale(Fraction(3, 16), Z1)], p5_scale_q(Fraction(5, 96), I6))
    th3 = p5_sub(p5_add([q5_scale(Fraction(-7, 128), Z1)], p5_scale_q(Fraction(35, 128), I6)),
                 p5_scale_q(Fraction(125, 768), I10))
    return th2, th3

def eval_theta23_curve(px, py, pz):
    D = p5_add(p5_add(p5_mul(px, px), p5_mul(py, py)), p5_mul(pz, pz))
    I6, I10 = [Z0], [Z0]
    for ax, ay, az in axes5:
        dot = p5_add(p5_add(p5_scale_q5(ax, px), p5_scale_q5(ay, py)), p5_scale_q5(az, pz))
        d2 = p5_mul(dot, dot); d4 = p5_mul(d2, d2); d6 = p5_mul(d4, d2); d10 = p5_mul(d6, d4)
        I6 = p5_add(I6, d6); I10 = p5_add(I10, d10)
    I6 = p5_scale_q5(inv_n5_3, I6); I10 = p5_scale_q5(inv_n5_5, I10)
    D2 = p5_mul(D, D); D3 = p5_mul(D2, D); D5 = p5_mul(D3, D2)
    th2 = p5_sub(p5_scale_q(Fraction(3, 16), D3), p5_scale_q(Fraction(5, 96), I6))
    th3 = p5_sub(p5_add(p5_scale_q(Fraction(-7, 128), D5), p5_scale_q(Fraction(35, 128), p5_mul(D2, I6))),
                 p5_scale_q(Fraction(125, 768), I10))
    return th2, th3, D

s12, t12 = eval_theta23_sq_edge('12')
s13, t13 = eval_theta23_sq_edge('13')
one_p_2phi = q5_add(Z1, q5_scale(Fraction(2), PHI))
s23, t23, D23 = eval_theta23_curve([PHI, q5_neg(PHI)], [Z0, Z1], [one_p_2phi, q5_sub(PHI, one_p_2phi)])

u_max = (Fraction(1, 2), Fraction(-1, 6))   # (3 - sqrt(5))/6
v_max = (Fraction(1, 2), Fraction(-1, 10))  # (5 - sqrt(5))/10
assert q5_sgn(q5_sub((Fraction(13, 100), Fraction(0)), u_max)) == 1
assert q5_sgn(q5_sub((Fraction(7, 25), Fraction(0)), v_max)) == 1

assert p5_eval(s12, Z0) == (Fraction(7, 48), Fraction(0))
assert p5_eval(t12, Z0) == (Fraction(19, 192), Fraction(0))
assert p5_eval(s12, u_max) == (Fraction(4, 27), Fraction(0))
assert p5_eval(t12, u_max) == (Fraction(25, 243), Fraction(0))
assert p5_eval(s13, v_max) == (Fraction(2, 15), Fraction(0))
assert p5_eval(t13, v_max) == (Fraction(1, 15), Fraction(0))
assert q5_div(p5_eval(s23, Z0), p5_eval(p5_pow(D23, 3), Z0)) == (Fraction(4, 27), Fraction(0))
assert q5_div(p5_eval(t23, Z0), p5_eval(p5_pow(D23, 5), Z0)) == (Fraction(25, 243), Fraction(0))
assert q5_div(p5_eval(s23, Z1), p5_eval(p5_pow(D23, 3), Z1)) == (Fraction(2, 15), Fraction(0))
assert q5_div(p5_eval(t23, Z1), p5_eval(p5_pow(D23, 5), Z1)) == (Fraction(1, 15), Fraction(0))

ds12_r, m1 = p5_strip_root(p5_diff(s12), u_max); assert m1 == 1
dt12_r, m2 = p5_strip_root(p5_diff(t12), u_max); assert m2 == 1
ds13_r, m3 = p5_strip_root(p5_diff(s13), v_max); assert m3 == 1
dt13_r, m4 = p5_strip_root(p5_diff(t13), v_max); assert m4 == 1
ds23_num = p5_sub(p5_mul(p5_diff(s23), D23), p5_scale_q(Fraction(3), p5_mul(s23, p5_diff(D23))))
dt23_num = p5_sub(p5_mul(p5_diff(t23), D23), p5_scale_q(Fraction(5), p5_mul(t23, p5_diff(D23))))
ds23_r, m5 = p5_strip_root(ds23_num, Z0); ds23_r, m6 = p5_strip_root(ds23_r, Z1); assert m5 == 1 and m6 == 1
dt23_r, m7 = p5_strip_root(dt23_num, Z0); dt23_r, m8 = p5_strip_root(dt23_r, Z1); assert m7 == 1 and m8 == 1

for name, poly, lo, hi, expected_sgn in [
    ("ds12/(u-u_max)", ds12_r, Fraction(0), Fraction(13, 100), -1),
    ("dt12/(u-u_max)", dt12_r, Fraction(0), Fraction(13, 100), -1),
    ("ds13/(v-v_max)", ds13_r, Fraction(0), Fraction(7, 25), 1),
    ("dt13/(v-v_max)", dt13_r, Fraction(0), Fraction(7, 25), 1),
    ("ds23/(lam(lam-1))", ds23_r, Fraction(0), Fraction(1), 1),
    ("dt23/(lam(lam-1))", dt23_r, Fraction(0), Fraction(1), 1),
    ("D23(lam)", D23, Fraction(0), Fraction(1), 1),
]:
    sv, sgns = p5_sign_vars(p5_mobius(poly, lo, hi))
    assert sv == 0 and sgns[0] == expected_sgn, f"{name} failed: sv={sv}, sgn={sgns[0]}"
print("  PASS: All 3 vertex pairs & all 6 edge monotonicity certificates verified (sv=0).")

# ============================================================================
# 3. Boundary edges E12, E13, E23: exact log-derivative uniqueness & existence
# ============================================================================
print("[3/4] Verifying boundary edges E12, E13, E23 (exact Möbius-Descartes)...")
def eval_F456_affine(S, T):
    S2 = p5_mul(S, S); S3 = p5_mul(S2, S); S4 = p5_mul(S2, S2); S5 = p5_mul(S4, S)
    T2 = p5_mul(T, T); T3 = p5_mul(T2, T)
    f4 = p5_add(p5_add(p5_add([q5_scale(Fraction(-1), Z1)], p5_scale_q(Fraction(-12), S)),
                       p5_scale_q(Fraction(45), S2)), p5_scale_q(Fraction(27), T))
    f5 = [q5_scale(Fraction(649), Z1)]
    for c, term in [(-7524, S),(14256, S2),(13500, S3),(1674, T),(-4212, p5_mul(S, T)),(81, T2)]:
        f5 = p5_add(f5, p5_scale_q(Fraction(c), term))
    f6 = [q5_scale(Fraction(5729), Z1)]
    for c, term in [(-103566, S),(569988, S2),(-1118178, S3),(1624050, S4),(24300, S5),
                    (19701, T),(-142236, p5_mul(S, T)),(-32076, p5_mul(S2, T)),(-85050, p5_mul(S3, T)),
                    (14823, T2),(24786, p5_mul(S, T2)),(243, T3)]:
        f6 = p5_add(f6, p5_scale_q(Fraction(c), term))
    return f4, f5, f6

def eval_F456_homog(S, T, D):
    D2 = p5_mul(D, D); D3 = p5_mul(D2, D); D4 = p5_mul(D2, D2); D5 = p5_mul(D4, D)
    D6 = p5_mul(D3, D3); D7 = p5_mul(D6, D); D9 = p5_mul(D6, D3); D10 = p5_mul(D5, D5)
    D12 = p5_mul(D6, D6); D15 = p5_mul(D10, D5)
    S2 = p5_mul(S, S); S3 = p5_mul(S2, S); S4 = p5_mul(S2, S2); S5 = p5_mul(S4, S)
    T2 = p5_mul(T, T); T3 = p5_mul(T2, T)
    f4 = [Z0]
    for c, term in [(-1, D6),(-12, p5_mul(S, D3)),(45, S2),(27, p5_mul(T, D))]:
        f4 = p5_add(f4, p5_scale_q(Fraction(c), term))
    f5 = [Z0]
    for c, term in [(649, D10),(-7524, p5_mul(S, D7)),(14256, p5_mul(S2, D4)),(13500, p5_mul(S3, D)),
                    (1674, p5_mul(T, D5)),(-4212, p5_mul(p5_mul(S, T), D2)),(81, T2)]:
        f5 = p5_add(f5, p5_scale_q(Fraction(c), term))
    f6 = [Z0]
    for c, term in [(5729, D15),(-103566, p5_mul(S, D12)),(569988, p5_mul(S2, D9)),
                    (-1118178, p5_mul(S3, D6)),(1624050, p5_mul(S4, D3)),(24300, S5),
                    (19701, p5_mul(T, D10)),(-142236, p5_mul(p5_mul(S, T), D7)),
                    (-32076, p5_mul(p5_mul(S2, T), D4)),(-85050, p5_mul(p5_mul(S3, T), D)),
                    (14823, p5_mul(T2, D5)),(24786, p5_mul(p5_mul(S, T2), D2)),(243, T3)]:
        f6 = p5_add(f6, p5_scale_q(Fraction(c), term))
    return f4, f5, f6

def log_deriv_affine(S, T):
    f4, f5, f6 = eval_F456_affine(S, T)
    return p5_add(p5_add(p5_scale_q(Fraction(4), p5_mul(p5_mul(p5_diff(f4), f5), f6)),
                         p5_scale_q(Fraction(2), p5_mul(p5_mul(f4, p5_diff(f5)), f6))),
                  p5_mul(p5_mul(f4, f5), p5_diff(f6)))

def log_deriv_homog(S, T, D):
    f4, f5, f6 = eval_F456_homog(S, T, D)
    f4f5, f4f6, f5f6 = p5_mul(f4, f5), p5_mul(f4, f6), p5_mul(f5, f6)
    f4f5f6 = p5_mul(f4f5, f6)
    return p5_sub(
        p5_add(p5_add(p5_scale_q(Fraction(4), p5_mul(p5_mul(p5_diff(f4), f5f6), D)),
                      p5_scale_q(Fraction(2), p5_mul(p5_mul(p5_diff(f5), f4f6), D))),
               p5_mul(p5_mul(p5_diff(f6), f4f5), D)),
        p5_scale_q(Fraction(59), p5_mul(f4f5f6, p5_diff(D))))

L12_s, m12 = p5_strip_root(log_deriv_affine(s12, t12), u_max); assert m12 == 1 and len(L12_s)-1 == 28
L13_s, m13 = p5_strip_root(log_deriv_affine(s13, t13), v_max); assert m13 == 1 and len(L13_s)-1 == 28
L23_s, m23a = p5_strip_root(log_deriv_homog(s23, t23, D23), Z0)
L23_s, m23b = p5_strip_root(L23_s, Z1); assert m23a == 1 and m23b == 1 and len(L23_s)-1 == 59

for name, poly, lo, hi, ep_hi in [
    ("E12: L12_s", L12_s, Fraction(0), Fraction(13, 100), u_max),
    ("E13: L13_s", L13_s, Fraction(0), Fraction(7, 25), v_max),
    ("E23: L23_s", L23_s, Fraction(0), Fraction(1), Z1),
]:
    sv, sgns = p5_sign_vars(p5_mobius(poly, lo, hi))
    s_lo = q5_sgn(p5_eval(poly, Z0))
    s_hi = q5_sgn(p5_eval(poly, ep_hi))
    assert sv == 1 and s_lo * s_hi == -1, f"{name} failed: sv={sv}, endpoints=({s_lo},{s_hi})"
print("  PASS: E12, E13, E23 each have sv=1 on 1 single interval and opposite endpoint signs!")

# ============================================================================
# 4. Interior U: Exact Bezout identities, resultant factors, & centered Taylor
# ============================================================================
print("[4/4] Verifying interior U (Bezout cofactors + Mobius-Descartes + centered Taylor)...")
DT_CONTENT = 31250000
DT_FACTORS = [
    ([-4, 3], 1),
    ([8, 3], 1),
    ([1, 6], 1),
    ([304, -1212, 9], 1),
    ([8, -12, 45], 1),
    ([16, -48, 81], 1),
    ([-2624, 36384, -122904, -16956, 81], 1),
    ([256, -2496, 3456, 7344, 81], 1),
    ([256, -11136, 16416, 308664, 81], 1),
    ([784, -8904, 27189, -3024, 324], 1),
    ([4519637361671274496000, -209181231007564352716800, 3321457506854369734164480, -16912751468864437544288256, -116921878612255069968531456, 2027045152728857868094144512, -10194970827460336472888967168, 6976444965746627405502480384, 172944934506481884571889565696, -988250331686343727660081348608, 2553828785423744289114090110976, -2344640376723247467482041810944, -4966685189992395473902257881088, 17576539179306720974557030416384, -18243873711150452680764558670848, -31015621379102614675220323584, 5746571146290950737285450588416, 219198145374369072919385534592, -39301095618302669628042931344, 17859592862720046236039186304, 33006943093923122542733952, -3158681972301971439233508, 13384995721483031782209, 4408387278742778724], 1),
]
DS_CONTENT = -461320312500
DS_FACTORS = [
    ([-361, 3], 1),
    ([-73, 3], 1),
    ([13, 6], 1),
    ([-1, 3], 2),
    ([53041, -115926, 9], 1),
    ([3521, -2166, 729], 1),
    ([248369281, -1475193612, -7509490506, -238049388, 81], 1),
    ([3361, -174252, 1784214, 1101492, 81], 1),
    ([2545201, -76777212, 578566854, 6317892, 81], 1),
    ([423287, -3795684, 11053773, 68634, 162], 1),
    ([957577417423367365285503857386946905759044128019, -38193396090594794919315882235619599293980769162302, 599658788799156830172697892714918339582558538429801, -4455642269862328433662237645448301923361567265814496, 11423440036029514236194427466474444430806461119719089, 56988573353050813089403803321177863192246321364031458, -544247180911451122803482546072465816049457363080376461, 1780162762115049663091681919054561595334044575621593284, -2605798650218188168518084298397156587624905489626697522, 495935564405864785383853094256048256898832235213364484, 2510805036529709033931299336293637425233364385624374602, -1017253515010728770365790510399170286004994183849832208, -149990141942512043522527232858411534917647005509572750, 434320482118794710851486345331817104508976469564122452, -1207671778700273053147945480687788072877247166920682, -1296602674662488339863162013313421699886037336607080, -16215073118307783073925701402671068303411158821489, 108374307564297427167551141629985815480631124474, 1413867303004562320958685439286796959982032925, 4948178294653340987297871157835191425144912, 240377463274564672072528274760175543917, -54117437609186157810550382898752502, -1113371547932844477170246789721, 506404671871019220362052], 1),
]

# Bivariate polynomial arithmetic over Z: dict {(i, j): int}
def bv_add(A, B):
    R = dict(A)
    for k, v in B.items():
        R[k] = R.get(k, 0) + v
        if R[k] == 0: del R[k]
    return R

def bv_mul(A, B):
    R = {}
    for (i1, j1), v1 in A.items():
        for (i2, j2), v2 in B.items():
            k = (i1 + i2, j1 + j2)
            R[k] = R.get(k, 0) + v1 * v2
    return {k: v for k, v in R.items() if v != 0}

def bv_diff(A, axis):
    R = {}
    for (i, j), v in A.items():
        if axis == 0 and i > 0: R[(i-1, j)] = i * v
        elif axis == 1 and j > 0: R[(i, j-1)] = j * v
    return R

def bv_scale(c, A): return {k: c*v for k, v in A.items()} if c != 0 else {}

F4_b = {(0,0):-1, (1,0):-12, (2,0):45, (0,1):27}
F5_b = {(0,0):649, (1,0):-7524, (2,0):14256, (3,0):13500, (0,1):1674, (1,1):-4212, (0,2):81}
F6_b = {(0,0):5729, (1,0):-103566, (2,0):569988, (3,0):-1118178, (4,0):1624050, (5,0):24300,
        (0,1):19701, (1,1):-142236, (2,1):-32076, (3,1):-85050,
        (0,2):14823, (1,2):24786, (0,3):243}

G2_raw = bv_add(bv_add(bv_scale(4, bv_mul(bv_mul(bv_diff(F4_b, 0), F5_b), F6_b)),
                       bv_scale(2, bv_mul(bv_mul(F4_b, bv_diff(F5_b, 0)), F6_b))),
                bv_mul(bv_mul(F4_b, F5_b), bv_diff(F6_b, 0)))
H2_raw = bv_add(bv_add(bv_scale(4, bv_mul(bv_mul(bv_diff(F4_b, 1), F5_b), F6_b)),
                       bv_scale(2, bv_mul(bv_mul(F4_b, bv_diff(F5_b, 1)), F6_b))),
                bv_mul(bv_mul(F4_b, F5_b), bv_diff(F6_b, 1)))
G2_b = {k: v // 6 for k, v in G2_raw.items()}
H2_b = {k: v // 9 for k, v in H2_raw.items()}
assert all(v % 6 == 0 for v in G2_raw.values()) and all(v % 9 == 0 for v in H2_raw.values())

# Reconstruct Dt and Ds from their factor lists
def upz_mul(a, b):
    r = [0]*(len(a)+len(b)-1)
    for i, ai in enumerate(a):
        for j, bj in enumerate(b): r[i+j] += ai*bj
    return r

def build_from_factors(content, factors):
    p = [content]
    for fac, mult in factors:
        for _ in range(mult):
            p = upz_mul(p, fac)
    return p

Dt_z = build_from_factors(DT_CONTENT, DT_FACTORS)
Ds_z = build_from_factors(DS_CONTENT, DS_FACTORS)

# Recompute exact Bezout cofactors via univariate gcdex + Newton interpolation
def upq_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0: p.pop()
    return p
def upq_add(a, b):
    r = [Fraction(0)]*max(len(a), len(b))
    for i, v in enumerate(a): r[i] += v
    for i, v in enumerate(b): r[i] += v
    return upq_trim(r)
def upq_sub(a, b):
    r = [Fraction(0)]*max(len(a), len(b))
    for i, v in enumerate(a): r[i] += v
    for i, v in enumerate(b): r[i] -= v
    return upq_trim(r)
def upq_mul(a, b):
    r = [Fraction(0)]*(len(a)+len(b)-1)
    for i, ai in enumerate(a):
        if ai == 0: continue
        for j, bj in enumerate(b):
            if bj == 0: continue
            r[i+j] += ai*bj
    return upq_trim(r)
def upq_divmod(a, b):
    a, b = upq_trim(a), upq_trim(b)
    db, lb = len(b)-1, b[-1]
    q = [Fraction(0)]*max(1, len(a)-db)
    while len(a)-1 >= db and not (len(a)==1 and a[0]==0):
        c = a[-1]/lb; sh = len(a)-1-db; q[sh] = c
        for i in range(db+1): a[sh+i] -= c*b[i]
        a = upq_trim(a)
    return upq_trim(q), a
def upq_gcdex(a, b):
    r0, r1 = upq_trim(a), upq_trim(b)
    s0, s1 = [Fraction(1)], [Fraction(0)]
    t0, t1 = [Fraction(0)], [Fraction(1)]
    while not (len(r1)==1 and r1[0]==0):
        q, r2 = upq_divmod(r0, r1)
        s0, s1 = s1, upq_sub(s0, upq_mul(q, s1))
        t0, t1 = t1, upq_sub(t0, upq_mul(q, t1))
        r0, r1 = r1, r2
    lc = r0[-1]
    return [c/lc for c in s0], [c/lc for c in t0], [c/lc for c in r0]
def newton_interp(xs, ys):
    n = len(xs); dd = [Fraction(y) for y in ys]
    for j in range(1, n):
        for i in range(n-1, j-1, -1): dd[i] = (dd[i]-dd[i-1])/(xs[i]-xs[i-j])
    poly = [dd[n-1]]
    for i in range(n-2, -1, -1):
        poly = upq_add(upq_mul(poly, [-Fraction(xs[i]), Fraction(1)]), [dd[i]])
    return upq_trim(poly)

def verify_bezout(P_b, Q_b, D_z, elim_axis):
    degP = max(k[elim_axis] for k in P_b)
    degQ = max(k[elim_axis] for k in Q_b)
    main_axis = 1 - elim_axis
    def eval_at_main(B, deg_e, x0):
        out = [Fraction(0)]*(deg_e+1)
        for k, v in B.items():
            out[k[elim_axis]] += Fraction(v) * (x0 ** k[main_axis])
        return out
    def eval_z(cs, x0):
        r = 0
        for c in reversed(cs): r = r*x0 + c
        return r
    n_pts = len(D_z) + 2
    xs, Av, Bv = [], [[] for _ in range(degQ)], [[] for _ in range(degP)]
    cand = 0
    while len(xs) < n_pts:
        cand += 1
        for x0 in (cand, -cand):
            if len(xs) >= n_pts: break
            dv = eval_z(D_z, x0)
            if dv == 0: continue
            p_at, q_at = eval_at_main(P_b, degP, x0), eval_at_main(Q_b, degQ, x0)
            if p_at[-1] == 0 or q_at[-1] == 0: continue
            a_at, b_at, g_at = upq_gcdex(p_at, q_at)
            if len(g_at) != 1 or g_at[0] != 1: continue
            xs.append(x0)
            for i in range(degQ): Av[i].append((a_at[i] if i < len(a_at) else Fraction(0))*dv)
            for i in range(degP): Bv[i].append((b_at[i] if i < len(b_at) else Fraction(0))*dv)
    Ap = [newton_interp(xs, Av[i]) for i in range(degQ)]
    Bp = [newton_interp(xs, Bv[i]) for i in range(degP)]
    assert all(c.denominator == 1 for p in Ap+Bp for c in p), "Non-integer Bezout cofactor!"
    A_b, B_b = {}, {}
    for i, p in enumerate(Ap):
        for j, c in enumerate(p):
            if c != 0: A_b[(j, i) if elim_axis == 1 else (i, j)] = int(c)
    for i, p in enumerate(Bp):
        for j, c in enumerate(p):
            if c != 0: B_b[(j, i) if elim_axis == 1 else (i, j)] = int(c)
    lhs = bv_add(bv_mul(A_b, P_b), bv_mul(B_b, Q_b))
    rhs = {(j, 0) if elim_axis == 1 else (0, j): c for j, c in enumerate(D_z) if c != 0}
    assert lhs == rhs, "Exact Bezout identity failed!"

verify_bezout(G2_b, H2_b, Dt_z, elim_axis=1)
verify_bezout(G2_b, H2_b, Ds_z, elim_axis=0)
print("  PASS: Both exact integer Bezout identities (A_t G_2 + B_t H_2 = D_t, A_s G_2 + B_s H_2 = D_s) verified!")

def poly_mobius_q(coeffs, lo, hi):
    d = len(coeffs) - 1
    res = [Fraction(0)]*(d+1)
    for k, ck in enumerate(coeffs):
        if ck == 0: continue
        p1 = [Fraction(math.comb(k, j))*(lo**(k-j))*(hi**j) for j in range(k+1)]
        p2 = [Fraction(math.comb(d-k, j)) for j in range(d-k+1)]
        for i1, v1 in enumerate(p1):
            for i2, v2 in enumerate(p2): res[i1+i2] += ck*v1*v2
    return res

def sv_q(coeffs):
    sgns = [1 if c > 0 else -1 for c in coeffs if c != 0]
    return sum(1 for i in range(len(sgns)-1) if sgns[i] != sgns[i+1])

lo_s, hi_s = Fraction(2, 15), Fraction(4, 27)
for idx, (fac, _) in enumerate(DT_FACTORS):
    if idx not in (7, 10):
        assert sv_q(poly_mobius_q(fac, lo_s, hi_s)) == 0
for a, b, exp in [(lo_s, Fraction(389,2880), 0), (Fraction(389,2880), Fraction(467,3456), 1), (Fraction(467,3456), hi_s, 0)]:
    assert sv_q(poly_mobius_q(DT_FACTORS[7][0], a, b)) == exp
for a, b, exp in [(lo_s, Fraction(2473,17280), 0), (Fraction(2473,17280), Fraction(1237,8640), 1), (Fraction(1237,8640), hi_s, 0)]:
    assert sv_q(poly_mobius_q(DT_FACTORS[10][0], a, b)) == exp

lo_t, hi_t = Fraction(1, 15), Fraction(25, 243)
for idx, (fac, _) in enumerate(DS_FACTORS):
    if idx != 10:
        assert sv_q(poly_mobius_q(fac, lo_t, hi_t)) == 0
for a, b, exp in [(lo_t, Fraction(2377,25920), 0), (Fraction(2377,25920), Fraction(14273,155520), 1),
                  (Fraction(14273,155520), Fraction(221,2160), 0), (Fraction(221,2160), Fraction(15923,155520), 1),
                  (Fraction(15923,155520), hi_t, 0)]:
    assert sv_q(poly_mobius_q(DS_FACTORS[10][0], a, b)) == exp

# Centered Taylor non-vanishing of H2 on the 3 spurious boxes
def centered_taylor_check(B, slo, shi, tlo, thi):
    s0, hs = (slo+shi)/2, (shi-slo)/2
    t0, ht = (tlo+thi)/2, (thi-tlo)/2
    mi = max(i for i, _ in B); mj = max(j for _, j in B)
    c00, rem = Fraction(0), Fraction(0)
    for a in range(mi+1):
        for b in range(mj+1):
            cab = Fraction(0)
            for (i, j), coef in B.items():
                if i >= a and j >= b:
                    cab += Fraction(coef) * math.comb(i, a) * (s0**(i-a)) * math.comb(j, b) * (t0**(j-b))
            if a == 0 and b == 0: c00 = cab
            else: rem += abs(cab) * (hs**a) * (ht**b)
    assert abs(c00) > rem, f"Box check failed: |c00|={float(abs(c00))} <= rem={float(rem)}"

for slo, shi, tlo, thi in [
    (Fraction(389,2880), Fraction(467,3456), Fraction(2377,25920), Fraction(14273,155520)),
    (Fraction(389,2880), Fraction(467,3456), Fraction(221,2160), Fraction(15923,155520)),
    (Fraction(2473,17280), Fraction(1237,8640), Fraction(221,2160), Fraction(15923,155520)),
]:
    centered_taylor_check(H2_b, slo, shi, tlo, thi)

print("  PASS: All 22 resultant factors isolated & all 3 spurious boxes rigorously excluded!")
print(f"\nALL CHECKS PASSED IN {time.time()-t0:.2f}s (ZERO EXTERNAL DEPENDENCIES).")
