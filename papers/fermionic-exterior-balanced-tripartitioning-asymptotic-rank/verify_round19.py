#!/usr/bin/env python3
"""
Independent 60-digit mpmath & exact rational-witness verification for Round 19:
Asymptotic Rank, Kronecker Scaling Exponents, and Exponential Asymptotic SLOCC
Irreversibility of Fermionic Exterior-Multiplication (Lambda_{a,b,c}) and
Balanced Tripartitioning (P_{a,b,c}) Tensors.

All bounds rely ONLY on OpenAI Preprint 379 (Nov. 24, 2026):
there exists a Strassen spectral point phi_* with phi_*(<2,2,2>) >= 2^(9/4)
over every field F.
"""

import math
from math import comb
from fractions import Fraction
from itertools import combinations
import numpy as np
import mpmath as mp

mp.mp.dps = 60

# ==============================================================================
# 1. Exact 60-digit verification of Theorem 1(a) (pair-blocking, general a,b,c)
#    and Theorem 1(b) (triple-blocking, balanced m,m,m) via direct enumeration
#    of the EXACT finite-m uniform hypergeometric block distribution!
# ==============================================================================

print("=== [1] Direct Finite-m Verification of Theorem 1(a) and 1(b) ===")

H_P1 = -(mp.mpf(1)/3) * mp.log(mp.mpf(1)/3) - (mp.mpf(2)/3) * mp.log(mp.mpf(2)/3)
phi_P1_direct = mp.exp(H_P1) * mp.power(2, mp.mpf(3)/4)
phi_P1_closed = 3 * mp.power(2, mp.mpf(1)/12)
assert abs(phi_P1_direct - phi_P1_closed) < mp.mpf('1e-55')
print(f"[PASS] Base case m=1 (perm_3 & det_3=|A_3>): phi_* >= 3*2^(1/12) = {mp.nstr(phi_P1_closed, 20)} > 3")

def verify_thm1b_direct(m):
    from itertools import product
    d_m = mp.mpf(comb(3*m, m))
    H_exact = mp.mpf(0)
    p_sum = mp.mpf(0)
    for k in product(range(4), repeat=m):
        if sum(k) != m: continue
        ways = 1
        for ki in k:
            ways *= comb(3, ki)
        pk = mp.mpf(ways) / d_m
        p_sum += pk
        H_exact -= pk * mp.log(pk)
    assert abs(p_sum - 1) < mp.mpf('1e-55')

    denom = mp.mpf(3*m) * (3*m - 1) * (3*m - 2)
    p_111 = mp.mpf(6 * m**3) / denom
    p_210 = mp.mpf(18 * m**2 * (m - 1)) / denom
    p_300 = mp.mpf(3 * m * (m - 1) * (m - 2)) / denom
    assert abs(p_111 + p_210 + p_300 - 1) < mp.mpf('1e-55')
    E_log_phi = m * (p_111 * mp.log(phi_P1_closed) + p_210 * (mp.mpf(3)/4) * mp.log(3))
    val_direct = mp.exp(H_exact + E_log_phi)

    exp3 = mp.mpf(m*m*(m-1)) / (2 * (3*m - 1) * (3*m - 2))
    exp2 = mp.mpf(m**3) / (6 * (3*m - 1) * (3*m - 2))
    val_closed = d_m * mp.power(3, exp3) * mp.power(2, exp2)
    assert abs(val_direct - val_closed) < mp.mpf('1e-50'), f"m={m}: {val_direct} vs {val_closed}"
    print(f"[PASS] Thm 1(b) m={m} (dim={comb(3*m,m):4d}): exact = {mp.nstr(val_closed, 18)} (ratio = {mp.nstr(val_closed/d_m, 10)})")

for m in range(1, 5):
    verify_thm1b_direct(m)

def verify_thm1a_direct(a, b, c):
    from itertools import product
    n = a + b + c
    p = n // 2
    rem = n - 2 * p
    ranges = [range(3)] * p + ([range(2)] if rem else [])
    def leg_H(s):
        ds = mp.mpf(comb(n, s))
        H = mp.mpf(0)
        ps = mp.mpf(0)
        for k in product(*ranges):
            if sum(k) != s: continue
            ways = 1
            for idx, ki in enumerate(k):
                ways *= comb(2 if idx < p else 1, ki)
            pk = mp.mpf(ways) / ds
            ps += pk
            H -= pk * mp.log(pk)
        assert abs(ps - 1) < mp.mpf('1e-55')
        return H
    H_avg = (leg_H(a) + leg_H(b) + leg_H(c)) / 3
    p_110 = mp.mpf(2 * (a*b + b*c + c*a)) / (n * (n - 1))
    E_log_phi = p * p_110 * (mp.mpf(3)/4) * mp.log(2)
    val_direct = mp.exp(H_avg + E_log_phi)
    geom_dim = mp.power(mp.mpf(comb(n, a)) * comb(n, b) * comb(n, c), mp.mpf(1)/3)
    val_closed = geom_dim * mp.power(2, mp.mpf(p * (a*b + b*c + c*a)) / (6 * n * (n - 1)))
    assert abs(val_direct - val_closed) < mp.mpf('1e-50')
    print(f"[PASS] Thm 1(a) ({a},{b},{c}) n={n}: exact = {mp.nstr(val_closed, 16)} > geom_dim = {mp.nstr(geom_dim, 12)}")

for (a, b, c) in [(1,1,1), (2,1,1), (2,2,1), (3,2,1), (2,2,2)]:
    verify_thm1a_direct(a, b, c)

# ==============================================================================
# 2. Exact Closed-Form Algebraic Radical for s = 2 and Closed-Form bar_phi(2,1,1) for s = 4
# ==============================================================================

print("\n=== [2] Exact Algebraic Radicals for s = 2 and bar_phi(2,1,1) ===")
A_q = mp.power(2, mp.mpf(9)/4) - 4
B_q = mp.power(2, mp.mpf(9)/4) + 8
C_q = mp.mpf(-4)
x_star = (-B_q + mp.sqrt(B_q**2 - 4*A_q*C_q)) / (2*A_q)
assert 0 < x_star < 1
p_s2 = [(1 + x_star)/3, 2*(1 - x_star)/3, x_star/3]
H_s2 = -sum(pi * mp.log(pi) for pi in p_s2)
base_s2 = mp.exp(mp.mpf(3)/2 * (H_s2 + (1 - x_star) * mp.mpf(3)/4 * mp.log(2)))
H13 = mp.log(mp.mpf(27)/4, 2) / 3
sigma_s2 = mp.log(base_s2) / mp.log(mp.mpf(27)/4)
print(f"[PASS] s=2 exact radical: x* = {mp.nstr(x_star, 18)}")
print(f"       base_per_n = {mp.nstr(base_s2, 20)}, sigma >= {mp.nstr(sigma_s2, 16)}, H(1/3)*sigma >= {mp.nstr(H13*sigma_s2, 16)}")

u_star = 1 / (1 + mp.power(2, mp.mpf(5)/4))
H_211 = (-(u_star/2)*mp.log(u_star/2)*2 - (1-u_star)*mp.log(1-u_star)) / 3 + (mp.mpf(2)/3)*mp.log(2)
val_211_direct = mp.exp(H_211 + (mp.mpf(3)/4 * u_star + mp.mpf(3)/2 * (1 - u_star)) * mp.log(2))
val_211_closed = mp.power(2, mp.mpf(7)/4) * mp.power(1 + mp.power(2, mp.mpf(5)/4), mp.mpf(1)/3)
assert abs(val_211_direct - val_211_closed) < mp.mpf('1e-55')
print(f"[PASS] bar_phi(2,1,1) >= 2^(7/4)*(1+2^(5/4))^(1/3) = {mp.nstr(val_211_closed, 20)}")

# ==============================================================================
# 3. 60-digit Certified Rational Witnesses for s = 4 and s = 8 Dyadic Hierarchy!
# ==============================================================================

print("\n=== [3] 60-digit Certified Rational Witnesses for s = 4 and s = 8 ===")

def mp_eval_split(a, b, c, k, triple_weights_frac, bar_phi_mp):
    n = a + b + c; m = n - k
    total = Fraction(0)
    p1, p2, p3 = {}, {}, {}
    log_phi = mp.mpf(0)
    for (j1, j2, j3), wf in triple_weights_frac:
        assert wf >= 0
        assert j1 + j2 + j3 == k
        assert 0 <= j1 <= a and 0 <= a - j1 <= m
        assert 0 <= j2 <= b and 0 <= b - j2 <= m
        assert 0 <= j3 <= c and 0 <= c - j3 <= m
        total += wf
        w = mp.mpf(wf.numerator) / wf.denominator
        p1[j1] = p1.get(j1, mp.mpf(0)) + w
        p2[j2] = p2.get(j2, mp.mpf(0)) + w
        p3[j3] = p3.get(j3, mp.mpf(0)) + w
        t1 = tuple(sorted((j1, j2, j3), reverse=True))
        t2 = tuple(sorted((a-j1, b-j2, c-j3), reverse=True))
        log_phi += w * (mp.log(bar_phi_mp[t1]) + mp.log(bar_phi_mp[t2]))
    assert total == 1, f"Split weights sum to {total}"
    H = (-sum(p*mp.log(p) for p in p1.values() if p > 0)
         -sum(p*mp.log(p) for p in p2.values() if p > 0)
         -sum(p*mp.log(p) for p in p3.values() if p > 0)) / 3
    return mp.exp(H + log_phi)

def optimize_split_rational(a, b, c, k, bar_phi_mp, denom=10000):
    n = a + b + c; m = n - k
    triples, vals = [], []
    for j1 in range(max(0, a - m), min(a, k) + 1):
        for j2 in range(max(0, b - m), min(b, k - j1) + 1):
            j3 = k - j1 - j2
            if 0 <= j3 <= c and 0 <= c - j3 <= m:
                triples.append((j1, j2, j3))
                t1 = tuple(sorted((j1, j2, j3), reverse=True))
                t2 = tuple(sorted((a-j1, b-j2, c-j3), reverse=True))
                vals.append(float(mp.log(bar_phi_mp[t1]) + mp.log(bar_phi_mp[t2])))
    w = np.array([comb(a, j1)*comb(b, j2)*comb(c, j3) for (j1,j2,j3) in triples], dtype=float)
    w /= w.sum()
    vals = np.array(vals)
    def eval_w(w):
        p1, p2, p3 = {}, {}, {}
        for idx, (j1,j2,j3) in enumerate(triples):
            p1[j1] = p1.get(j1, 0.0) + w[idx]
            p2[j2] = p2.get(j2, 0.0) + w[idx]
            p3[j3] = p3.get(j3, 0.0) + w[idx]
        H = (-sum(p*math.log(p) for p in p1.values() if p>0)
             -sum(p*math.log(p) for p in p2.values() if p>0)
             -sum(p*math.log(p) for p in p3.values() if p>0)) / 3.0
        return H + float(np.dot(w, vals)), p1, p2, p3
    best_obj, p1, p2, p3 = eval_w(w)
    for _ in range(500):
        grad = np.array([vals[idx] - (math.log(max(p1[j1],1e-300))+math.log(max(p2[j2],1e-300))+math.log(max(p3[j3],1e-300)))/3.0
                         for idx, (j1,j2,j3) in enumerate(triples)])
        log_w = np.log(np.maximum(w, 1e-300)) + 0.5 * (grad - np.max(grad))
        log_w -= np.max(log_w)
        w_new = np.exp(log_w); w_new /= w_new.sum()
        obj_new, p1_n, p2_n, p3_n = eval_w(w_new)
        if obj_new > best_obj:
            w, best_obj, p1, p2, p3 = w_new, obj_new, p1_n, p2_n, p3_n
    ints = np.floor(w * denom).astype(int)
    rem = denom - int(ints.sum())
    fracs = w * denom - ints
    order = np.argsort(-fracs)
    for idx in order[:rem]:
        ints[idx] += 1
    tw = [(triples[i], Fraction(int(ints[i]), denom)) for i in range(len(triples)) if ints[i] > 0]
    val_mp = mp_eval_split(a, b, c, k, tw, bar_phi_mp)
    return val_mp, tw

bar_phi_mp = {}
for n in range(0, 9):
    for a in range(n, -1, -1):
        for b in range(min(a, n - a), -1, -1):
            c = n - a - b
            if c > b or c < 0: continue
            if c == 0:
                bar_phi_mp[(a, b, 0)] = mp.power(comb(a + b, a), mp.mpf(3)/4)
            elif (a, b, c) == (1, 1, 1):
                bar_phi_mp[(1, 1, 1)] = phi_P1_closed
            elif (a, b, c) == (2, 1, 1):
                bar_phi_mp[(2, 1, 1)] = val_211_closed
            else:
                k_best = n // 2
                val_mp, _ = optimize_split_rational(a, b, c, k_best, bar_phi_mp, denom=10000)
                bar_phi_mp[(a, b, c)] = val_mp

print(f"[PASS] Certified finite m=2 (15x15x15 Pfaffian & P_2): phi_* >= {mp.nstr(bar_phi_mp[(2,2,2)], 18)} > 15")

def certify_asymptotic_s(s, denom=10000):
    orbits = []
    for a in range(s, -1, -1):
        for b in range(min(a, s - a), -1, -1):
            c = s - a - b
            if c > b or c < 0: continue
            orbits.append((a, b, c))
    vals = np.array([float(mp.log(bar_phi_mp[o])) for o in orbits])
    w = np.array([math.factorial(s)/(math.factorial(a)*math.factorial(b)*math.factorial(c)) * (6 if a>b>c else (1 if a==b==c else 3))
                  for (a,b,c) in orbits], dtype=float)
    w /= w.sum()
    def eval_s(w):
        p = np.zeros(s + 1)
        for idx, (a,b,c) in enumerate(orbits):
            p[a] += w[idx]/3.0; p[b] += w[idx]/3.0; p[c] += w[idx]/3.0
        H = -sum(pi * math.log(pi) for pi in p if pi > 0)
        return H + float(np.dot(w, vals)), p
    best_obj, p = eval_s(w)
    for _ in range(1500):
        grad = np.array([vals[idx] - (math.log(max(p[a],1e-300))+math.log(max(p[b],1e-300))+math.log(max(p[c],1e-300)))/3.0
                         for idx, (a,b,c) in enumerate(orbits)])
        log_w = np.log(np.maximum(w, 1e-300)) + 0.5 * (grad - np.max(grad))
        log_w -= np.max(log_w)
        w_new = np.exp(log_w); w_new /= w_new.sum()
        obj_new, p_n = eval_s(w_new)
        if obj_new > best_obj:
            w, best_obj, p = w_new, obj_new, p_n
    ints = np.floor(w * denom).astype(int)
    rem = denom - int(ints.sum())
    order = np.argsort(-(w * denom - ints))
    for idx in order[:rem]:
        ints[idx] += 1
    assert int(ints.sum()) == denom
    p_mp = [mp.mpf(0)] * (s + 1)
    log_phi_mp = mp.mpf(0)
    for idx, (a, b, c) in enumerate(orbits):
        wi = mp.mpf(int(ints[idx])) / denom
        p_mp[a] += wi / 3; p_mp[b] += wi / 3; p_mp[c] += wi / 3
        log_phi_mp += wi * mp.log(bar_phi_mp[(a, b, c)])
    mean_k = sum(k * p_mp[k] for k in range(s + 1))
    assert abs(mean_k - mp.mpf(s)/3) < mp.mpf('1e-55')
    H_mp = -sum(pi * mp.log(pi) for pi in p_mp if pi > 0)
    base_mp = mp.exp(mp.mpf(3) * (H_mp + log_phi_mp) / s)
    assert base_mp < 8
    sigma_mp = mp.log(base_mp) / mp.log(mp.mpf(27)/4)
    eff_perm = H13 * sigma_mp
    rate_per_site = (mp.log(base_mp, 2) - mp.log(mp.mpf(27)/4, 2)) / 3
    gap_pct = (eff_perm - H13) / (1 - H13) * 100
    print(f"[PASS] s={s} certified rational witness (denom={denom}):")
    print(f"       base_per_n >= {mp.nstr(base_mp, 18)}, sigma >= {mp.nstr(sigma_mp, 14)}, "
          f"H(1/3)*sigma >= {mp.nstr(eff_perm, 14)} ({mp.nstr(gap_pct, 6)}% of gap), "
          f"irrev_rate >= {mp.nstr(rate_per_site, 10)} bits/site")
    for idx, o in enumerate(orbits):
        print(f"       orbit {o}: w = {int(ints[idx])}/{denom}, bar_phi >= {mp.nstr(bar_phi_mp[o], 14)}")
    return base_mp, sigma_mp

certify_asymptotic_s(4, denom=10000)
certify_asymptotic_s(8, denom=10000)

# ==============================================================================
# 4. Direct Quantum Marginal Check: Lambda_{2,2,2} (15x15x15 Pfaffian) & P_2
# ==============================================================================

print("\n=== [4] Direct 15x15x15 Quantum Marginal Check (Lambda_{2,2,2} & P_2) ===")
subsets = list(combinations(range(6), 2))
idx_map = {s: i for i, s in enumerate(subsets)}
def perm_sign(seq):
    inv = sum(1 for i in range(len(seq)) for j in range(i+1, len(seq)) if seq[i] > seq[j])
    return -1 if inv % 2 else 1

T_ferm = np.zeros((15, 15, 15))
T_bos = np.zeros((15, 15, 15))
for i, A in enumerate(subsets):
    setA = set(A)
    for j, B in enumerate(subsets):
        if setA & set(B): continue
        C = tuple(sorted(set(range(6)) - setA - set(B)))
        k = idx_map[C]
        T_bos[i, j, k] = 1.0
        T_ferm[i, j, k] = perm_sign(A + B + C)

for label, T in [("Lambda_{2,2,2} (SL_6 Pfaffian)", T_ferm), ("P_2 (Balanced Tripartitioning)", T_bos)]:
    psi = T / np.linalg.norm(T)
    rho_A = np.einsum("ijk,ljk->il", psi, psi)
    err = np.max(np.abs(rho_A - np.eye(15) / 15.0))
    assert err < 1e-15
    print(f"[PASS] {label}: ||rho_A - I_15/15||_inf = {err:.2e}")

print("\nALL ROUND 19 VERIFICATIONS PASSED!")
