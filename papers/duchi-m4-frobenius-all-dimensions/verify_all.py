#!/usr/bin/env python3
"""
Independent End-to-End Symbolic & Numerical Verification Suite for:
  "Complete Resolution of Duchi's m=4 Noncommutative AM-GM Conjecture
   under the Squared Frobenius Norm"

Requires only standard sympy and numpy (zero external solver or data files).
Verifies all three main theorems completely from scratch:
  - Suite 1 (Theorem 1.1): All n >= 5, all d >= 1, general complex Hermitian
    (hence all full-rank PSD) matrices via exact n-parametric ncSOS identity
    (0 == 0 across all 28 trace orbits), exact rational Sylvester's criterion
    at n = 5, exact Sturm real-root isolation (< 6) for all n >= 6, and
    direct matrix evaluation on random complex Hermitian/PSD tuples.
  - Suite 2 (Theorem 1.2): n = 4, all d >= 1, general full-rank complex PSD
    matrices via exact rational PSD-weighted ncSOS identity (0 == 0 across
    all 30 trace orbits, max denominator 576), exact rational Sylvester's
    criterion on all 18 blocks (14 deg-4 blocks + 4 scalar PSD-sandwich terms),
    and direct matrix evaluation on random full-rank complex PSD tuples.
  - Suite 3 (Theorem 1.4): Sharp n = 4, d = 3 entrywise-nonnegative symmetric
    indefinite counterexample giving exact relative violation -1/9.
"""

from collections import defaultdict
from fractions import Fraction
from itertools import product, permutations
import numpy as np
import sympy as sp

n = sp.Symbol('n', integer=True)

def canon_trace(word):
    L = len(word)
    best = None
    for w in (word, word[::-1]):
        for shift in range(L):
            rot = w[shift:] + w[:shift]
            mapping = {}
            nxt = 0
            rel = []
            for x in rot:
                if x not in mapping:
                    mapping[x] = nxt
                    nxt += 1
                rel.append(mapping[x])
            t = tuple(rel)
            if best is None or t < best:
                best = t
    return best

def eval_target_orbits_symbolic(n_sym):
    c_all = (n_sym - 1) * (n_sym - 2) * (n_sym - 3)
    orbits = defaultdict(lambda: sp.Integer(0))
    def gen(pos, mx, cur):
        if pos == 4:
            k = mx + 1
            mult = sp.Integer(1)
            for j in range(k):
                mult *= (n_sym - j)
            w8 = cur[::-1] + cur
            orb = canon_trace(w8)
            coeff = c_all if k < 4 else (c_all - n_sym**3)
            orbits[orb] += mult * coeff
            return
        for v in range(mx + 2):
            gen(pos + 1, max(mx, v), cur + (v,))
    gen(0, -1, ())
    return {k: sp.expand(v) for k, v in orbits.items() if sp.expand(v) != 0}

def inner_prod_orbits(vec1, vec2):
    acc = defaultdict(Fraction)
    for c1, w1 in vec1:
        w1r = w1[::-1]
        for c2, w2 in vec2:
            orb = canon_trace(w1r + w2)
            acc[orb] += c1 * c2
    return {k: v for k, v in acc.items() if v != 0}

CERT_N_GE_5 = {"0_std_H":{"basis_names":["A4","W_r","W_c","V_p"],"G":[["n*(n - 3)*(n - 2)*(n - 1)/2","(1499*n**4 - 21498*n**3 + 83034*n**2 - 80649*n + 17316)/(256*(n - 3))","(64*n**5 - 896*n**4 + 4571*n**3 - 22824*n**2 + 62721*n - 17316)/(256*(n - 3))","-(2774*n**5 - 37472*n**4 + 157970*n**3 - 205823*n**2 + 28678*n + 11664)/(1024*(n - 3)*(n - 2))"],["(1499*n**4 - 21498*n**3 + 83034*n**2 - 80649*n + 17316)/(256*(n - 3))","(8*n**5 - 80*n**4 + 428*n**3 - 646*n**2 - 1087*n + 729)/(16*(n - 3))","(64*n**4 - 128*n**3 + 512*n**2 - 1271*n + 972)/128","-(268*n**4 - 3230*n**3 + 13599*n**2 - 21609*n + 4284)/(256*(n - 3)*(n - 2))"],["(64*n**5 - 896*n**4 + 4571*n**3 - 22824*n**2 + 62721*n - 17316)/(256*(n - 3))","(64*n**4 - 128*n**3 + 512*n**2 - 1271*n + 972)/128","n*(128*n**4 - 256*n**3 - 3671*n**2 + 11919*n - 2638)/(128*(n - 3))","(268*n**4 - 3230*n**3 + 13599*n**2 - 21609*n + 4284)/(256*(n - 3)*(n - 2))"],["-(2774*n**5 - 37472*n**4 + 157970*n**3 - 205823*n**2 + 28678*n + 11664)/(1024*(n - 3)*(n - 2))","-(268*n**4 - 3230*n**3 + 13599*n**2 - 21609*n + 4284)/(256*(n - 3)*(n - 2))","(268*n**4 - 3230*n**3 + 13599*n**2 - 21609*n + 4284)/(256*(n - 3)*(n - 2))","(896*n**5 - 11874*n**4 + 50494*n**3 - 72529*n**2 + 28922*n - 11664)/(1024*(n - 3)*(n - 2))"]]},"0_std_S":{"basis_names":["V_m"],"G":[["(640*n**5 - 1762*n**4 - 3858*n**3 - 1511*n**2 + 29406*n - 11664)/(1024*n*(n - 3))"]]},"0_skew_S":{"basis_names":["V_skew"],"G":[["n*(n - 2)*(256*n**4 - 512*n**3 - 8366*n**2 + 29560*n - 8627)/(768*(n - 3))"]]},"2_triv_4r":{"basis_names":["a3b","c2ab","ac2b"],"G":[["(n - 2)*(64*n**5 - 1648*n**4 + 13869*n**3 - 39243*n**2 + 20293*n - 5832)/(1024*(n - 3))","n*(669*n**3 - 9317*n**2 + 31156*n - 10116)/(1024*(n - 3))","-(64*n**5 - 979*n**4 + 4552*n**3 - 8087*n**2 + 10177*n - 5832)/(512*(n - 3))"],["n*(669*n**3 - 9317*n**2 + 31156*n - 10116)/(1024*(n - 3))","n*(384*n**4 - 5115*n**3 + 27151*n**2 - 57658*n + 14400)/(1024*(n - 3)*(n - 2))","-n*(192*n**4 - 2223*n**3 + 8917*n**2 - 13251*n + 2142)/(256*(n - 3)*(n - 2))"],["-(64*n**5 - 979*n**4 + 4552*n**3 - 8087*n**2 + 10177*n - 5832)/(512*(n - 3))","-n*(192*n**4 - 2223*n**3 + 8917*n**2 - 13251*n + 2142)/(256*(n - 3)*(n - 2))","(448*n**5 - 5425*n**4 + 22386*n**3 - 34589*n**2 + 14461*n - 5832)/(256*(n - 3)*(n - 2))"]]},"2_triv_3r":{"basis_names":["a3b","c2ab"],"G":[["n**2*(192*n**3 - 304*n**2 - 1619*n + 2764)/1024","-n*(133*n**4 - 4195*n**3 + 22592*n**2 - 29210*n + 11664)/(1024*(n - 3)*(n - 2))"],["-n*(133*n**4 - 4195*n**3 + 22592*n**2 - 29210*n + 11664)/(1024*(n - 3)*(n - 2))","n*(256*n**3 - 5947*n + 456)/1024"]]},"2_triv_a2ba":{"basis_names":["a2ba"],"G":[["n*(64*n**4 - 128*n**3 + 512*n**2 - 1271*n + 972)/512"]]},"2_std_2":{"basis_names":["c2ab","ac2b"],"G":[["n**2*(32*n**4 - 608*n**3 + 3880*n**2 - 8590*n + 2285)/1024","n**2*(116*n**2 - 868*n + 1631)/1024"],["n**2*(116*n**2 - 868*n + 1631)/1024","n**2*(1024*n**2 - 5722*n + 3351)/1024"]]},"2_std_1":{"basis_names":["c2ab"],"G":[["n**2*(96*n**4 - 608*n**3 + 17*n**2 + 3329*n - 353)/1024"]]}}

CERT_N4_G = {"d4_0_H_triv":[["115/576","1/96"],["1/96","169/192"]],"d4_0_H_std":[["125/32","-159/64","125/32","1/32"],["-159/64","415/64","-1593/128","-87/64"],["125/32","-1593/128","4985/128","-255/128"],["1/32","-87/64","-255/128","437/128"]],"d4_0_H_two":[["259/48","-57/64"],["-57/64","5/8"]],"d4_0_H_sstd":[["95/4"]],"d4_0_S_std":[["5/2"]],"d4_0_S_sstd":[["19/4"]],"d4_01_PPH":[["13/4","0","-5/4"],["0","3/2","-3/2"],["-5/4","-3/2","17/4"]],"d4_01_PPS":[["79/4","-9/4","-61/4"],["-9/4","21/2","5/2"],["-61/4","5/2","87/4"]],"d4_01_PMH":[["31","17/4"],["17/4","21/4"]],"d4_01_PMS":[["5/4"]],"d4_01_MPH":[["79/4","9/4","-61/4"],["9/4","21/2","-5/2"],["-61/4","-5/2","87/4"]],"d4_01_MPS":[["13/4","0","-5/4"],["0","3/2","-3/2"],["-5/4","-3/2","17/4"]],"d4_01_MMH":[["5/4"]],"d4_01_MMS":[["31","17/4"],["17/4","21/4"]],"w00_0_H_triv":[["1/4"]],"w00_0_S_triv":[["13"]],"w00_0_H_std":[["21/4"]],"w00_0_S_std":[["109"]]}

def build_n_ge_5_blocks_at_int(nv):
    W = lambda i, j: (i, j, j, i)
    V = lambda i, j: (i, i, j, j)
    F = Fraction
    v_A4 = [(F(1), (0,0,0,0)), (F(-1), (1,1,1,1))]
    v_Wr = [(F(1), W(0,j)) for j in range(nv) if j != 0] + [(F(-1), W(1,j)) for j in range(nv) if j != 1]
    v_Wc = [(F(1), W(j,0)) for j in range(nv) if j != 0] + [(F(-1), W(j,1)) for j in range(nv) if j != 1]
    v_Vr = [(F(1), V(0,j)) for j in range(nv) if j != 0] + [(F(-1), V(1,j)) for j in range(nv) if j != 1]
    v_Vc = [(F(1), V(j,0)) for j in range(nv) if j != 0] + [(F(-1), V(j,1)) for j in range(nv) if j != 1]
    v_Vp = v_Vr + v_Vc
    v_Vm = v_Vr + [(-c, w) for c, w in v_Vc]
    v_0sk = [(F(s), V(i,j)) for s,i,j in [(1,0,1),(-1,1,0),(1,1,2),(-1,2,1),(1,2,0),(-1,0,2)]]

    tp_a3b_H = [(F(1),(0,0,0,1)),(F(1),(1,0,0,0)),(F(1),(1,1,1,0)),(F(1),(0,1,1,1))]
    tp_c2_H  = [(F(1),(c,c,0,1)) for c in range(2,nv)] + [(F(1),(1,0,c,c)) for c in range(2,nv)] + \
               [(F(1),(c,c,1,0)) for c in range(2,nv)] + [(F(1),(0,1,c,c)) for c in range(2,nv)]
    tp_ac2_H = [(F(1),(0,c,c,1)) for c in range(2,nv)] + [(F(1),(1,c,c,0)) for c in range(2,nv)]
    tm_a3b_S = [(F(1),(0,0,0,1)),(F(-1),(1,0,0,0)),(F(-1),(1,1,1,0)),(F(1),(0,1,1,1))]
    tm_c2_S  = [(F(1),(c,c,0,1)) for c in range(2,nv)] + [(F(-1),(1,0,c,c)) for c in range(2,nv)] + \
               [(F(-1),(c,c,1,0)) for c in range(2,nv)] + [(F(1),(0,1,c,c)) for c in range(2,nv)]
    tm_ac2_S = [(F(1),(0,c,c,1)) for c in range(2,nv)] + [(F(-1),(1,c,c,0)) for c in range(2,nv)]

    tp_a3b_S = [(F(1),(0,0,0,1)),(F(-1),(1,0,0,0)),(F(1),(1,1,1,0)),(F(-1),(0,1,1,1))]
    tp_a2b_S = [(F(1),(0,0,1,0)),(F(-1),(0,1,0,0)),(F(1),(1,1,0,1)),(F(-1),(1,0,1,1))]
    tp_c2_S  = [(F(1),(c,c,0,1)) for c in range(2,nv)] + [(F(-1),(1,0,c,c)) for c in range(2,nv)] + \
               [(F(1),(c,c,1,0)) for c in range(2,nv)] + [(F(-1),(0,1,c,c)) for c in range(2,nv)]
    tm_a3b_H = [(F(1),(0,0,0,1)),(F(1),(1,0,0,0)),(F(-1),(1,1,1,0)),(F(-1),(0,1,1,1))]
    tm_a2b_H = [(F(1),(0,0,1,0)),(F(1),(0,1,0,0)),(F(-1),(1,1,0,1)),(F(-1),(1,0,1,1))]
    tm_c2_H  = [(F(1),(c,c,0,1)) for c in range(2,nv)] + [(F(1),(1,0,c,c)) for c in range(2,nv)] + \
               [(F(-1),(c,c,1,0)) for c in range(2,nv)] + [(F(-1),(0,1,c,c)) for c in range(2,nv)]

    sp_c2_H  = [(F(1),(2,2,0,1)),(F(1),(1,0,2,2)),(F(1),(2,2,1,0)),(F(1),(0,1,2,2)),
                (F(-1),(3,3,0,1)),(F(-1),(1,0,3,3)),(F(-1),(3,3,1,0)),(F(-1),(0,1,3,3))]
    sp_ac2_H = [(F(1),(0,2,2,1)),(F(1),(1,2,2,0)),(F(-1),(0,3,3,1)),(F(-1),(1,3,3,0))]
    sm_c2_S  = [(F(1),(2,2,0,1)),(F(-1),(1,0,2,2)),(F(-1),(2,2,1,0)),(F(1),(0,1,2,2)),
                (F(-1),(3,3,0,1)),(F(1),(1,0,3,3)),(F(1),(3,3,1,0)),(F(-1),(0,1,3,3))]
    sm_ac2_S = [(F(1),(0,2,2,1)),(F(-1),(1,2,2,0)),(F(-1),(0,3,3,1)),(F(1),(1,3,3,0))]
    sp_c2_S  = [(F(1),(2,2,0,1)),(F(-1),(1,0,2,2)),(F(1),(2,2,1,0)),(F(-1),(0,1,2,2)),
                (F(-1),(3,3,0,1)),(F(1),(1,0,3,3)),(F(-1),(3,3,1,0)),(F(1),(0,1,3,3))]
    sm_c2_H  = [(F(1),(2,2,0,1)),(F(1),(1,0,2,2)),(F(-1),(2,2,1,0)),(F(-1),(0,1,2,2)),
                (F(-1),(3,3,0,1)),(F(-1),(1,0,3,3)),(F(1),(3,3,1,0)),(F(1),(0,1,3,3))]

    return [
        ('0_std_H',     [[v_A4, v_Wr, v_Wc, v_Vp]]),
        ('0_std_S',     [[v_Vm]]),
        ('0_skew_S',    [[v_0sk]]),
        ('2_triv_4r',   [[tp_a3b_H, tp_c2_H, tp_ac2_H], [tm_a3b_S, tm_c2_S, tm_ac2_S]]),
        ('2_triv_3r',   [[tp_a3b_S, tp_c2_S], [tm_a3b_H, tm_c2_H]]),
        ('2_triv_a2ba', [[tp_a2b_S], [tm_a2b_H]]),
        ('2_std_2',     [[sp_c2_H, sp_ac2_H], [sm_c2_S, sm_ac2_S]]),
        ('2_std_1',     [[sp_c2_S], [sm_c2_H]]),
    ]

def make_n4_blocks():
    def odd_set(w):
        cnt = defaultdict(int)
        for x in w: cnt[x] += 1
        return frozenset(x for x, v in cnt.items() if v % 2 == 1)
    def has_adj_pair(w):
        return any(w[i] == w[i+1] for i in range(len(w)-1))
    def lincomb_add(d, c, w): d[w] = d.get(w, 0) + c
    def to_vec(d): return [(c, w) for w, c in sorted(d.items()) if c != 0]
    def combine(pairs):
        d = {}
        for mult, vec in pairs:
            for c, w in vec: lincomb_add(d, mult * c, w)
        return to_vec(d)

    blocks = []
    v0 = [(1, (a,a,a,a)) for a in range(4)]
    v1 = [(1, (a,a,b,b)) for a in range(4) for b in range(4) if a != b]
    v2 = [(1, (a,b,b,a)) for a in range(4) for b in range(4) if a != b]
    blocks.append(("d4_0_H_triv", [combine([(3, v0), (-1, v1)]), combine([(1, v1), (-1, v2)])], (), ()))

    def std_sym(fn):
        d = {}
        for c in (2, 3):
            for coeff, w in fn(0, c): lincomb_add(d, coeff, w)
            for coeff, w in fn(1, c): lincomb_add(d, -coeff, w)
        return to_vec(d)
    def std_anti(fn):
        d = {}
        for coeff, w in fn(0, 1): lincomb_add(d, 2*coeff, w)
        for c in (2, 3):
            for coeff, w in fn(0, c): lincomb_add(d, coeff, w)
            for coeff, w in fn(1, c): lincomb_add(d, -coeff, w)
        return to_vec(d)
    def two_sym(fn):
        d = {}
        for a, b, s in [(0,1,1),(2,3,1),(0,2,-1),(1,3,-1)]:
            for coeff, w in fn(a, b): lincomb_add(d, s*coeff, w)
        return to_vec(d)
    def sign_std_anti(fn):
        d = {}
        for a, b, s in [(0,1,1),(1,2,1),(2,0,1)]:
            for coeff, w in fn(a, b): lincomb_add(d, s*coeff, w)
        return to_vec(d)
    g_B = lambda a, b: [(1, (a,a,b,b)), (1, (b,b,a,a))]
    g_C = lambda a, b: [(1, (a,b,b,a)), (1, (b,a,a,b))]
    f_C = lambda a, b: [(1, (a,b,b,a)), (-1, (b,a,a,b))]
    f_B = lambda a, b: [(1, (a,a,b,b)), (-1, (b,b,a,a))]

    blocks.append(("d4_0_H_std", [[(1, (0,0,0,0)), (-1, (1,1,1,1))], std_sym(g_B), std_sym(g_C), std_anti(f_C)], (), ()))
    blocks.append(("d4_0_H_two", [two_sym(g_B), two_sym(g_C)], (), ()))
    blocks.append(("d4_0_H_sstd", [sign_std_anti(f_C)], (), ()))
    blocks.append(("d4_0_S_std", [std_anti(f_B)], (), ()))
    blocks.append(("d4_0_S_sstd", [sign_std_anti(f_B)], (), ()))

    words01 = [w for w in product(range(4), repeat=4) if odd_set(w) == frozenset({0, 1}) and has_adj_pair(w)]
    act_01 = lambda w: tuple({0:1, 1:0, 2:2, 3:3}[x] for x in w)
    act_23 = lambda w: tuple({0:0, 1:1, 2:3, 3:2}[x] for x in w)
    for s01 in (1, -1):
        for s23 in (1, -1):
            for srev in (1, -1):
                vecs, seen = [], set()
                for w in words01:
                    d = {}
                    for a01 in (0, 1):
                        w1 = act_01(w) if a01 else w
                        c1 = s01 if a01 else 1
                        for a23 in (0, 1):
                            w2 = act_23(w1) if a23 else w1
                            c2 = c1 * (s23 if a23 else 1)
                            for ar in (0, 1):
                                w3 = w2[::-1] if ar else w2
                                lincomb_add(d, c2 * (srev if ar else 1), w3)
                    v = to_vec(d)
                    if not v: continue
                    g = int(np.gcd.reduce([abs(c) for c, _ in v]))
                    v = [(c // g, ww) for c, ww in v]
                    if v[0][0] < 0: v = [(-c, ww) for c, ww in v]
                    key = tuple(v)
                    if key not in seen:
                        seen.add(key); vecs.append(v)
                lbl = f"d4_01_{'P' if s01==1 else 'M'}{'P' if s23==1 else 'M'}{'H' if srev==1 else 'S'}"
                if lbl == "d4_01_PPH":
                    vecs = [combine([(1, vecs[0]), (-1, vecs[1])]), combine([(2, vecs[0]), (-1, vecs[2])]), combine([(1, vecs[0]), (-1, vecs[3])])]
                elif lbl == "d4_01_MPS":
                    vecs = [combine([(1, vecs[0]), (1, vecs[1])]), combine([(2, vecs[0]), (-1, vecs[2])]), combine([(1, vecs[0]), (-1, vecs[3])])]
                blocks.append((lbl, vecs, (), ()))

    blocks.append(("w00_0_H_triv", [[(6,(0,0,0)),(-1,(0,1,1)),(-1,(1,1,0)),(-1,(0,2,2)),(-1,(2,2,0)),(-1,(0,3,3)),(-1,(3,3,0))]], (0,), (0,)))
    blocks.append(("w00_0_S_triv", [[(1,(0,1,1)),(-1,(1,1,0)),(1,(0,2,2)),(-1,(2,2,0)),(1,(0,3,3)),(-1,(3,3,0))]], (0,), (0,)))
    blocks.append(("w00_0_H_std",  [[(1,(0,1,1)),(1,(1,1,0)),(-1,(0,2,2)),(-1,(2,2,0))]], (0,), (0,)))
    blocks.append(("w00_0_S_std",  [[(1,(0,1,1)),(-1,(1,1,0)),(-1,(0,2,2)),(1,(2,2,0))]], (0,), (0,)))
    return blocks

def verify_suite_1():
    print("=" * 72)
    print("SUITE 1: Theorem 1.1 — All n >= 5, General Complex Hermitian (all d >= 1)")
    print("=" * 72)
    G_exact = {bn: sp.Matrix([[sp.sympify(s, locals={'n': n}) for s in row] for row in data['G']]) for bn, data in CERT_N_GE_5.items()}
    pts = [5, 6, 7, 8, 9]
    evals_by_pt = {}
    target = eval_target_orbits_symbolic(n)
    all_orbs = set(target.keys())
    for nv in pts:
        evals_by_pt[nv] = {}
        for bn, copies in build_n_ge_5_blocks_at_int(nv):
            m = len(copies[0])
            bd = {}
            for p in range(m):
                for q in range(p, m):
                    acc = defaultdict(Fraction)
                    for copy in copies:
                        for orb, val in inner_prod_orbits(copy[p], copy[q]).items():
                            acc[orb] += val; all_orbs.add(orb)
                    bd[(p, q)] = dict(acc)
            evals_by_pt[nv][bn] = bd

    for orb in sorted(all_orbs):
        lhs_o = sp.Integer(0)
        for bn, G in G_exact.items():
            m = G.rows
            for p in range(m):
                for q in range(p, m):
                    ys = [sp.Rational(evals_by_pt[nv][bn][(p, q)].get(orb, 0)) for nv in pts]
                    if all(y == 0 for y in ys): continue
                    poly = sp.expand(sp.interpolate(list(zip(pts, ys)), n))
                    assert sp.Poly(poly, n).degree() <= 2
                    lhs_o += (sp.Integer(1) if p == q else sp.Integer(2)) * G[p, q] * poly
        assert sp.simplify(lhs_o - target.get(orb, sp.Integer(0))) == 0
    print(f"  [PASS 1A] Exact symbolic trace-orbit identity 0 == 0 across all {len(all_orbs)} orbits for ALL n!")

    v_null = sp.Matrix([1, n - 2, (n - 2) / sp.Integer(2)])
    assert sp.simplify(G_exact['2_triv_4r'] * v_null) == sp.zeros(3, 1)
    psd_checks = [
        ('0_std_H', G_exact['0_std_H']), ('0_std_S', G_exact['0_std_S']), ('0_skew_S', G_exact['0_skew_S']),
        ('2_triv_4r[0:2,0:2]', G_exact['2_triv_4r'].extract([0, 1], [0, 1])),
        ('2_triv_3r', G_exact['2_triv_3r']), ('2_triv_a2ba', G_exact['2_triv_a2ba']),
        ('2_std_2', G_exact['2_std_2']), ('2_std_1', G_exact['2_std_1']),
    ]
    max_root, total_minors = -1e9, 0
    for bname, Mc in psd_checks:
        for r in range(1, Mc.rows + 1):
            total_minors += 1
            det_r = sp.cancel(Mc.extract(list(range(r)), list(range(r))).det())
            assert det_r.subs(n, 5) > 0
            num, den = sp.fraction(det_r)
            if sp.Poly(den, n).LC() < 0: num, den = -num, -den
            assert sp.Poly(num, n).LC() > 0 and sp.Poly(den, n).LC() > 0
            for rt in sp.real_roots(sp.Poly(den, n)): assert float(rt.evalf()) < 6.0
            for rt in sp.real_roots(sp.Poly(num, n)):
                rv = float(rt.evalf()); max_root = max(max_root, rv); assert rv < 6.0
    print(f"  [PASS 1B] Exact rational Sylvester (> 0 at n=5) & Sturm roots (< 6, max={max_root:.6f}) across all {total_minors} minors!")

    def direct_duchi_diff(As):
        nv = len(As)
        A2 = [A @ A for A in As]
        W = [[As[b] @ A2[a] @ As[b] for a in range(nv)] for b in range(nv)]
        W_tot = sum(W[b][a] for b in range(nv) for a in range(nv))
        S_all = np.real(np.sum(W_tot * W_tot.conj()))
        S_dist = sum(np.real(np.sum(W[b][a] * W[c][dd].conj()))
                     for a in range(nv) for b in range(nv) if b != a
                     for c in range(nv) if c != a and c != b
                     for dd in range(nv) if dd != a and dd != b and dd != c)
        return (nv - 1) * (nv - 2) * (nv - 3) * S_all - (nv**3) * S_dist

    def direct_sos_eval(As):
        nv = len(As)
        A2 = [A @ A for A in As]; A3 = [A2[i] @ As[i] for i in range(nv)]; A4 = [A2[i] @ A2[i] for i in range(nv)]
        W = [[As[i] @ A2[j] @ As[i] for j in range(nv)] for i in range(nv)]
        V = [[A2[i] @ A2[j] for j in range(nv)] for i in range(nv)]
        def eval_avg(G_num, mat_lists):
            ew, ev = np.linalg.eigh(G_num); ew = np.maximum(ew, 0.0)
            return sum(ew[r] * np.real(np.sum((c := sum(ev[p, r] * Xs[p] for p in range(len(Xs)))) * c.conj()))
                       for Xs in mat_lists for r in range(len(ew)) if ew[r] > 0) / len(mat_lists)
        W_r = [sum(W[i][j] for j in range(nv) if j != i) for i in range(nv)]
        W_c = [sum(W[j][i] for j in range(nv) if j != i) for i in range(nv)]
        V_r = [sum(V[i][j] for j in range(nv) if j != i) for i in range(nv)]
        V_c = [sum(V[j][i] for j in range(nv) if j != i) for i in range(nv)]
        V_p = [V_r[i] + V_c[i] for i in range(nv)]; V_m = [V_r[i] - V_c[i] for i in range(nv)]
        pairs = [(i, j) for i in range(nv) for j in range(nv) if i != j]
        tot = eval_avg(np.array(G_exact['0_std_H'].subs(n, nv).tolist(), dtype=float), [[A4[i]-A4[j], W_r[i]-W_r[j], W_c[i]-W_c[j], V_p[i]-V_p[j]] for i, j in pairs])
        tot += eval_avg(np.array(G_exact['0_std_S'].subs(n, nv).tolist(), dtype=float), [[V_m[i]-V_m[j]] for i, j in pairs])
        triples = [(i, j, k) for i in range(nv) for j in range(nv) if j != i for k in range(nv) if k != i and k != j]
        tot += eval_avg(np.array(G_exact['0_skew_S'].subs(n, nv).tolist(), dtype=float), [[(V[i][j]-V[j][i])+(V[j][k]-V[k][j])+(V[k][i]-V[i][k])] for i, j, k in triples])
        l4_1, l4_2, l3_1, l3_2, la_1, la_2 = [], [], [], [], [], []
        for a, b in pairs:
            S = sum(A2[c] for c in range(nv) if c != a and c != b)
            a3b, b3a, ba3, ab3 = A3[a]@As[b], A3[b]@As[a], As[b]@A3[a], As[a]@A3[b]
            a2ba, b2ab, abaa, babb = A2[a]@As[b]@As[a], A2[b]@As[a]@As[b], As[a]@As[b]@A2[a], As[b]@As[a]@A2[b]
            c2ab, c2ba, bac2, abc2 = S@As[a]@As[b], S@As[b]@As[a], As[b]@As[a]@S, As[a]@As[b]@S
            ac2b, bc2a = As[a]@S@As[b], As[b]@S@As[a]
            l4_1.append([(a3b+ba3)+(b3a+ab3), (c2ab+bac2)+(c2ba+abc2), ac2b+bc2a])
            l4_2.append([(a3b-ba3)-(b3a-ab3), (c2ab-bac2)-(c2ba-abc2), ac2b-bc2a])
            l3_1.append([(a3b-ba3)+(b3a-ab3), (c2ab-bac2)+(c2ba-abc2)])
            l3_2.append([(a3b+ba3)-(b3a+ab3), (c2ab+bac2)-(c2ba+abc2)])
            la_1.append([(a2ba-abaa)+(b2ab-babb)]); la_2.append([(a2ba+abaa)-(b2ab+babb)])
        for bn, l1, l2 in [('2_triv_4r', l4_1, l4_2), ('2_triv_3r', l3_1, l3_2), ('2_triv_a2ba', la_1, la_2)]:
            Gm = np.array(G_exact[bn].subs(n, nv).tolist(), dtype=float)
            tot += eval_avg(Gm, l1) + eval_avg(Gm, l2)
        l2_1, l2_2, l1_1, l1_2 = [], [], [], []
        for a, b in pairs:
            ab, ba = As[a]@As[b], As[b]@As[a]
            for c in range(nv):
                if c == a or c == b: continue
                for dd in range(nv):
                    if dd == a or dd == b or dd == c: continue
                    D2 = A2[c] - A2[dd]
                    c2ab, bac2, c2ba, abc2 = D2@ab, ba@D2, D2@ba, ab@D2
                    ac2b, bc2a = As[a]@D2@As[b], As[b]@D2@As[a]
                    l2_1.append([(c2ab+bac2)+(c2ba+abc2), ac2b+bc2a])
                    l2_2.append([(c2ab-bac2)-(c2ba-abc2), ac2b-bc2a])
                    l1_1.append([(c2ab-bac2)+(c2ba-abc2)]); l1_2.append([(c2ab+bac2)-(c2ba+abc2)])
        for bn, l1, l2 in [('2_std_2', l2_1, l2_2), ('2_std_1', l1_1, l1_2)]:
            Gm = np.array(G_exact[bn].subs(n, nv).tolist(), dtype=float)
            tot += eval_avg(Gm, l1) + eval_avg(Gm, l2)
        return tot

    rng = np.random.default_rng(42)
    for nv, d, mode in [(5,2,'Hermitian'),(5,3,'Hermitian'),(5,3,'PSD'),(6,3,'Hermitian'),(6,4,'PSD'),(7,3,'Hermitian')]:
        As = []
        for _ in range(nv):
            M = rng.normal(size=(d,d)) + 1j*rng.normal(size=(d,d))
            As.append(M + M.conj().T if mode == 'Hermitian' else M @ M.conj().T)
        lhs, rhs = direct_duchi_diff(As), direct_sos_eval(As)
        rel_err = abs(lhs - rhs) / max(1.0, abs(lhs))
        assert rel_err < 1e-12
        print(f"  [PASS 1C] n={nv}, d={d}, {mode:9s}: LHS={lhs:+.6e}, SOS={rhs:+.6e}, rel_err={rel_err:.2e}")

def verify_suite_2():
    print("\n" + "=" * 72)
    print("SUITE 2: Theorem 1.2 — n = 4, General Full-Rank Complex PSD (all d >= 1)")
    print("=" * 72)
    target = defaultdict(int)
    for a, b, c, e in product(range(4), repeat=4):
        orb = canon_trace((e, c, b, a, a, b, c, e))
        target[orb] += 6 if len({a, b, c, e}) < 4 else (6 - 64)
    blocks = make_n4_blocks()
    rhs_orbs = defaultdict(lambda: sp.Integer(0))
    max_den = 1
    for name, vecs, lw, rw in blocks:
        G = sp.Matrix([[sp.Rational(s) for s in row] for row in CERT_N4_G[name]])
        m = G.rows
        for k in range(1, m + 1): assert G[:k, :k].det() > 0
        for val in G: max_den = max(max_den, int(sp.fraction(val)[1]))
        for p in range(m):
            for q in range(m):
                if G[p, q] == 0: continue
                for c1, w1 in vecs[p]:
                    for c2, w2 in vecs[q]:
                        rhs_orbs[canon_trace(rw + w1[::-1] + lw + w2)] += G[p, q] * (c1 * c2)
    all_orbs = set(target.keys()) | set(rhs_orbs.keys())
    for orb in all_orbs: assert sp.simplify(rhs_orbs[orb] - target.get(orb, 0)) == 0
    print(f"  [PASS 2A] Exact symbolic trace-orbit identity 0 == 0 across all {len(all_orbs)} orbits!")
    print(f"  [PASS 2B] Exact rational Sylvester's criterion (> 0) on all {len(blocks)} blocks (max denom = {max_den})!")

    rng = np.random.default_rng(20261212)
    all_perms = list(permutations(range(4)))
    for d in [2, 3, 4]:
        A = [(X := rng.normal(size=(d,d)) + 1j*rng.normal(size=(d,d))).conj().T @ X for _ in range(4)]
        S_all = S_dist = 0.0
        for a, b, c, e in product(range(4), repeat=4):
            P = A[a] @ A[b] @ A[c] @ A[e]
            val = float(np.real(np.sum(np.abs(P)**2)))
            S_all += val
            if len({a, b, c, e}) == 4: S_dist += val
        lhs = 6.0 * S_all - 64.0 * S_dist
        rhs = 0.0
        def eval_word(w, perm):
            M = np.eye(d, dtype=np.complex128)
            for ch in w: M = M @ A[perm[ch]]
            return M
        for name, vecs, lw, rw in blocks:
            G_fl = np.array([[float(sp.Rational(s)) for s in row] for row in CERT_N4_G[name]], dtype=float)
            ew, ev = np.linalg.eigh(G_fl); assert ew[0] > 0.1
            bval = 0.0
            for perm in all_perms:
                V = [sum(c * eval_word(w, perm) for c, w in v) for v in vecs]
                if lw:
                    evA, ecA = np.linalg.eigh(A[perm[lw[0]]])
                    sqA = ecA @ np.diag(np.sqrt(np.maximum(evA, 0.0))) @ ecA.conj().T
                    V = [sqA @ M @ sqA for M in V]
                for r in range(len(ew)):
                    comb = sum(ev[p, r] * V[p] for p in range(len(V)))
                    bval += ew[r] * float(np.real(np.sum(np.abs(comb)**2)))
            rhs += bval / 24.0
        rel_err = abs(lhs - rhs) / max(1.0, abs(lhs))
        assert rel_err < 1e-12
        print(f"  [PASS 2C] n=4, d={d}, PSD      : LHS={lhs:+.6e}, SOS={rhs:+.6e}, rel_err={rel_err:.2e}")

def verify_suite_3():
    print("\n" + "=" * 72)
    print("SUITE 3: Theorem 1.4 — Sharp n = 4, d = 3 Indefinite Counterexample")
    print("=" * 72)
    s = sp.sqrt(sp.Rational(2, 3))
    As = [sp.Matrix([[0,1,0],[1,0,0],[0,0,0]]), sp.Matrix([[0,0,1],[0,0,0],[1,0,0]]),
          sp.Matrix([[0,0,0],[0,0,1],[0,1,0]]), s * sp.eye(3)]
    S_all = S_dist = sp.Integer(0)
    for a, b, c, e in product(range(4), repeat=4):
        P = As[a] * As[b] * As[c] * As[e]
        val = sp.simplify((P.T * P).trace())
        S_all += val
        if len({a, b, c, e}) == 4: S_dist += val
    S_all, S_dist = sp.simplify(S_all), sp.simplify(S_dist)
    diff = sp.simplify(6 * S_all - 64 * S_dist)
    rel = sp.simplify(diff / (64 * S_dist))
    print(f"  Exact S_all={S_all}, S_dist={S_dist}, 6*S_all-64*S_dist={diff}, rel={rel}")
    assert rel == sp.Rational(-1, 9)
    print("  [PASS 3] Exact -1/9 indefinite counterexample verified in exact arithmetic!")

if __name__ == "__main__":
    verify_suite_1()
    verify_suite_2()
    verify_suite_3()
    print("\nALL 3 SUITES PASSED 100.000%!")
