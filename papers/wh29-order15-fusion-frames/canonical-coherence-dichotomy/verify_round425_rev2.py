#!/usr/bin/env python3
"""
Round 425 (Rev2) Pure-Integer Zero-Rounding Interval Verifier (Unformalized)
Exact All-Order Mixed-State vs. Equiangular Dichotomy of L_17:
  - Part A (7/16 residuals: M in {55, 115, 61, 79, 97, 103, 91}):
      Non-negative two-copy primal certificates (W_k > 0, Block 0 only)
      proving L_{2,+}^{SDP}(M) > sqrt(3) for ALL trace-1 Hermitian operators
      (general non-equiangular mixed and pure states) in V_0(M).
  - Part B (9/16 residuals: M in {7, 13, 19, 31, 37, 43, 67, 73, 85}):
      Explicit strictly positive-definite T-invariant genuine mixed quantum
      states rho_M^* in D(V_0(M)) proving mu_mixed(M) < sqrt(3), which
      unconditionally block ALL t-copy mixed-state relaxations of EVERY
      order t = 1, 2, 3, ..., infinity (and establish strict equiangular-vs-
      mixed separation on {67, 73, 85}).

Zero floating-point operations (enforced via self-AST audit).
"""

import ast
import sys
from collections import defaultdict

SCALE = 10**40
DISP_SCALE = 10**6
CZ = (0, 0, 0, 0)
C1 = (SCALE, 0, 0, 0)

CERTS = {'part_a_aniso': {'55': {'M': 55, 'r': 19, 'nb': 19, 'K': 54, 'orbit_sizes': [12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 6, 6, 6, 6, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72, 72], 'W_int': [772, 772, 2164061, 776563, 772, 772, 2164060, 772, 772, 776563, 1543, 1543, 458292, 458293, 129, 129, 129, 129, 129, 1954358, 1213929, 129, 129, 12407, 129, 1954358, 1213929, 12407, 129, 129, 129, 129, 129, 129, 129, 129, 129, 650769, 129, 129, 129, 1393324, 935007, 254169, 1393324, 129, 129, 254169, 935007, 129, 129, 129, 129, 650769], 'S_tot': 1000000734, 'G_num': 1000507, 'G_den': 1000000000, 'factors': [5, 11]}, '115': {'M': 115, 'r': 39, 'nb': 39, 'K': 114, 'orbit_sizes': [24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 24, 6, 6, 6, 6, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144], 'W_int': [183, 183, 290734, 183, 183, 183, 971260, 183, 130775, 183, 183, 183, 183, 971260, 130775, 183, 183, 183, 183, 290734, 183, 183, 731, 731, 732, 732, 31, 31, 31, 31, 261316, 388484, 30264, 211874, 31, 280925, 30, 42270, 30, 20383, 31, 242086, 87810, 31, 30, 31, 31, 31, 242086, 87810, 31, 42270, 30, 31, 20383, 31, 31, 30, 31, 31, 261316, 30264, 31, 31, 31, 211874, 280925, 31, 30, 388484, 30, 31, 130467, 99303, 31, 31, 31, 30, 31, 31, 36836, 31, 30, 77447, 526321, 235885, 31, 298243, 30, 31, 269047, 31, 235885, 31, 31, 31, 30, 31, 77447, 298243, 526321, 30, 269047, 99303, 31, 31, 31, 30, 31, 30, 31, 130467, 36836, 31], 'S_tot': 1000000548, 'G_num': 229611, 'G_den': 1000000000, 'factors': [5, 23]}}, 'part_a_split': {'61': {'M': 61, 'r': 21, 'nb': 23, 'K': 62, 'orbit_sizes': [60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60, 60], 'W_int': [477576, 477576, 1605989, 134, 134, 134, 134, 265940, 118197, 1009638, 134, 134, 134, 69881, 758596, 134, 331598, 134, 134, 573827, 134, 1943366, 475748, 134, 134, 134, 134, 134, 700422, 134, 134, 134, 134, 134, 134, 700422, 134, 134, 134, 134, 134, 475748, 1943366, 134, 573827, 134, 134, 331598, 134, 758596, 69881, 134, 134, 134, 1009638, 118197, 265940, 134, 134, 134, 134, 1605989], 'S_tot': 999998880, 'G_num': 821259, 'G_den': 1000000000}, '79': {'M': 79, 'r': 27, 'nb': 29, 'K': 80, 'orbit_sizes': [78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78, 78], 'W_int': [282249, 282249, 80, 462466, 80, 80, 358202, 729138, 80, 80, 80, 80, 188973, 80, 10172, 80, 80, 80, 1112014, 80, 80, 80, 321543, 80, 80, 6115, 17405, 883961, 80, 1238288, 80, 80, 80, 509655, 80, 80, 80, 68546, 80, 80, 219525, 219525, 80, 80, 68546, 80, 80, 80, 509655, 80, 80, 80, 1238288, 80, 883961, 17405, 6115, 80, 80, 321543, 80, 80, 80, 1112014, 80, 80, 80, 10172, 80, 188973, 80, 80, 80, 80, 729138, 358202, 80, 80, 462466, 80], 'S_tot': 999999312, 'G_num': 484775, 'G_den': 1000000000}, '97': {'M': 97, 'r': 33, 'nb': 35, 'K': 98, 'orbit_sizes': [96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96, 96], 'W_int': [187573, 187573, 53, 556157, 53, 53, 471495, 53, 53, 53, 53, 53, 53, 261060, 53, 53, 239535, 343451, 312877, 53, 815654, 53, 211381, 53, 82029, 53, 53, 122393, 53, 53, 53, 53, 53, 53, 54534, 53, 53, 164697, 53, 390940, 53, 176576, 53, 53, 233622, 17297, 53, 53, 565419, 53, 53, 565418, 53, 53, 17297, 233621, 53, 53, 176576, 53, 390940, 53, 164697, 53, 53, 54534, 53, 53, 53, 53, 53, 53, 122394, 53, 53, 82030, 53, 211376, 53, 815652, 53, 312878, 343451, 239536, 53, 53, 261060, 53, 53, 53, 53, 53, 53, 471492, 53, 53, 556156, 53], 'S_tot': 999999072, 'G_num': 324308, 'G_den': 1000000000}, '103': {'M': 103, 'r': 35, 'nb': 37, 'K': 104, 'orbit_sizes': [102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102, 102], 'W_int': [167265, 167265, 48, 47, 48, 278420, 48, 48, 132517, 48, 67, 241189, 48, 47, 232868, 48, 47, 147240, 48, 9653, 48, 7750, 135124, 48, 48, 49, 47, 406916, 383723, 47, 47, 792112, 48, 47, 127637, 48, 47, 200932, 286265, 48, 386589, 48, 48, 48, 176186, 48, 47, 48, 667878, 47, 48, 120104, 48, 48, 120104, 48, 47, 667878, 48, 47, 48, 176186, 48, 48, 48, 386589, 48, 286265, 200932, 47, 48, 127637, 47, 48, 792112, 47, 47, 383723, 406916, 47, 49, 48, 48, 135124, 7750, 48, 9653, 48, 147240, 47, 48, 232868, 47, 48, 241189, 67, 48, 132517, 48, 48, 278420, 48, 47, 48], 'S_tot': 1000000248, 'G_num': 291113, 'G_den': 1000000000}}, 'part_a_m91': {'M': 91, 'r': 31, 'nb': 51, 'K': 67, 'orbit_sizes': [24, 24, 24, 24, 24, 24, 24, 12, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 12, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 12, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 12, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144, 144], 'W_int': [1599047, 75452, 311, 311, 311, 311, 311, 622, 52, 52, 237006, 52, 52, 52, 385602, 229990, 229990, 385602, 52, 52, 52, 237006, 622, 52, 52, 21031, 52, 52, 97892, 154604, 52, 52, 52, 328368, 725681, 443804, 18230, 622, 52, 52, 744163, 964873, 52, 2145, 52, 52, 242263, 52, 52, 52, 52, 23615, 622, 52, 52, 52, 52, 52, 806498, 52, 52, 253475, 52, 52, 52, 52, 131241], 'S_tot': 1000000608, 'G_num': 368327, 'G_den': 1000000000}, 'part_b_aniso': {'85': {'M': 85, 'factors': [5, 17], 'r': 29, 'x_int': [451433, 155043, 360287, 208627, 370524, 376549, 379123, 260913, 410281, 337511, 547866, 231585, 289478, 408454, 424652, 408454, 289478, 231585, 547866, 337511, 410281, 260913, 379123, 376549, 370524, 208627, 360287, 155043, 451433], 'D_tot': 10000000}}, 'part_b_split': {'7': {'p': 7, 'r': 3, 'x_int': [3047104, 2410230, 4542666], 'a_int': 780008, 'b_int': 0, 'D_tot': 10000000}, '13': {'p': 13, 'r': 5, 'x_int': [1856185, 2018538, 2348525, 1428228, 2348525], 'a_int': -281204, 'b_int': 0, 'D_tot': 10000001}, '19': {'p': 19, 'r': 7, 'x_int': [1327809, 1464757, 1433403, 993674, 2353280, 993674, 1433403], 'a_int': -290510, 'b_int': 0, 'D_tot': 10000000}, '31': {'p': 31, 'r': 11, 'x_int': [840100, 899244, 1187428, 1029909, 968133, 331079, 1227559, 331079, 968133, 1029909, 1187428], 'a_int': -161973, 'b_int': 0, 'D_tot': 10000001}, '37': {'p': 37, 'r': 13, 'x_int': [710681, 708663, 1111262, 575606, 800755, 461089, 908975, 865281, 908975, 461089, 800755, 575606, 1111262], 'a_int': 6054, 'b_int': 0, 'D_tot': 9999999}, '43': {'p': 43, 'r': 15, 'x_int': [621729, 596551, 822507, 478827, 771529, 657007, 817956, 501694, 682679, 501694, 817956, 657007, 771529, 478827, 822507], 'a_int': 81585, 'b_int': 0, 'D_tot': 9999999}, '67': {'p': 67, 'r': 23, 'x_int': [403455, 406483, 419698, 364293, 517247, 260482, 566669, 329853, 588629, 332786, 541739, 444649, 457972, 444649, 541739, 332786, 588629, 329853, 566669, 260482, 517247, 364293, 419698], 'a_int': -12300, 'b_int': 0, 'D_tot': 10000000}, '73': {'p': 73, 'r': 25, 'x_int': [369898, 359225, 481291, 272812, 390867, 474383, 467941, 279314, 459567, 238721, 586447, 403084, 454599, 252825, 454599, 403084, 586447, 238721, 459567, 279314, 467941, 474383, 390867, 272812, 481291], 'a_int': 45284, 'b_int': 0, 'D_tot': 10000000}}}


def self_ast_audit():
    with open(__file__, "r", encoding="utf-8") as fh:
        src = fh.read()
    tree = ast.parse(src)
    forbidden_calls = {"float", "complex", "round"}
    forbidden_mods = {"math", "cmath", "numpy", "scipy", "decimal", "fractions", "clarabel"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            raise AssertionError(f"Forbidden float/complex literal at line {node.lineno}")
        if isinstance(node, ast.Div):
            raise AssertionError(f"Forbidden true-division '/' at line {node.lineno}")
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in forbidden_calls:
                raise AssertionError(f"Forbidden call {node.func.id} at line {node.lineno}")
        if isinstance(node, ast.Import):
            for al in node.names:
                if al.name.split(".")[0] in forbidden_mods:
                    raise AssertionError(f"Forbidden import {al.name} at line {node.lineno}")
        if isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in forbidden_mods:
                raise AssertionError(f"Forbidden from-import {node.module} at line {node.lineno}")


def cdiv(a, b):
    assert b > 0
    return -((-a) // b)


def isqrt_exact(n):
    assert n >= 0
    if n < 2:
        return n
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            return x
        x = y


def iv_to_mr(lo, hi):
    assert lo <= hi
    m = (lo + hi) // 2
    e = max(m - lo, hi - m)
    return m, e


def mr_sqrt(m, e):
    lo = m - e
    hi = m + e
    assert lo >= 0
    s_lo = isqrt_exact(lo * SCALE)
    s_hi = isqrt_exact(hi * SCALE)
    if s_hi * s_hi < hi * SCALE:
        s_hi += 1
    return iv_to_mr(s_lo, s_hi)


def mr_mul(m1, e1, m2, e2):
    prod = m1 * m2
    m = prod // SCALE
    err = cdiv(abs(m1) * e2 + abs(m2) * e1 + e1 * e2, SCALE) + 1
    return m, err


def mr_div_pos(m1, e1, m2, e2):
    d_lo = m2 - e2
    d_hi = m2 + e2
    assert d_lo > 0
    n_lo = m1 - e1
    n_hi = m1 + e1
    lo = (n_lo * SCALE) // d_hi if n_lo >= 0 else -cdiv((-n_lo) * SCALE, d_lo)
    hi = cdiv(n_hi * SCALE, d_lo) if n_hi >= 0 else (n_hi * SCALE) // d_hi
    return iv_to_mr(lo, hi)


def cmr_mul(z1, z2):
    r1, er1, i1, ei1 = z1
    r2, er2, i2, ei2 = z2
    rr_m, rr_e = mr_mul(r1, er1, r2, er2)
    ii_m, ii_e = mr_mul(i1, ei1, i2, ei2)
    ri_m, ri_e = mr_mul(r1, er1, i2, ei2)
    ir_m, ir_e = mr_mul(i1, ei1, r2, er2)
    return (rr_m - ii_m, rr_e + ii_e, ri_m + ir_m, ri_e + ir_e)


def cmr_add(z1, z2):
    return (z1[0] + z2[0], z1[1] + z2[1], z1[2] + z2[2], z1[3] + z2[3])


def cmr_sub(z1, z2):
    return (z1[0] - z2[0], z1[1] + z2[1], z1[2] - z2[2], z1[3] + z2[3])


def cmr_conj(z):
    return (z[0], z[1], -z[2], z[3])


def cmr_mul_i(z):
    return (-z[2], z[3], z[0], z[1])


def cmr_mul_real(z, mr, er):
    rm, re = mr_mul(z[0], z[1], mr, er)
    im, ie = mr_mul(z[2], z[3], mr, er)
    return (rm, re, im, ie)


def cmr_div_pos_real(z, mr, er):
    rm, re = mr_div_pos(z[0], z[1], mr, er)
    im, ie = mr_div_pos(z[2], z[3], mr, er)
    return (rm, re, im, ie)


def atan_recip_bracket(m):
    ext = 10**6
    S = SCALE * ext
    lo = 0
    hi = 0
    m2 = m * m
    p = m
    k = 0
    while True:
        denom = (2 * k + 1) * p
        t_lo = S // denom
        t_hi = cdiv(S, denom)
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if t_hi == 0:
            break
        p *= m2
        k += 1
        if k > 100:
            rem = cdiv(S, (2 * k + 1) * p)
            lo -= rem
            hi += rem
            break
    return lo // ext, cdiv(hi, ext)


def pi_bracket():
    a_lo, a_hi = atan_recip_bracket(5)
    b_lo, b_hi = atan_recip_bracket(239)
    return 16 * a_lo - 4 * b_hi, 16 * a_hi - 4 * b_lo


def cos_sin_small_bracket(x_lo, x_hi):
    def eval_cos(x):
        s_lo = SCALE
        s_hi = SCALE
        term_lo = SCALE
        term_hi = SCALE
        x2_lo = (x * x) // SCALE
        x2_hi = cdiv(x * x, SCALE)
        for k in range(1, 25):
            d = (2 * k - 1) * (2 * k)
            term_lo = (term_lo * x2_lo) // (SCALE * d)
            term_hi = cdiv(term_hi * x2_hi, SCALE * d)
            if k % 2 == 1:
                s_lo -= term_hi
                s_hi -= term_lo
            else:
                s_lo += term_lo
                s_hi += term_hi
        s_lo -= term_hi
        s_hi += term_hi
        return s_lo, s_hi

    def eval_sin(x):
        s_lo = x
        s_hi = x
        term_lo = x
        term_hi = x
        x2_lo = (x * x) // SCALE
        x2_hi = cdiv(x * x, SCALE)
        for k in range(1, 25):
            d = (2 * k) * (2 * k + 1)
            term_lo = (term_lo * x2_lo) // (SCALE * d)
            term_hi = cdiv(term_hi * x2_hi, SCALE * d)
            if k % 2 == 1:
                s_lo -= term_hi
                s_hi -= term_lo
            else:
                s_lo += term_lo
                s_hi += term_hi
        s_lo -= term_hi
        s_hi += term_hi
        return s_lo, s_hi

    c_lo = eval_cos(x_hi)[0]
    c_hi = eval_cos(x_lo)[1]
    s_lo = eval_sin(x_lo)[0]
    s_hi = eval_sin(x_hi)[1]
    return iv_to_mr(c_lo, c_hi), iv_to_mr(s_lo, s_hi)


def trig_2pi_cmr(num, den, pi_iv):
    num = num % den
    if num == 0:
        return C1
    if 2 * num == den:
        return (-SCALE, 0, 0, 0)
    if 4 * num == den:
        return (0, 0, SCALE, 0)
    if 4 * num == 3 * den:
        return (0, 0, -SCALE, 0)

    pi_lo, pi_hi = pi_iv
    q = (8 * num) // den
    r_num = 8 * num - q * den
    if q % 2 == 0:
        red_num = r_num
    else:
        red_num = den - r_num
    x_lo = (red_num * pi_lo) // (4 * den)
    x_hi = cdiv(red_num * pi_hi, 4 * den)
    (cm, ce), (sm, se) = cos_sin_small_bracket(x_lo, x_hi)

    if q == 0:
        return (cm, ce, sm, se)
    if q == 1:
        return (sm, se, cm, ce)
    if q == 2:
        return (-sm, se, cm, ce)
    if q == 3:
        return (-cm, ce, sm, se)
    if q == 4:
        return (-cm, ce, -sm, se)
    if q == 5:
        return (-sm, se, -cm, ce)
    if q == 6:
        return (sm, se, -cm, ce)
    return (cm, ce, -sm, se)


def check_real_sym_pd_ldl(Am, Ae):
    n = len(Am)
    Lm = [[0] * n for _ in range(n)]
    Le = [[0] * n for _ in range(n)]
    Dm = [0] * n
    De = [0] * n
    min_piv_lo = None
    for j in range(n):
        sm = Am[j][j]
        se = Ae[j][j]
        for k in range(j):
            lm, le = Lm[j][k], Le[j][k]
            l2m, l2e = mr_mul(lm, le, lm, le)
            pm, pe = mr_mul(l2m, l2e, Dm[k], De[k])
            sm -= pm
            se += pe
        piv_lo = sm - se
        if piv_lo <= 0:
            raise AssertionError(f"Real LDL failed at pivot {j}: lo={piv_lo}")
        if min_piv_lo is None or piv_lo < min_piv_lo:
            min_piv_lo = piv_lo
        Dm[j], De[j] = sm, se
        Lm[j][j], Le[j][j] = SCALE, 0
        for i in range(j + 1, n):
            rm = Am[i][j]
            re = Ae[i][j]
            for k in range(j):
                p1m, p1e = mr_mul(Lm[i][k], Le[i][k], Lm[j][k], Le[j][k])
                p2m, p2e = mr_mul(p1m, p1e, Dm[k], De[k])
                rm -= p2m
                re += p2e
            Lm[i][j], Le[i][j] = mr_div_pos(rm, re, Dm[j], De[j])
    return min_piv_lo


def prim_root(p):
    for g in range(2, p):
        if len({pow(g, k, p) for k in range(1, p)}) == p - 1:
            return g
    raise AssertionError(f"No primitive root for {p}")


def fmt_dec(val_int, scale_int=DISP_SCALE):
    neg = val_int < 0
    v = -val_int if neg else val_int
    s = f"{v // scale_int}.{v % scale_int:06d}"
    return "-" + s if neg else s


def build_aniso_torus_int(q, pi_iv):
    inv2 = (q + 1) // 2
    omega_q = [trig_2pi_cmr(k, q, pi_iv) for k in range(q)]
    zeta_qp1 = [trig_2pi_cmr(k, q + 1, pi_iv) for k in range(q + 1)]
    rtq = mr_sqrt(q * SCALE, 0)
    inv_rtq = mr_div_pos(SCALE, 0, rtq[0], rtq[1])

    def D_mat(a, b):
        M = [[CZ for _ in range(q)] for _ in range(q)]
        base = (a * b * inv2) % q
        for x in range(q):
            M[(x + a) % q][x] = omega_q[(base + b * x) % q]
        return M

    def mat_mul_c(A, B):
        C = [[CZ for _ in range(q)] for _ in range(q)]
        for i in range(q):
            for j in range(q):
                acc = CZ
                for k in range(q):
                    if A[i][k] != CZ and B[k][j] != CZ:
                        acc = cmr_add(acc, cmr_mul(A[i][k], B[k][j]))
                C[i][j] = acc
        return C

    def mat_dag_c(A):
        return [[cmr_conj(A[j][i]) for j in range(q)] for i in range(q)]

    T_elems = []
    for a in range(q):
        for b in range(q):
            if (a * a - a * b + b * b) % q == 1:
                T_elems.append(((a, (-b) % q), (b, (a - b) % q)))

    def mm2(A, B):
        return (
            ((A[0][0] * B[0][0] + A[0][1] * B[1][0]) % q, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % q),
            ((A[1][0] * B[0][0] + A[1][1] * B[1][0]) % q, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % q),
        )

    gen = None
    for g in T_elems:
        cur = g
        ord_g = 1
        while cur != ((1, 0), (0, 1)):
            cur = mm2(cur, g)
            ord_g += 1
        if ord_g == q + 1:
            gen = g
            break
    alpha, beta = gen[0]
    gamma, delta = gen[1]
    inv_beta = pow(beta, q - 2, q)

    # Exact algebraic Fourier-chirp formula (Proposition 2.2):
    # (U_raw)_{x,y} = q^{-1/2} omega_q^{inv2 * inv_beta * (delta*x^2 - 2*x*y + alpha*y^2)}
    # satisfies U_raw D_{1,0} U_raw^dag = D_{alpha,gamma} and U_raw D_{0,1} U_raw^dag = D_{beta,delta} identically.
    assert (alpha * delta - beta * gamma) % q == 1
    assert (beta * inv_beta) % q == 1
    U_raw = [[CZ for _ in range(q)] for _ in range(q)]
    for x in range(q):
        for y in range(q):
            exp = (inv2 * inv_beta * (delta * x * x - 2 * x * y + alpha * y * y)) % q
            U_raw[x][y] = cmr_mul_real(omega_q[exp], inv_rtq[0], inv_rtq[1])
    # Sanity cross-check of exact covariance in interval arithmetic:
    D10 = D_mat(1, 0)
    D01 = D_mat(0, 1)
    Dg10 = D_mat(alpha % q, gamma % q)
    Dg01 = D_mat(beta % q, delta % q)
    udag = mat_dag_c(U_raw)
    for lhs_D, rhs_D in ((D10, Dg10), (D01, Dg01)):
        conj_D = mat_mul_c(mat_mul_c(U_raw, lhs_D), udag)
        for i in range(q):
            for j in range(q):
                dr, der, di, dei = cmr_sub(conj_D[i][j], rhs_D[i][j])
                assert abs(dr) <= der and abs(di) <= dei

    U_pows = [[[C1 if i == j else CZ for j in range(q)] for i in range(q)]]
    for _ in range(q + 1):
        U_pows.append(mat_mul_c(U_pows[-1], U_raw))
    ph_z = U_pows[q + 1][0][0]
    k_ph = None
    # Rigorous root-gap isolation: det(U_raw)^4 = 1 => lambda_0^(4q) = 1,
    # so any two distinct (8q)-th roots of unity are separated by > SCALE / (3*q).
    gap_bound = SCALE // (10 * q)
    for k8 in range(8):
        r8 = trig_2pi_cmr(k8, 8, pi_iv)
        dr, der, di, dei = cmr_sub(ph_z, r8)
        if abs(dr) <= der and abs(di) <= dei:
            assert der < gap_bound and dei < gap_bound
            k_ph = k8
            break
    assert k_ph is not None

    U_norm_pows = []
    for t in range(q + 1):
        fac = trig_2pi_cmr((-k_ph * t) % (8 * (q + 1)), 8 * (q + 1), pi_iv)
        U_norm_pows.append([[cmr_mul(U_pows[t][i][j], fac) for j in range(q)] for i in range(q)])

    projs = []
    m0 = None
    for k in range(q + 1):
        Pk = [[CZ for _ in range(q)] for _ in range(q)]
        for t in range(q + 1):
            fac = zeta_qp1[(-k * t) % (q + 1)]
            Ut = U_norm_pows[t]
            for i in range(q):
                for j in range(q):
                    Pk[i][j] = cmr_add(Pk[i][j], cmr_mul(Ut[i][j], fac))
        for i in range(q):
            for j in range(q):
                r_v, er_v, i_v, ei_v = Pk[i][j]
                Pk[i][j] = (r_v // (q + 1), cdiv(er_v, q + 1) + 1, i_v // (q + 1), cdiv(ei_v, q + 1) + 1)
        tr_m = sum(Pk[i][i][0] for i in range(q))
        tr_e = sum(Pk[i][i][1] for i in range(q))
        # Exact projector trace is an integer; error < 1/4 uniquely isolates 0 vs 1.
        assert tr_e < SCALE // 4
        if abs(tr_m) <= tr_e:
            assert m0 is None
            m0 = k
        else:
            assert abs(tr_m - SCALE) <= tr_e
        projs.append(Pk)
    assert m0 is not None

    evecs = []
    for c in range(1, q + 1):
        Pk = projs[(m0 + c) % (q + 1)]
        best_x = 0
        best_lo = Pk[0][0][0] - Pk[0][0][1]
        for x in range(1, q):
            lo = Pk[x][x][0] - Pk[x][x][1]
            if lo > best_lo:
                best_lo = lo
                best_x = x
        assert best_lo > 0
        nm, ne = mr_sqrt(Pk[best_x][best_x][0], Pk[best_x][best_x][1])
        evecs.append([cmr_div_pos_real(Pk[x][best_x], nm, ne) for x in range(q)])

    visited = {(0, 0)}
    orbits = [[(0, 0)]]
    for a in range(q):
        for b in range(q):
            if (a, b) in visited:
                continue
            orb = []
            cur = (a, b)
            while cur not in visited:
                visited.add(cur)
                orb.append(cur)
                cur = ((alpha * cur[0] + beta * cur[1]) % q, (gamma * cur[0] + delta * cur[1]) % q)
            orbits.append(orb)

    D_reps = []
    for oid, orb in enumerate(orbits):
        if oid == 0:
            D_reps.append([[C1 if i == j else CZ for j in range(q)] for i in range(q)])
            continue
        a_o, b_o = orb[0]
        base = (a_o * b_o * inv2) % q
        Dv = []
        for j in range(q):
            vj = evecs[j]
            col = [CZ for _ in range(q)]
            for x in range(q):
                col[(x + a_o) % q] = cmr_mul(omega_q[(base + b_o * x) % q], vj[x])
            Dv.append(col)
        Dt = [[CZ for _ in range(q)] for _ in range(q)]
        for i in range(q):
            vi = evecs[i]
            for j in range(q):
                dvj = Dv[j]
                acc = CZ
                for x in range(q):
                    acc = cmr_add(acc, cmr_mul(cmr_conj(vi[x]), dvj[x]))
                Dt[i][j] = acc
        D_reps.append(Dt)
    return list(range(1, q + 1)), D_reps




def build_split_factor_full(p, pi_iv):
    g = prim_root(p)
    inv2 = (p + 1) // 2
    omega = [trig_2pi_cmr(k, p, pi_iv) for k in range(p)]
    zeta = [trig_2pi_cmr(k, p - 1, pi_iv) for k in range(p - 1)]
    inv_sqrt_pm1 = mr_div_pos(SCALE, 0, *mr_sqrt((p - 1) * SCALE, 0))
    gp = [pow(g, j, p) for j in range(p - 1)]

    B = [[CZ] * p for _ in range(p)]
    B[0][0] = C1
    for k in range(p - 1):
        for j in range(p - 1):
            B[gp[j]][k + 1] = cmr_mul_real(zeta[(-j * k) % (p - 1)], *inv_sqrt_pm1)
    B_dag = [[cmr_conj(B[i][j]) for i in range(p)] for j in range(p)]

    t_c = [0] + list(range(p - 1))
    f_c = [0] + [k % 3 for k in range(p - 1)]
    t_reps = [(0, 0, 1), (0, 1, p - 1), (1, 0, p - 1)] + [(1, c, p - 1) for c in range(1, p)]
    j_map = {0: 0, 1: 2, 2: 1}
    for c in range(1, p):
        j_map[2 + c] = 2 + (p - c)

    D_t = []
    for q, rr, sz in t_reps:
        DB = [[CZ] * p for _ in range(p)]
        for x in range(p):
            ph = omega[((q * rr * inv2) + rr * x) % p]
            dst = (x + q) % p
            row_B = B[x]
            row_DB = DB[dst]
            for col in range(p):
                if row_B[col] != CZ:
                    row_DB[col] = cmr_mul(ph, row_B[col])
        Dt = [[CZ] * p for _ in range(p)]
        for i in range(p):
            bi = B_dag[i]
            for j in range(p):
                acc = CZ
                for x in range(p):
                    if bi[x] != CZ and DB[x][j] != CZ:
                        acc = cmr_add(acc, cmr_mul(bi[x], DB[x][j]))
                Dt[i][j] = acc
        D_t.append((Dt, sz))
    return t_c, f_c, D_t, j_map




def build_split_prime_V0_orbits(p, pi_iv):
    g = prim_root(p)
    m = (p - 1) // 3
    a = pow(g, m, p)
    inv2 = (p + 1) // 2
    r = m + 1
    omega = [trig_2pi_cmr(k, p, pi_iv) for k in range(p)]
    zeta = [trig_2pi_cmr(k, m, pi_iv) for k in range(m)]
    inv_rt3m = mr_mul(
        *mr_div_pos(SCALE, 0, *mr_sqrt(3 * SCALE, 0)),
        *mr_div_pos(SCALE, 0, *mr_sqrt(m * SCALE, 0)),
    )
    BF = [[CZ] * r for _ in range(p)]
    BF[0][0] = C1
    for j in range(m):
        gj = pow(g, j, p)
        for s in range(3):
            x = (gj * pow(a, s, p)) % p
            for k in range(m):
                BF[x][k + 1] = cmr_mul_real(zeta[(-j * k) % m], *inv_rt3m)
    BF_dag = [[cmr_conj(BF[x][i]) for x in range(p)] for i in range(r)]

    t_reps = [(0, 1), (1, 0)] + [(1, c) for c in range(1, p)]
    D_t_reps = []
    for q_v, r_v in t_reps:
        DBF = [[CZ] * r for _ in range(p)]
        for x in range(p):
            ph = omega[((q_v * r_v * inv2) + r_v * x) % p]
            dst = (x + q_v) % p
            rx = BF[x]
            rd = DBF[dst]
            for col in range(r):
                if rx[col] != CZ:
                    rd[col] = cmr_mul(ph, rx[col])
        Dt = [[CZ] * r for _ in range(r)]
        for i in range(r):
            bi = BF_dag[i]
            for j in range(r):
                acc = CZ
                for x in range(p):
                    if bi[x] != CZ and DBF[x][j] != CZ:
                        acc = cmr_add(acc, cmr_mul(bi[x], DBF[x][j]))
                Dt[i][j] = acc
        D_t_reps.append(Dt)
    return m, r, D_t_reps


def verify_block0_primal_vectors(V_orbs, orbit_sizes, W_int, S_tot, G_num, G_den, r_trace, M, label):
    """
    V_orbs[k] is a list of (v_vec, sub_sz) pairs where sum sub_sz == orbit_sizes[k]
    and each v_vec is a length-nb list of cmr complex numbers.
    Checks W_k >= 0, sum W_k * orbit_sizes[k] == S_tot > 0, M^2 * G_num > 3 * G_den,
    and Block-0 matrix sum_k (W_k / S_tot) sum (sub_sz * Re(v v^H)) - (G_num/G_den) e e^T >> 0.
    """
    K = len(V_orbs)
    assert len(W_int) == K
    assert all(w >= 0 for w in W_int), f"{label}: negative weight found!"
    assert sum(orbit_sizes) == M * M - 1
    assert sum(W_int[k] * orbit_sizes[k] for k in range(K)) == S_tot
    assert S_tot > 0 and G_num > 0 and G_den > 0
    assert M * M * G_num > 3 * G_den, f"{label}: certified bound <= sqrt(3)!"

    nb = len(V_orbs[0][0][0])
    Am = [[0] * nb for _ in range(nb)]
    Ae = [[0] * nb for _ in range(nb)]
    for k in range(K):
        wk = W_int[k]
        if wk == 0:
            continue
        for v, sub_sz in V_orbs[k]:
            ws_m, ws_e = mr_div_pos(wk * sub_sz * SCALE, 0, S_tot * SCALE, 0)
            for i in range(nb):
                r1, er1, i1, ei1 = v[i]
                for j in range(i + 1):
                    r2, er2, i2, ei2 = v[j]
                    p1m, p1e = mr_mul(r1, er1, r2, er2)
                    p2m, p2e = mr_mul(i1, ei1, i2, ei2)
                    cm, ce = mr_mul(ws_m, ws_e, p1m + p2m, p1e + p2e)
                    Am[i][j] += cm
                    Ae[i][j] += ce

    gm, ge = mr_div_pos(G_num * SCALE, 0, G_den * SCALE, 0)
    for i in range(r_trace):
        for j in range(i + 1):
            Am[i][j] -= gm
            Ae[i][j] += ge
    for i in range(nb):
        for j in range(i + 1, nb):
            Am[i][j] = Am[j][i]
            Ae[i][j] = Ae[j][i]

    min_piv = check_real_sym_pd_ldl(Am, Ae)
    L_lb = isqrt_exact((M * M * G_num * DISP_SCALE * DISP_SCALE) // G_den)
    print(f"  [PASS] Part A Primal {label:5s} (nb={nb:2d}, K={K:3d}, min_W={min(W_int):3d} >= 0): L_{{2,+}}^SDP({M}) >= {fmt_dec(L_lb)} > sqrt(3), min_piv_lo > 0")
    return L_lb, min_piv


def main():
    self_ast_audit()
    assert CERTS is not None, "CERTS payload not populated!"
    print("=== Round 425 (Rev2) Pure-Integer Zero-Rounding Interval Verifier (Unformalized) ===")
    print("  [PASS] Self-AST audit: zero float/complex/true-division/external-math tokens.")
    pi_iv = pi_bracket()
    invrt2 = mr_div_pos(SCALE, 0, *mr_sqrt(2 * SCALE, 0))

    # Build anisotropic torus cache for q in {5, 11, 17, 23}
    aniso_cache = {}
    for q in (5, 11, 17, 23):
        aniso_cache[q] = build_aniso_torus_int(q, pi_iv)

    print("\n--- Part A: Non-Negative Two-Copy Primal Certificates (Block 0 Only, 7/16 Residuals) ---")
    # A1: Anisotropic pairs M in {55, 115}
    for M_str in ("55", "115"):
        rec = CERTS["part_a_aniso"][M_str]
        M = rec["M"]
        q1, q2 = rec["factors"]
        assert q1 * q2 == M
        c1, D1 = aniso_cache[q1]
        c2, D2 = aniso_cache[q2]
        basis = [(i, j) for i in range(q1) for j in range(q2) if (c1[i] + c2[j]) % 3 == 0]
        r = len(basis)
        assert r == rec["r"]
        orbit_list = (
            [(0, b, q2 + 1) for b in range(1, q2)]
            + [(a, 0, q1 + 1) for a in range(1, q1)]
            + [(a, b, (q1 + 1) * (q2 + 1)) for a in range(1, q1) for b in range(1, q2)]
        )
        orbit_sizes = [sz for _, _, sz in orbit_list]
        assert orbit_sizes == rec["orbit_sizes"]
        V_orbs = []
        for a, b, sz in orbit_list:
            v = [cmr_mul(D1[a][i][i], D2[b][j][j]) for (i, j) in basis]
            V_orbs.append([(v, sz)])
        verify_block0_primal_vectors(
            V_orbs, orbit_sizes, rec["W_int"], rec["S_tot"], rec["G_num"], rec["G_den"], r, M, f"M={M}"
        )

    # A2: Split primes p in {61, 79, 97, 103}
    for p_str in ("61", "79", "97", "103"):
        rec = CERTS["part_a_split"][p_str]
        p = rec["M"]
        m, r, D_t_reps = build_split_prime_V0_orbits(p, pi_iv)
        assert r == rec["r"]
        K = len(D_t_reps)
        orbit_sizes = [p - 1] * K
        assert orbit_sizes == rec["orbit_sizes"]
        V_orbs = []
        for Dt in D_t_reps:
            v = [Dt[i][i] for i in range(r)]
            v.append(cmr_mul_real(cmr_add(Dt[0][1], Dt[1][0]), *invrt2))
            v.append(cmr_mul_real(cmr_mul_i(cmr_sub(Dt[0][1], Dt[1][0])), *invrt2))
            V_orbs.append([(v, p - 1)])
        verify_block0_primal_vectors(
            V_orbs, orbit_sizes, rec["W_int"], rec["S_tot"], rec["G_num"], rec["G_den"], r, p, f"p={p}"
        )

    # A3: Two-split-prime composite M = 91 = 7 * 13
    rec91 = CERTS["part_a_m91"]
    p1, p2, M = 7, 13, 91
    t1, f1, D1_t, jm1 = build_split_factor_full(p1, pi_iv)
    t2, f2, D2_t, jm2 = build_split_factor_full(p2, pi_iv)
    basis91 = [(i, j) for i in range(p1) for j in range(p2) if (f1[i] + f2[j]) % 3 == 0]
    r91 = len(basis91)
    assert r91 == rec91["r"] == 31
    pairs0 = [
        (idx1, idx2)
        for idx1, (i1, j1) in enumerate(basis91)
        for idx2, (i2, j2) in enumerate(basis91)
        if (t1[i1] - t1[i2]) % (p1 - 1) == 0 and (t2[j1] - t2[j2]) % (p2 - 1) == 0
    ]
    diag_p = [a for (a, b) in pairs0 if a == b]
    off_p = [(a, b) for (a, b) in pairs0 if a < b]
    nb91 = len(diag_p) + 2 * len(off_p)
    assert nb91 == rec91["nb"] == 51
    seen_ab = set()
    V_orbs91 = []
    orbit_sizes91 = []
    for a in range(len(D1_t)):
        for b in range(len(D2_t)):
            if (a == 0 and b == 0) or (a, b) in seen_ab:
                continue
            ja, jb = jm1[a], jm2[b]
            seen_ab.add((a, b))
            seen_ab.add((ja, jb))
            pairs_ab = [(a, b)] if (a, b) == (ja, jb) else [(a, b), (ja, jb)]
            sub_list = []
            tot_sz = 0
            for aa, bb in pairs_ab:
                M1, s1 = D1_t[aa]
                M2, s2 = D2_t[bb]
                Dt = [[cmr_mul(M1[i1][i2], M2[j1][j2]) for (i2, j2) in basis91] for (i1, j1) in basis91]
                v = [Dt[p_i][p_i] for p_i in diag_p]
                for a_i, b_i in off_p:
                    v.append(cmr_mul_real(cmr_add(Dt[a_i][b_i], Dt[b_i][a_i]), *invrt2))
                    v.append(cmr_mul_real(cmr_mul_i(cmr_sub(Dt[a_i][b_i], Dt[b_i][a_i])), *invrt2))
                sub_list.append((v, s1 * s2))
                tot_sz += s1 * s2
            V_orbs91.append(sub_list)
            orbit_sizes91.append(tot_sz)
    assert orbit_sizes91 == rec91["orbit_sizes"]
    verify_block0_primal_vectors(
        V_orbs91, orbit_sizes91, rec91["W_int"], rec91["S_tot"], rec91["G_num"], rec91["G_den"], r91, 91, "M=91"
    )

    print("\n--- Part B: All-Order Genuine Mixed-State Barriers rho_M^* in D(V_0(M)) (9/16 Residuals) ---")
    # B1: M = 85 (strict equiangular-vs-mixed separation!)
    rec85 = CERTS["part_b_aniso"]["85"]
    q1, q2, M = 5, 17, 85
    c1, D1 = aniso_cache[q1]
    c2, D2 = aniso_cache[q2]
    basis85 = [(i, j) for i in range(q1) for j in range(q2) if (c1[i] + c2[j]) % 3 == 0]
    r85 = len(basis85)
    x_int = rec85["x_int"]
    D_tot = rec85["D_tot"]
    assert len(x_int) == r85 == 29
    assert all(x > 0 for x in x_int)
    assert sum(x_int) == D_tot > 0
    orbit_list85 = (
        [(0, b, q2 + 1) for b in range(1, q2)]
        + [(a, 0, q1 + 1) for a in range(1, q1)]
        + [(a, b, (q1 + 1) * (q2 + 1)) for a in range(1, q1) for b in range(1, q2)]
    )
    assert sum(sz for _, _, sz in orbit_list85) == M * M - 1
    max_ov2_hi = 0
    for a, b, sz in orbit_list85:
        acc = CZ
        for idx, (i, j) in enumerate(basis85):
            d_ij = cmr_mul(D1[a][i][i], D2[b][j][j])
            acc = cmr_add(acc, (d_ij[0] * x_int[idx], d_ij[1] * x_int[idx], d_ij[2] * x_int[idx], d_ij[3] * x_int[idx]))
        tr_z = cmr_div_pos_real(acc, D_tot * SCALE, 0)
        r2m, r2e = mr_mul(tr_z[0], tr_z[1], tr_z[0], tr_z[1])
        i2m, i2e = mr_mul(tr_z[2], tr_z[3], tr_z[2], tr_z[3])
        hi = r2m + r2e + i2m + i2e
        if hi > max_ov2_hi:
            max_ov2_hi = hi
    assert M * M * max_ov2_hi < 3 * SCALE, f"M=85: mixed overlap >= sqrt(3)!"
    mu_ub = isqrt_exact(cdiv(M * M * max_ov2_hi * DISP_SCALE * DISP_SCALE, SCALE)) + 1
    assert mu_ub * mu_ub < 3 * DISP_SCALE * DISP_SCALE
    print(f"  [PASS] Part B Mixed  M=85  (r=29, K=84, diag rho^* > 0): mu_mixed(85)  <= {fmt_dec(mu_ub)} < sqrt(3)  [ALL t >= 1 BLOCKED; SEPARATES FROM L_{{2,eq}}]")

    # B2: 8 Split primes p in {7, 13, 19, 31, 37, 43, 67, 73}
    for p_str in ("7", "13", "19", "31", "37", "43", "67", "73"):
        rec = CERTS["part_b_split"][p_str]
        p = rec["p"]
        m, r, D_t_reps = build_split_prime_V0_orbits(p, pi_iv)
        x_int = rec["x_int"]
        a_int = rec["a_int"]
        b_int = rec["b_int"]
        D_tot = rec["D_tot"]
        assert len(x_int) == r
        assert all(x > 0 for x in x_int)
        assert sum(x_int) == D_tot > 0
        # Sylvester's criterion for strict PD of 2x2 Hermitian block [[x0, a+ib], [a-ib, x1]]
        assert x_int[0] * x_int[1] > a_int * a_int + b_int * b_int, f"p={p}: 2x2 block not strictly PD!"
        assert len(D_t_reps) * (p - 1) == p * p - 1
        max_ov2_hi = 0
        for Dt in D_t_reps:
            acc = CZ
            for idx in range(r):
                d_ii = Dt[idx][idx]
                xi = x_int[idx]
                acc = cmr_add(acc, (d_ii[0] * xi, d_ii[1] * xi, d_ii[2] * xi, d_ii[3] * xi))
            # (a + ib) * Dt[1][0] + (a - ib) * Dt[0][1]
            # = a * (Dt[0][1] + Dt[1][0]) + b * i * (Dt[1][0] - Dt[0][1])
            s01 = cmr_add(Dt[0][1], Dt[1][0])
            d10 = cmr_mul_i(cmr_sub(Dt[1][0], Dt[0][1]))
            aa = abs(a_int)
            bb = abs(b_int)
            acc = cmr_add(acc, (s01[0] * a_int, s01[1] * aa, s01[2] * a_int, s01[3] * aa))
            acc = cmr_add(acc, (d10[0] * b_int, d10[1] * bb, d10[2] * b_int, d10[3] * bb))
            tr_z = cmr_div_pos_real(acc, D_tot * SCALE, 0)
            r2m, r2e = mr_mul(tr_z[0], tr_z[1], tr_z[0], tr_z[1])
            i2m, i2e = mr_mul(tr_z[2], tr_z[3], tr_z[2], tr_z[3])
            hi = r2m + r2e + i2m + i2e
            if hi > max_ov2_hi:
                max_ov2_hi = hi
        assert p * p * max_ov2_hi < 3 * SCALE, f"p={p}: mixed overlap >= sqrt(3)!"
        mu_ub = isqrt_exact(cdiv(p * p * max_ov2_hi * DISP_SCALE * DISP_SCALE, SCALE)) + 1
        assert mu_ub * mu_ub < 3 * DISP_SCALE * DISP_SCALE
        tag = "  [ALL t >= 1 BLOCKED; SEPARATES FROM L_{2,eq}]" if p in (67, 73) else "  [ALL t >= 1 BLOCKED]"
        print(f"  [PASS] Part B Mixed  p={p:3d} (r={r:2d}, K={len(D_t_reps):3d}, 2x2+diag rho^* > 0): mu_mixed({p:2d}) <= {fmt_dec(mu_ub)} < sqrt(3){tag}")

    print("\nALL 16/16 NON-TRIVIAL RESIDUALS OF L_17 VERIFIED UNCONDITIONALLY (7 PRIMAL > sqrt(3) + 9 MIXED-STATE ALL-ORDER BARRIERS < sqrt(3)).")


if __name__ == "__main__":
    main()
