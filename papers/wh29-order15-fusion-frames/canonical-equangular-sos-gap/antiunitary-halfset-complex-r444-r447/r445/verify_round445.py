#!/usr/bin/env python3
"""
Standalone Unconditional Verifier for Round 445 (vexpaer/justsomepaper):
Complete Anti-Unitary Dichotomy on V_0(19)^{C_3} for the Two Zauner-Commuting Involutions M_0 and -M_0.

Verification standards:
- Pure Python 3 standard library only (zero external libraries).
- Pure exact integer arithmetic in Z[zeta_19] and outward-rounded integer intervals (S = 10^40).
- Zero floating-point literals, zero TrueDiv (/) operators.
"""
import hashlib
import json
import math
import sys
from itertools import combinations_with_replacement

PAYLOAD_JSON = '{\n  "round": 445,\n  "dimension_p": 19,\n  "F_Z": [\n    [\n      0,\n      18\n    ],\n    [\n      1,\n      18\n    ]\n  ],\n  "F_C3": [\n    [\n      2,\n      5\n    ],\n    [\n      14,\n      7\n    ]\n  ],\n  "F_M0_unit": [\n    [\n      5,\n      10\n    ],\n    [\n      10,\n      5\n    ]\n  ],\n  "M0": [\n    [\n      5,\n      9\n    ],\n    [\n      10,\n      14\n    ]\n  ],\n  "F_negM0_unit": [\n    [\n      14,\n      9\n    ],\n    [\n      9,\n      14\n    ]\n  ],\n  "negM0": [\n    [\n      14,\n      10\n    ],\n    [\n      9,\n      5\n    ]\n  ],\n  "F_conj": [\n    [\n      3,\n      4\n    ],\n    [\n      7,\n      16\n    ]\n  ],\n  "alpha_C3_re_int": "0",\n  "alpha_C3_im_int": "10000000000000000000000000000000000000000",\n  "cyclotomic_witness_rho1": [\n    {\n      "rep": [\n        0,\n        1\n      ],\n      "sign": -1,\n      "zeta_exp": 12\n    },\n    {\n      "rep": [\n        0,\n        2\n      ],\n      "sign": -1,\n      "zeta_exp": 9\n    },\n    {\n      "rep": [\n        0,\n        3\n      ],\n      "sign": -1,\n      "zeta_exp": 6\n    },\n    {\n      "rep": [\n        0,\n        4\n      ],\n      "sign": -1,\n      "zeta_exp": 2\n    },\n    {\n      "rep": [\n        0,\n        5\n      ],\n      "sign": -1,\n      "zeta_exp": 15\n    },\n    {\n      "rep": [\n        0,\n        6\n      ],\n      "sign": -1,\n      "zeta_exp": 14\n    },\n    {\n      "rep": [\n        0,\n        7\n      ],\n      "sign": -1,\n      "zeta_exp": 18\n    },\n    {\n      "rep": [\n        0,\n        8\n      ],\n      "sign": -1,\n      "zeta_exp": 11\n    },\n    {\n      "rep": [\n        0,\n        9\n      ],\n      "sign": -1,\n      "zeta_exp": 3\n    },\n    {\n      "rep": [\n        1,\n        8\n      ],\n      "sign": -1,\n      "zeta_exp": 0\n    },\n    {\n      "rep": [\n        1,\n        12\n      ],\n      "sign": 1,\n      "zeta_exp": 0\n    }\n  ],\n  "cyclotomic_witness_rho2": [\n    {\n      "rep": [\n        0,\n        1\n      ],\n      "sign": -1,\n      "zeta_exp": 7\n    },\n    {\n      "rep": [\n        0,\n        2\n      ],\n      "sign": -1,\n      "zeta_exp": 10\n    },\n    {\n      "rep": [\n        0,\n        3\n      ],\n      "sign": -1,\n      "zeta_exp": 13\n    },\n    {\n      "rep": [\n        0,\n        4\n      ],\n      "sign": -1,\n      "zeta_exp": 17\n    },\n    {\n      "rep": [\n        0,\n        5\n      ],\n      "sign": -1,\n      "zeta_exp": 4\n    },\n    {\n      "rep": [\n        0,\n        6\n      ],\n      "sign": -1,\n      "zeta_exp": 5\n    },\n    {\n      "rep": [\n        0,\n        7\n      ],\n      "sign": -1,\n      "zeta_exp": 1\n    },\n    {\n      "rep": [\n        0,\n        8\n      ],\n      "sign": -1,\n      "zeta_exp": 8\n    },\n    {\n      "rep": [\n        0,\n        9\n      ],\n      "sign": -1,\n      "zeta_exp": 16\n    },\n    {\n      "rep": [\n        1,\n        8\n      ],\n      "sign": 1,\n      "zeta_exp": 0\n    },\n    {\n      "rep": [\n        1,\n        12\n      ],\n      "sign": 1,\n      "zeta_exp": 0\n    }\n  ],\n  "uniqueness_cert": {\n    "S_basis_str": "10000000000000000000000000000000000000000",\n    "S_cert_str": "1000000000000",\n    "selected_orbits": [\n      [\n        0,\n        1\n      ],\n      [\n        0,\n        2\n      ],\n      [\n        0,\n        3\n      ],\n      [\n        1,\n        8\n      ]\n    ],\n    "B1_re_int": [\n      [\n        "0",\n        "2613443592349375695741732578867038780032",\n        "0"\n      ],\n      [\n        "2496050450782626791529562703038118161108",\n        "-274198420551135048736320867566213245507",\n        "1280742724636489971934194378945620682805"\n      ],\n      [\n        "1068936423073532497903720474359392053753",\n        "3003003211867604034200617317289908230541",\n        "-486343188425502068355668846539314052422"\n      ],\n      [\n        "-1455225493955828953552791249137819224480",\n        "1454557638455559516189606324677417277566",\n        "-1752053517759758243382237753129844333068"\n      ],\n      [\n        "-2157422652635530395231824391717009380435",\n        "-186193183290110059148794865500933542697",\n        "2776188889197757127610045068112540114504"\n      ],\n      [\n        "426811005795108571994121764544303312864",\n        "-1181584944670559078910011449295924365163",\n        "1297397603960694437471228655793065540571"\n      ],\n      [\n        "-492751386129718135718738170343093452172",\n        "-450928809298312805668679612537507235833",\n        "477921281075417101019759850794596442485"\n      ],\n      [\n        "-1982988799117849551089477981094688096551",\n        "-2795385608520582248974226586293241077905",\n        "512819493071376706801347632706864855899"\n      ],\n      [\n        "-2338495476756310800614204621501581779977",\n        "83538540700016177825813301124092063787",\n        "2447538280093004204958511143953614360421"\n      ],\n      [\n        "-1014483166333244537746919320707639495518",\n        "-959530220867168334648869851331117494804",\n        "-2044792248640695738892841319604702411457"\n      ],\n      [\n        "1014483166333244537746919320707639495518",\n        "-959530220867168334648869851331117494804",\n        "-2044792248640695738892841319604702411457"\n      ],\n      [\n        "2338495476756310800614204621501581779977",\n        "83538540700016177825813301124092063787",\n        "2447538280093004204958511143953614360421"\n      ],\n      [\n        "1982988799117849551089477981094688096551",\n        "-2795385608520582248974226586293241077905",\n        "512819493071376706801347632706864855899"\n      ],\n      [\n        "492751386129718135718738170343093452172",\n        "-450928809298312805668679612537507235833",\n        "477921281075417101019759850794596442485"\n      ],\n      [\n        "-426811005795108571994121764544303312864",\n        "-1181584944670559078910011449295924365163",\n        "1297397603960694437471228655793065540571"\n      ],\n      [\n        "2157422652635530395231824391717009380435",\n        "-186193183290110059148794865500933542697",\n        "2776188889197757127610045068112540114504"\n      ],\n      [\n        "1455225493955828953552791249137819224480",\n        "1454557638455559516189606324677417277566",\n        "-1752053517759758243382237753129844333068"\n      ],\n      [\n        "-1068936423073532497903720474359392053753",\n        "3003003211867604034200617317289908230541",\n        "-486343188425502068355668846539314052422"\n      ],\n      [\n        "-2496050450782626791529562703038118161108",\n        "-274198420551135048736320867566213245507",\n        "1280742724636489971934194378945620682805"\n      ]\n    ],\n    "B1_im_int": [\n      [\n        "0",\n        "0",\n        "-2069063483975081249008907017120249239818"\n      ],\n      [\n        "-2114046893691494717623835785403776374203",\n        "3309082826525153253001630508011298424431",\n        "106125367855011419546851439993853744580"\n      ],\n      [\n        "2186544401962243093268006443737780173492",\n        "1030932304807778159161722880784050049638",\n        "1416669310002880199268774597386358377512"\n      ],\n      [\n        "60188571646450429263422228306202756373",\n        "-1580070799055130580231013818159171944554",\n        "-1612878884138830734830323465102860736678"\n      ],\n      [\n        "3620622372718114265794437364337257462697",\n        "-735260253059274195725447750041103014860",\n        "-703026505980180745862231468520914578259"\n      ],\n      [\n        "1433632896931288494888236132721252446273",\n        "-639441794932853700327409259878830734506",\n        "-2397380790932798357995630524852790179351"\n      ],\n      [\n        "-351817727497981736636868026392676126508",\n        "75246709655165224013816187820519302207",\n        "2864025220521636176848255662147494347385"\n      ],\n      [\n        "-247179296035085367233352348747675665847",\n        "2175735952189772604192309217873562363677",\n        "658870498167652339136915405866948275003"\n      ],\n      [\n        "490330938694507956197101209293559804484",\n        "-127865255378315596346925832318176174014",\n        "1599056566394435993587044440124200347118"\n      ],\n      [\n        "395852559878360539539912544823160991936",\n        "2187508566095123051023839750223606238638",\n        "-896929039902265665195202578482164977400"\n      ],\n      [\n        "-395852559878360539539912544823160991936",\n        "2187508566095123051023839750223606238638",\n        "-896929039902265665195202578482164977400"\n      ],\n      [\n        "-490330938694507956197101209293559804484",\n        "-127865255378315596346925832318176174014",\n        "1599056566394435993587044440124200347118"\n      ],\n      [\n        "247179296035085367233352348747675665847",\n        "2175735952189772604192309217873562363677",\n        "658870498167652339136915405866948275003"\n      ],\n      [\n        "351817727497981736636868026392676126508",\n        "75246709655165224013816187820519302207",\n        "2864025220521636176848255662147494347385"\n      ],\n      [\n        "-1433632896931288494888236132721252446273",\n        "-639441794932853700327409259878830734506",\n        "-2397380790932798357995630524852790179351"\n      ],\n      [\n        "-3620622372718114265794437364337257462697",\n        "-735260253059274195725447750041103014860",\n        "-703026505980180745862231468520914578259"\n      ],\n      [\n        "-60188571646450429263422228306202756373",\n        "-1580070799055130580231013818159171944554",\n        "-1612878884138830734830323465102860736678"\n      ],\n      [\n        "-2186544401962243093268006443737780173492",\n        "1030932304807778159161722880784050049638",\n        "1416669310002880199268774597386358377512"\n      ],\n      [\n        "2114046893691494717623835785403776374203",\n        "3309082826525153253001630508011298424431",\n        "106125367855011419546851439993853744580"\n      ]\n    ],\n    "x_sol_int": [\n      "788596668179",\n      "-54906397952",\n      "612454555376"\n    ],\n    "p1_int": [\n      "224582707914",\n      "0",\n      "0",\n      "194544416759",\n      "40448873842",\n      "-370276276164"\n    ],\n    "p2_int": [\n      "-198448201343",\n      "0",\n      "0",\n      "842577126868",\n      "-4612561322",\n      "321824745582"\n    ],\n    "lam_int": [\n      "-4143340072549",\n      "-916618035062",\n      "-408589820681",\n      "-82172906004"\n    ],\n    "jac_pair": [\n      2,\n      3\n    ]\n  }\n}'

P = 19
INV2 = 10  # 2 * 10 = 20 = 1 mod 19
S = 10 ** 40


# ==============================================================================
# PART A: Exact Integer Arithmetic in Z[zeta_19] (mod Phi_19)
# ==============================================================================
def cyc_zero():
    return (0,) * 18


def cyc_one():
    return (1,) + (0,) * 17


def cyc_zeta(k):
    k = k % 19
    if k < 18:
        v = [0] * 18
        v[k] = 1
        return tuple(v)
    return (-1,) * 18


def cyc_add(a, b):
    return tuple(x + y for x, y in zip(a, b))


def cyc_scale(c, a):
    return tuple(c * x for x in a)


def cyc_conj(a):
    out = cyc_zero()
    for k, c in enumerate(a):
        if c:
            out = cyc_add(out, cyc_scale(c, cyc_zeta((-k) % 19)))
    return out


def cyc_mul(a, b):
    tmp = [0] * 19
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            if bj == 0:
                continue
            tmp[(i + j) % 19] += ai * bj
    c18 = tmp[18]
    return tuple(tmp[i] - c18 for i in range(18))


def mat_mul_cyc(A, B):
    n = len(A)
    C = [[cyc_zero() for _ in range(n)] for _ in range(n)]
    for i in range(n):
        for k in range(n):
            aik = A[i][k]
            if aik == cyc_zero():
                continue
            for j in range(n):
                bkj = B[k][j]
                if bkj == cyc_zero():
                    continue
                C[i][j] = cyc_add(C[i][j], cyc_mul(aik, bkj))
    return C


def mat_dag_cyc(A):
    n = len(A)
    return [[cyc_conj(A[j][i]) for j in range(n)] for i in range(n)]


def mat_conj_cyc(A):
    n = len(A)
    return [[cyc_conj(A[i][j]) for j in range(n)] for i in range(n)]


def D_exact(a, b):
    a = a % P
    b = b % P
    M = [[cyc_zero() for _ in range(P)] for _ in range(P)]
    for k in range(P):
        j = (k + a) % P
        exp = (INV2 * a * b + b * k) % P
        M[j][k] = cyc_zeta(exp)
    return M


def metaplectic_W_exact(F):
    a = F[0][0] % P
    b = F[0][1] % P
    d = F[1][1] % P
    inv_b = pow(b, -1, P)
    return [
        [cyc_zeta((INV2 * inv_b * (a * k * k - 2 * j * k + d * j * j)) % P) for k in range(P)]
        for j in range(P)
    ]


# ==============================================================================
# PART B: Outward-Rounded Pure-Integer Interval Arithmetic (Scale S = 10^40)
# ==============================================================================
def fdiv(a, b):
    return a // b


def cdiv(a, b):
    return -((-a) // b)


def iv_const(n):
    v = n * S
    return (v, v)


def iv_rat(num, den):
    return (fdiv(num * S, den), cdiv(num * S, den))


def iv_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def iv_sub(x, y):
    return (x[0] - y[1], x[1] - y[0])


def iv_neg(x):
    return (-x[1], -x[0])


def iv_mul(x, y):
    p1 = x[0] * y[0]
    p2 = x[0] * y[1]
    p3 = x[1] * y[0]
    p4 = x[1] * y[1]
    return (fdiv(min(p1, p2, p3, p4), S), cdiv(max(p1, p2, p3, p4), S))


def iv_div(x, y):
    assert y[0] > 0
    lo = fdiv(x[0] * S, y[1]) if x[0] >= 0 else fdiv(x[0] * S, y[0])
    hi = cdiv(x[1] * S, y[0]) if x[1] >= 0 else cdiv(x[1] * S, y[1])
    return (lo, hi)


def iv_sqrt_pos(x):
    assert x[0] >= 0
    lo = math.isqrt(x[0] * S)
    hi_sq = x[1] * S
    hi = math.isqrt(hi_sq)
    if hi * hi < hi_sq:
        hi += 1
    return (lo, hi)


def iv_abs_ub(x):
    return max(abs(x[0]), abs(x[1]))


def iv_pi():
    S_hi = 10 ** 50
    def atan_inv(m):
        lo = 0
        hi = 0
        pow_m = m
        m2 = m * m
        k = 0
        while True:
            denom = (2 * k + 1) * pow_m
            t_lo = fdiv(S_hi, denom)
            t_hi = cdiv(S_hi, denom)
            if k % 2 == 0:
                lo += t_lo
                hi += t_hi
            else:
                lo -= t_hi
                hi -= t_lo
            if t_lo == 0:
                lo -= 2
                hi += 2
                break
            pow_m *= m2
            k += 1
        return (lo, hi)

    a5 = atan_inv(5)
    a239 = atan_inv(239)
    pi_lo_hi = 16 * a5[0] - 4 * a239[1]
    pi_hi_hi = 16 * a5[1] - 4 * a239[0]
    ratio = 10 ** 10
    return (fdiv(pi_lo_hi, ratio), cdiv(pi_hi_hi, ratio))


def iv_cos_sin_angle(theta):
    assert iv_abs_ub(theta) <= 7 * S
    cos_iv = iv_const(1)
    sin_iv = theta
    pow_iv = theta
    fact = 1
    for n in range(2, 82):
        pow_iv = iv_mul(pow_iv, theta)
        fact *= n
        term = (fdiv(pow_iv[0], fact), cdiv(pow_iv[1], fact))
        if n % 2 == 0:
            if (n // 2) % 2 == 1:
                cos_iv = iv_sub(cos_iv, term)
            else:
                cos_iv = iv_add(cos_iv, term)
        else:
            if ((n - 1) // 2) % 2 == 1:
                sin_iv = iv_sub(sin_iv, term)
            else:
                sin_iv = iv_add(sin_iv, term)
    return (cos_iv[0] - 2, cos_iv[1] + 2), (sin_iv[0] - 2, sin_iv[1] + 2)


def iv_roots_of_unity():
    pi_iv = iv_pi()
    two_pi = (2 * pi_iv[0], 2 * pi_iv[1])
    cos_list = []
    sin_list = []
    for k in range(P):
        if k == 0:
            cos_list.append(iv_const(1))
            sin_list.append(iv_const(0))
        else:
            th = (fdiv(two_pi[0] * k, P), cdiv(two_pi[1] * k, P))
            c, s = iv_cos_sin_angle(th)
            cos_list.append(c)
            sin_list.append(s)
    return cos_list, sin_list


def civ_add(a, b):
    return (iv_add(a[0], b[0]), iv_add(a[1], b[1]))


def civ_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))


def civ_conj(a):
    return (a[0], iv_neg(a[1]))


def civ_mul(a, b):
    re = iv_sub(iv_mul(a[0], b[0]), iv_mul(a[1], b[1]))
    im = iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0]))
    return (re, im)


def civ_scale_real(r_iv, a):
    return (iv_mul(r_iv, a[0]), iv_mul(r_iv, a[1]))


def format_iv_dec(val_int, scale_int, digits=10):
    # Pure integer floor-rounded decimal string for lower bounds
    neg = val_int < 0
    v = -val_int if neg else val_int
    mult = 10 ** digits
    scaled = (v * mult) // scale_int
    whole = scaled // mult
    frac = scaled % mult
    sgn = "-" if neg else ""
    return f"{sgn}{whole}.{frac:0{digits}d}"


def format_iv_dec_up(val_int, scale_int, digits=10):
    # Pure integer ceiling-rounded decimal string for upper bounds (val_int >= 0)
    assert val_int >= 0
    mult = 10 ** digits
    scaled = cdiv(val_int * mult, scale_int)
    whole = scaled // mult
    frac = scaled % mult
    return f"{whole}.{frac:0{digits}d}"


# ==============================================================================
# MAIN VERIFICATION
# ==============================================================================
def main():
    payload = json.loads(PAYLOAD_JSON)
    assert payload["round"] == 445
    assert payload["dimension_p"] == 19

    F_Z = payload["F_Z"]
    F_C3 = payload["F_C3"]
    F_M0_unit = payload["F_M0_unit"]
    M0 = payload["M0"]
    F_negM0_unit = payload["F_negM0_unit"]
    negM0 = payload["negM0"]
    F_conj = payload["F_conj"]

    def mat2_mul(A, B):
        return [
            [(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % P, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % P],
            [(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % P, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % P],
        ]

    def det2(A):
        return (A[0][0] * A[1][1] - A[0][1] * A[1][0]) % P

    K_diag = [[1, 0], [0, P - 1]]
    I2 = [[1, 0], [0, 1]]

    # --- CHECK 1: Exact SL_2(F_19) / ESL_2(F_19) Group Structure ---
    assert det2(F_Z) == 1 and mat2_mul(mat2_mul(F_Z, F_Z), F_Z) == I2
    assert det2(F_C3) == 1
    F_C3_3 = mat2_mul(mat2_mul(F_C3, F_C3), F_C3)
    F_Z_2 = mat2_mul(F_Z, F_Z)
    assert F_C3_3 == F_Z_2  # F_C3^3 = F_Z^{-1}
    assert det2(F_M0_unit) == 1 and mat2_mul(F_M0_unit, K_diag) == M0
    assert det2(M0) == P - 1 and mat2_mul(M0, M0) == I2
    assert mat2_mul(M0, F_C3) == mat2_mul(F_C3, M0)
    assert det2(F_negM0_unit) == 1 and mat2_mul(F_negM0_unit, K_diag) == negM0
    assert det2(negM0) == P - 1 and mat2_mul(negM0, negM0) == I2
    assert mat2_mul(negM0, F_C3) == mat2_mul(F_C3, negM0)
    assert det2(F_conj) == 1
    F_conj_inv = [[F_conj[1][1] % P, (-F_conj[0][1]) % P], [(-F_conj[1][0]) % P, F_conj[0][0] % P]]
    assert mat2_mul(F_conj, F_conj_inv) == I2
    F_C3_inv = [[F_C3[1][1] % P, (-F_C3[0][1]) % P], [(-F_C3[1][0]) % P, F_C3[0][0] % P]]
    assert mat2_mul(mat2_mul(F_conj, F_C3), F_conj_inv) == F_C3_inv
    assert mat2_mul(mat2_mul(F_conj, M0), F_conj_inv) == negM0
    print("[PASS 1] Exact SL_2(F_19) / ESL_2(F_19) group structure (F_C3^3 = F_Z^-1, F_conj: M0 <-> -M0, F_C3 -> F_C3^-1) verified.")

    # --- CHECK 2: Exact Metaplectic WH Generator Covariance in Z[zeta_19] ---
    squares = {(x * x) % P for x in range(1, P)}
    g19 = cyc_zero()
    for t in range(1, P):
        g19 = cyc_add(g19, cyc_scale(1 if t in squares else -1, cyc_zeta(t)))
    assert cyc_mul(g19, g19) == (-P,) + (0,) * 17

    WZ = metaplectic_W_exact(F_Z)
    WZ_dag = mat_dag_cyc(WZ)
    WC3 = metaplectic_W_exact(F_C3)
    WC3_dag = mat_dag_cyc(WC3)
    WM0 = metaplectic_W_exact(F_M0_unit)
    WM0_dag = mat_dag_cyc(WM0)
    WnegM0 = metaplectic_W_exact(F_negM0_unit)
    WnegM0_dag = mat_dag_cyc(WnegM0)
    Wconj = metaplectic_W_exact(F_conj)
    Wconj_dag = mat_dag_cyc(Wconj)

    # U_Z = WZ / g19: WZ^3 == -19*g19*I, Tr(WZ) == g19
    WZ2 = mat_mul_cyc(WZ, WZ)
    WZ3 = mat_mul_cyc(WZ2, WZ)
    for i in range(P):
        for j in range(P):
            assert WZ3[i][j] == (cyc_scale(-P, g19) if i == j else cyc_zero())
    tr_WZ = cyc_zero()
    for i in range(P):
        tr_WZ = cyc_add(tr_WZ, WZ[i][i])
    assert tr_WZ == g19

    # U_C3 = -WC3 / g19 => U_C3^3 = -WC3^3 / (-19*g19) = WC3^3 / (19*g19).
    # Verify U_C3^3 == U_Z^2 = WZ^2 / (-19) <=> WC3^3 == -g19 * WZ^2!
    WC3_3 = mat_mul_cyc(mat_mul_cyc(WC3, WC3), WC3)
    for i in range(P):
        for j in range(P):
            assert WC3_3[i][j] == cyc_mul(cyc_scale(-1, g19), WZ2[i][j])

    # Exact WH generator covariance for U_Z, U_C3, A_M0, A_-M0, U_Fconj on (1,0) and (0,1)
    for v in ((1, 0), (0, 1)):
        Dv = D_exact(v[0], v[1])
        Dv_conj = mat_conj_cyc(Dv)
        for Wmat, Wdag, Fmat, anti in (
            (WZ, WZ_dag, F_Z, False),
            (WC3, WC3_dag, F_C3, False),
            (WM0, WM0_dag, M0, True),
            (WnegM0, WnegM0_dag, negM0, True),
            (Wconj, Wconj_dag, F_conj, False),
        ):
            target_v = (
                (Fmat[0][0] * v[0] + Fmat[0][1] * v[1]) % P,
                (Fmat[1][0] * v[0] + Fmat[1][1] * v[1]) % P,
            )
            lhs = mat_mul_cyc(mat_mul_cyc(Wmat, Dv_conj if anti else Dv), Wdag)
            rhs = D_exact(target_v[0], target_v[1])
            assert all(lhs[i][j] == cyc_scale(P, rhs[i][j]) for i in range(P) for j in range(P))

    # Verify A_M0^2 = I (WM0 conj(WM0) = 19*I) and A_M0 U_C3 = U_C3 A_M0:
    # Since U_C3 = -WC3 / g19 and conj(g19) = -g19, conj(U_C3) = +conj(WC3) / g19!
    # So U_M0 conj(U_C3) = U_C3 U_M0 <=> WM0 conj(WC3) == -WC3 WM0!
    sq_M0 = mat_mul_cyc(WM0, mat_conj_cyc(WM0))
    assert all(sq_M0[i][j] == (cyc_scale(P, cyc_one()) if i == j else cyc_zero()) for i in range(P) for j in range(P))
    comm_lhs = mat_mul_cyc(WM0, mat_conj_cyc(WC3))
    comm_rhs = mat_mul_cyc(WC3, WM0)
    assert all(comm_lhs[i][j] == cyc_scale(-1, comm_rhs[i][j]) for i in range(P) for j in range(P))
    print("[PASS 2] Exact WH generator covariance and metaplectic relations (U_C3^3 = U_Z^2, A_M0 U_C3 = U_C3 A_M0) verified in Z[zeta_19]^{19x19}.")

    # --- CHECK 3: Two Exact Cyclotomic Witnesses rho_1 (|c|=1) and rho_2 (|c|=1/3) in Z[zeta_19] ---
    def verify_cyclotomic_witness(label, reps_list, denom_c, expected_tr_R2, check_cubic=False):
        c_map = {}
        for entry in reps_list:
            a0, b0 = entry["rep"]
            s0, m0 = entry["sign"], entry["zeta_exp"]
            stack = [((a0, b0), s0, m0)]
            while stack:
                (u, v), s, m = stack.pop()
                if (u, v) in c_map:
                    assert c_map[(u, v)] == (s, m)
                    continue
                c_map[(u, v)] = (s, m)
                nu, nv = (2 * u + 5 * v) % P, (14 * u + 7 * v) % P
                if (nu, nv) not in c_map:
                    stack.append(((nu, nv), s, m))
                nu, nv = (-u) % P, (-v) % P
                if (nu, nv) not in c_map:
                    stack.append(((nu, nv), s, (-m) % P))
                nu, nv = (5 * u + 9 * v) % P, (10 * u + 14 * v) % P
                if (nu, nv) not in c_map:
                    stack.append(((nu, nv), s, (-m) % P))
        assert len(c_map) == P * P - 1

        R = [[cyc_zero() for _ in range(P)] for _ in range(P)]
        for i in range(P):
            R[i][i] = (denom_c,) + (0,) * 17
        for (a, b), (s, m) in c_map.items():
            na, nb = (-a) % P, (-b) % P
            for k in range(P):
                j = (k + na) % P
                exp = (INV2 * na * nb + nb * k) % P
                R[j][k] = cyc_add(R[j][k], cyc_scale(s, cyc_zeta((m + exp) % P)))

        # Hermitian, Trace, U_Z R = R, C3-inv, M0-inv
        assert all(R[i][j] == cyc_conj(R[j][i]) for i in range(P) for j in range(P))
        tr_R = cyc_zero()
        for i in range(P):
            tr_R = cyc_add(tr_R, R[i][i])
        assert tr_R == (P * denom_c,) + (0,) * 17
        lhs_Z = mat_mul_cyc(WZ, R)
        assert all(lhs_Z[i][j] == cyc_mul(g19, R[i][j]) for i in range(P) for j in range(P))
        lhs_C3 = mat_mul_cyc(mat_mul_cyc(WC3, R), WC3_dag)
        assert all(lhs_C3[i][j] == cyc_scale(P, R[i][j]) for i in range(P) for j in range(P))
        lhs_M0 = mat_mul_cyc(mat_mul_cyc(WM0, mat_conj_cyc(R)), WM0_dag)
        assert all(lhs_M0[i][j] == cyc_scale(P, R[i][j]) for i in range(P) for j in range(P))

        # All 360 overlaps
        for (a, b), (s, m) in c_map.items():
            s_tr = cyc_zero()
            for j in range(P):
                k = (j + a) % P
                exp = (INV2 * a * b + b * j) % P
                s_tr = cyc_add(s_tr, cyc_mul(R[j][k], cyc_zeta(exp)))
            assert s_tr == cyc_scale(P * s, cyc_zeta(m))

        R2 = mat_mul_cyc(R, R)
        tr_R2 = cyc_zero()
        for i in range(P):
            tr_R2 = cyc_add(tr_R2, R2[i][i])
        assert tr_R2 == (expected_tr_R2,) + (0,) * 17

        if check_cubic:
            R3 = mat_mul_cyc(R2, R)
            for i in range(P):
                for j in range(P):
                    val = cyc_add(cyc_add(R3[i][j], cyc_scale(-P, R2[i][j])), cyc_scale(-9 * P * P, R[i][j]))
                    assert val == cyc_zero()

        # Conjugate by U_Fconj into E(V_0(19)^{C_3})^{-M_0} and verify directly
        R_neg_scaled = mat_mul_cyc(mat_mul_cyc(Wconj, R), Wconj_dag)
        R_neg = [[tuple(c // P for c in R_neg_scaled[i][j]) for j in range(P)] for i in range(P)]
        assert all(cyc_scale(P, R_neg[i][j]) == R_neg_scaled[i][j] for i in range(P) for j in range(P))
        lhs_Zn = mat_mul_cyc(WZ, R_neg)
        assert all(lhs_Zn[i][j] == cyc_mul(g19, R_neg[i][j]) for i in range(P) for j in range(P))
        lhs_C3n = mat_mul_cyc(mat_mul_cyc(WC3, R_neg), WC3_dag)
        assert all(lhs_C3n[i][j] == cyc_scale(P, R_neg[i][j]) for i in range(P) for j in range(P))
        lhs_nM0 = mat_mul_cyc(mat_mul_cyc(WnegM0, mat_conj_cyc(R_neg)), WnegM0_dag)
        assert all(lhs_nM0[i][j] == cyc_scale(P, R_neg[i][j]) for i in range(P) for j in range(P))
        for a in range(P):
            for b in range(P):
                if (a, b) == (0, 0):
                    continue
                s_tr = cyc_zero()
                for j in range(P):
                    k = (j + a) % P
                    exp = (INV2 * a * b + b * j) % P
                    s_tr = cyc_add(s_tr, cyc_mul(R_neg[j][k], cyc_zeta(exp)))
                assert cyc_mul(s_tr, cyc_conj(s_tr)) == (P * P,) + (0,) * 17
        print(f"[PASS 3-{label}] Exact cyclotomic witness and F_conj-conjugate verified in Z[zeta_19] (all 360 overlaps exact).")

    verify_cyclotomic_witness("rho1", payload["cyclotomic_witness_rho1"], 1, 6859, check_cubic=True)
    verify_cyclotomic_witness("rho2", payload["cyclotomic_witness_rho2"], 3, 7011, check_cubic=False)

    # --- CHECK 4: Polar-Factor Exact Basis Enclosure for E_1^{M_0} (dim 3) ---
    uc = payload["uniqueness_cert"]
    assert int(uc["S_basis_str"]) == S
    S_cert = int(uc["S_cert_str"])

    cos_u, sin_u = iv_roots_of_unity()
    rt19 = iv_sqrt_pos(iv_const(P))
    inv_rt19 = iv_div(iv_const(1), rt19)

    # U_C3 = (i / sqrt(19)) * W_C3: i * (c + i s) = (-s) + i c
    inv5 = pow(5, -1, P)
    UC3_iv = []
    for j in range(P):
        row = []
        for k in range(P):
            e = (INV2 * inv5 * (2 * k * k - 2 * j * k + 7 * j * j)) % P
            z_rot = (iv_neg(sin_u[e]), cos_u[e])
            row.append(civ_scale_real(inv_rt19, z_rot))
        UC3_iv.append(row)

    # U_M0 = (1 / sqrt(19)) * W_M0 for F_M0_unit = [[5, 10], [10, 5]]
    inv10 = pow(10, -1, P)
    UM0_iv = []
    for j in range(P):
        row = []
        for k in range(P):
            e = (INV2 * inv10 * (5 * k * k - 2 * j * k + 5 * j * j)) % P
            row.append(civ_scale_real(inv_rt19, (cos_u[e], sin_u[e])))
        UM0_iv.append(row)

    B1_re = [[int(x) for x in row] for row in uc["B1_re_int"]]
    B1_im = [[int(x) for x in row] for row in uc["B1_im_int"]]
    B1_tilde = [[((B1_re[i][j], B1_re[i][j]), (B1_im[i][j], B1_im[i][j])) for j in range(3)] for i in range(P)]

    # 1) eps1 = ||B1_tilde^dag B1_tilde - I_3||_F
    eps1_ub = 0
    for a in range(3):
        for b in range(3):
            acc = (iv_const(0), iv_const(0))
            for i in range(P):
                acc = civ_add(acc, civ_mul(civ_conj(B1_tilde[i][a]), B1_tilde[i][b]))
            if a == b:
                acc = civ_sub(acc, (iv_const(1), iv_const(0)))
            eps1_ub += iv_abs_ub(acc[0]) + iv_abs_ub(acc[1])

    # 2) eps2 = ||U_C3 B1_tilde - B1_tilde||_F
    eps2_ub = 0
    for i in range(P):
        for j in range(3):
            acc = (iv_const(0), iv_const(0))
            for k in range(P):
                acc = civ_add(acc, civ_mul(UC3_iv[i][k], B1_tilde[k][j]))
            diff = civ_sub(acc, B1_tilde[i][j])
            eps2_ub += iv_abs_ub(diff[0]) + iv_abs_ub(diff[1])

    # 3) eps3 = ||U_M0 conj(B1_tilde) - B1_tilde||_F
    eps3_ub = 0
    for i in range(P):
        for j in range(3):
            acc = (iv_const(0), iv_const(0))
            for k in range(P):
                acc = civ_add(acc, civ_mul(UM0_iv[i][k], civ_conj(B1_tilde[k][j])))
            diff = civ_sub(acc, B1_tilde[i][j])
            eps3_ub += iv_abs_ub(diff[0]) + iv_abs_ub(diff[1])

    # 4) eps4 = parity check ||U_P B1_tilde - B1_tilde diag(-1,1,1)||_F
    par_signs = (-1, 1, 1)
    eps4_ub = 0
    for i in range(P):
        ni = (-i) % P
        for j in range(3):
            tgt = (iv_neg(B1_tilde[i][j][0]), iv_neg(B1_tilde[i][j][1])) if par_signs[j] == -1 else B1_tilde[i][j]
            diff = civ_sub(B1_tilde[ni][j], tgt)
            eps4_ub += iv_abs_ub(diff[0]) + iv_abs_ub(diff[1])

    # Since P_1 = (1/9) sum_{k=0}^8 U_C3^k, ||(I - P_1) v|| <= (1/9) sum_{k=1}^8 k ||(I - U_C3) v|| = 4 ||(I - U_C3) v||!
    # Including parity projector P_par (orthogonal, commuting with P_1 and A_M0):
    # ||Pi_total B1_tilde - B1_tilde||_F <= 4*eps2 + ceil(eps3/2) + ceil(eps4/2) = delta_Pi
    delta_Pi = 4 * eps2_ub + cdiv(eps3_ub, 2) + cdiv(eps4_ub, 2)
    delta_G = eps1_ub + 3 * delta_Pi
    Delta_B = delta_Pi + delta_G
    assert Delta_B < 10 ** 10
    print(f"[PASS 4] Exact parity-split polar-factor basis enclosure for E_1^{{M_0}} certified: ||B_exact - B_tilde||_F <= {Delta_B} * 10^-40.")

    B1_ex = [
        [((B1_re[i][j] - Delta_B, B1_re[i][j] + Delta_B), (B1_im[i][j] - Delta_B, B1_im[i][j] + Delta_B)) for j in range(3)]
        for i in range(P)
    ]

    # --- CHECK 5: 2-Square Degree-4 SOS Global Localization + Local 3x3 Interval Jacobian Injectivity ---
    mon2 = list(combinations_with_replacement(range(3), 2))
    mon4 = list(combinations_with_replacement(range(3), 4))
    mon2_idx = {m: i for i, m in enumerate(mon2)}
    mon4_idx = {m: i for i, m in enumerate(mon4)}
    n2, n4 = len(mon2), len(mon4)

    def quad_v_iv(A):
        v = [iv_const(0)] * n2
        for i in range(3):
            for j in range(i, 3):
                v[mon2_idx[(i, j)]] = A[i][j] if i == j else (2 * A[i][j][0], 2 * A[i][j][1])
        return v

    def mul_q_iv(v1, v2):
        out = [iv_const(0)] * n4
        for i1, m1 in enumerate(mon2):
            for i2, m2 in enumerate(mon2):
                idx = mon4_idx[tuple(sorted(m1 + m2))]
                out[idx] = iv_add(out[idx], iv_mul(v1[i1], v2[i2]))
        return out

    I3_iv = [[iv_const(1 if i == j else 0) for j in range(3)] for i in range(3)]
    n2v = quad_v_iv(I3_iv)
    n4v = mul_q_iv(n2v, n2v)
    inv20_iv = iv_rat(1, P + 1)
    half_iv = iv_rat(1, 2)

    selected_orbits = uc["selected_orbits"]
    assert len(selected_orbits) == 4
    Ar_list, Ai_list, G_iv = [], [], []
    for a, b in selected_orbits:
        DB = [[None for _ in range(3)] for _ in range(P)]
        for k in range(P):
            j = (k + a) % P
            e = (INV2 * a * b + b * k) % P
            z_iv = (cos_u[e], sin_u[e])
            for col in range(3):
                DB[j][col] = civ_mul(z_iv, B1_ex[k][col])
        Mk = [[(iv_const(0), iv_const(0)) for _ in range(3)] for _ in range(3)]
        for r in range(3):
            for c in range(3):
                acc = (iv_const(0), iv_const(0))
                for i in range(P):
                    acc = civ_add(acc, civ_mul(civ_conj(B1_ex[i][r]), DB[i][c]))
                Mk[r][c] = acc
        Ar = [[iv_mul(half_iv, iv_add(Mk[r][c][0], Mk[c][r][0])) for c in range(3)] for r in range(3)]
        Ai = [[iv_mul(half_iv, iv_add(Mk[r][c][1], Mk[c][r][1])) for c in range(3)] for r in range(3)]
        Ar_list.append(Ar)
        Ai_list.append(Ai)
        vr, vi = quad_v_iv(Ar), quad_v_iv(Ai)
        g_r = mul_q_iv(vr, vr)
        g_i = mul_q_iv(vi, vi)
        G_iv.append([iv_sub(iv_add(g_r[idx], g_i[idx]), iv_mul(inv20_iv, n4v[idx])) for idx in range(n4)])

    # Load exact rational x_sol, p1, p2, lam
    x_sol = [iv_rat(int(v), S_cert) for v in uc["x_sol_int"]]
    p1_iv = [iv_rat(int(v), S_cert) for v in uc["p1_int"]]
    p2_iv = [iv_rat(int(v), S_cert) for v in uc["p2_int"]]
    lam_iv = [iv_rat(int(v), S_cert) for v in uc["lam_int"]]

    a0, b0, c0 = x_sol
    a0_sq = iv_mul(a0, a0)
    one_minus_a0_sq = iv_sub(iv_const(1), a0_sq)
    q1_M = [
        [iv_const(0), iv_const(0), iv_const(0)],
        [iv_const(0), iv_mul(c0, c0), iv_neg(iv_mul(b0, c0))],
        [iv_const(0), iv_neg(iv_mul(b0, c0)), iv_mul(b0, b0)],
    ]
    q2_M = [
        [one_minus_a0_sq, iv_const(0), iv_const(0)],
        [iv_const(0), iv_neg(a0_sq), iv_const(0)],
        [iv_const(0), iv_const(0), iv_neg(a0_sq)],
    ]
    f_iv = [iv_add(x, y) for x, y in zip(mul_q_iv(quad_v_iv(q1_M), n2v), mul_q_iv(quad_v_iv(q2_M), quad_v_iv(q2_M)))]

    # Residual r(x) = p1(x)^2 + p2(x)^2 + sum lam_k g_k(x) - f(x)
    p1_sq = mul_q_iv(p1_iv, p1_iv)
    p2_sq = mul_q_iv(p2_iv, p2_iv)
    res_iv = [iv_sub(iv_add(p1_sq[idx], p2_sq[idx]), f_iv[idx]) for idx in range(n4)]
    for k in range(4):
        for idx in range(n4):
            res_iv[idx] = iv_add(res_iv[idx], iv_mul(lam_iv[k], G_iv[k][idx]))

    r_l1_ub = sum(iv_abs_ub(res_iv[idx]) for idx in range(n4))
    assert r_l1_ub < 5 * (10 ** 31)  # < 5 * 10^-9
    print(f"[PASS 5A] 2-square degree-4 SOS identity certified across all 15 quartic monomials (||r||_1 <= {format_iv_dec_up(r_l1_ub, S, 12)}).")

    # Step 5B: Certify localization radius R_box = 2 * 10^{-4} from ||r||_1:
    # For any unit vector x with g_k(x) = 0, q1(x)^2 + q2(x)^2 <= r_l1_ub.
    # Verify explicitly that sqrt(r_l1_ub) / a0 < 2*10^{-4} and (sqrt(r_l1_ub) + r_l1_ub/r_perp^2)/r_perp < 2*10^{-4}.
    eps_sqrt_ub = iv_sqrt_pos((0, r_l1_ub))[1]
    r_perp_sq = iv_add(iv_mul(b0, b0), iv_mul(c0, c0))
    r_perp_lo = iv_sqrt_pos(r_perp_sq)[0]
    assert a0[0] > 7 * (S // 10) and r_perp_lo > 6 * (S // 10)
    # Tight upper bound on coordinate deviation in (x0, x1, x2) after choosing x0 >= 0 and u >= 0 (via +-1 and U_P):
    # |x0 - a0| <= eps_sqrt_ub / a0_lo
    # |v| <= eps_sqrt_ub / r_perp_lo, |u - r_perp| <= (eps_sqrt_ub + r_l1_ub/r_perp_sq_lo) / r_perp_lo
    # |x1 - b0|, |x2 - c0| <= |u - r_perp| + |v|
    # Account explicitly for rational-center normalization defect eta = ||x_sol||_2^2 - 1
    x_sol_norm2 = iv_add(iv_mul(a0, a0), r_perp_sq)
    eta_ub = iv_abs_ub(iv_sub(x_sol_norm2, iv_const(1)))
    dx0_ub = cdiv(eps_sqrt_ub * S, a0[0])
    dv_ub = cdiv(eps_sqrt_ub * S, r_perp_lo)
    du_ub = cdiv((eps_sqrt_ub + cdiv(r_l1_ub * S, r_perp_sq[0]) + eta_ub) * S, r_perp_lo)
    d_coord_ub = max(dx0_ub, du_ub + dv_ub)
    R_box = 2 * (10 ** 36)  # 2 * 10^{-4}
    assert d_coord_ub < R_box
    print(f"[PASS 5B] Global localization certified: every rank-1 WH-SIC in E_1^{{M_0}} lies (mod +-1, U_P) in B_inf(x_sol, R_box) with max coord dev <= {format_iv_dec_up(d_coord_ub, S, 10)} < 0.0002.")

    # Step 5C: Certify 3x3 interval Jacobian injectivity of F(x) = (g_{k1}(x), g_{k2}(x), ||x||^2 - 1) on B_inf(x_sol, R_box)!
    box = [(x_sol[i][0] - R_box, x_sol[i][1] + R_box) for i in range(3)]

    def grad_gk_on_box(k_idx, bx):
        Ar, Ai = Ar_list[k_idx], Ai_list[k_idx]
        # Ar*x, Ai*x, qr = x^T Ar x, qi = x^T Ai x, n2 = x^T x
        Arx = [iv_const(0)] * 3
        Aix = [iv_const(0)] * 3
        for r in range(3):
            acc_r, acc_i = iv_const(0), iv_const(0)
            for c in range(3):
                acc_r = iv_add(acc_r, iv_mul(Ar[r][c], bx[c]))
                acc_i = iv_add(acc_i, iv_mul(Ai[r][c], bx[c]))
            Arx[r], Aix[r] = acc_r, acc_i
        qr, qi, n2 = iv_const(0), iv_const(0), iv_const(0)
        for r in range(3):
            qr = iv_add(qr, iv_mul(bx[r], Arx[r]))
            qi = iv_add(qi, iv_mul(bx[r], Aix[r]))
            n2 = iv_add(n2, iv_mul(bx[r], bx[r]))
        four = iv_const(4)
        four_20 = iv_rat(4, P + 1)
        out = []
        for r in range(3):
            t1 = iv_mul(four, iv_mul(qr, Arx[r]))
            t2 = iv_mul(four, iv_mul(qi, Aix[r]))
            t3 = iv_mul(four_20, iv_mul(n2, bx[r]))
            out.append(iv_sub(iv_add(t1, t2), t3))
        return out

    k1, k2 = uc["jac_pair"]
    J = [
        grad_gk_on_box(k1, box),
        grad_gk_on_box(k2, box),
        [(2 * box[c][0], 2 * box[c][1]) for c in range(3)],
    ]
    # 3x3 determinant of J
    def det3_iv(M):
        c00 = iv_sub(iv_mul(M[1][1], M[2][2]), iv_mul(M[1][2], M[2][1]))
        c01 = iv_sub(iv_mul(M[1][0], M[2][2]), iv_mul(M[1][2], M[2][0]))
        c02 = iv_sub(iv_mul(M[1][0], M[2][1]), iv_mul(M[1][1], M[2][0]))
        return iv_add(iv_sub(iv_mul(M[0][0], c00), iv_mul(M[0][1], c01)), iv_mul(M[0][2], c02))

    detJ = det3_iv(J)
    assert detJ[0] > 0 or detJ[1] < 0, f"0 in det(J): {detJ}"
    det_min_abs = detJ[0] if detJ[0] > 0 else -detJ[1]
    assert det_min_abs > 10 ** 37  # > 0.001
    print(f"[PASS 5C] 3x3 interval Jacobian strictly nonsingular on ENTIRE box B_inf(x_sol, 0.0002): |det J| >= {format_iv_dec(det_min_abs, S, 10)} > 0 => AT MOST ONE rank-1 WH-SIC parity pair in V_0(19)^{{C_3, M_0}} and V_0(19)^{{C_3, -M_0}}!")

    summary = {
        "round": 445,
        "status": "ALL_CHECKS_PASSED",
        "delta_B_scaled_1e40": str(Delta_B),
        "sos_res_l1_ub_dec": format_iv_dec_up(r_l1_ub, S, 12),
        "coord_dev_ub_dec": format_iv_dec_up(d_coord_ub, S, 10),
        "detJ_min_abs_dec": format_iv_dec(det_min_abs, S, 10),
    }
    digest = hashlib.sha256(json.dumps(summary, sort_keys=True).encode("utf-8")).hexdigest()
    print(f"[CERTIFIED] R445_SHA256={digest}")
    print(json.dumps(summary, sort_keys=True))


if __name__ == "__main__":
    main()
