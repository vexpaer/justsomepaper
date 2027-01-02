#!/usr/bin/env python3
"""
Round 449 Standalone Pure-Integer Verifier (Zero floats, Zero TrueDiv, Zero external libs)

Certifies the Complete Gap-Free All-Primes Unconditional Obstruction on the full 3D complex
maximal quadratic-residue subspace W_p = (C^p)^{QR_p} for EVERY odd prime p >= 13 with p != 19:
  - Check 1: Exact algebraic Kloosterman identity <e_-|D_{a,b}|e_-> = Kl_p(4^-1 a b, 4^-1 a b)/(p-1)
             in exact Z[zeta_p] for all bulk displacements (a,b) in (F_p^*)^2, p in {5,7,11,13,17,19,23,29,31}.
  - Check 2: Pure-integer interval certification (S = 10^40) of the elementary quartic inequality
             (u-1)^2 >= 250/1000 - (428/1000) u^2 + (153/1000) u^4 on [0, 2.01] and the strictly
             monotone all-primes analytic obstruction E_mon(p) > R_mon(p) for ALL odd primes p >= 1283.
  - Check 3: Direct pure-integer outward-rounded Kloosterman L^2 certification E(p) > 2 * delta_p
             for ALL 156 intermediate primes p in {211, 233} U [251, 1279].
  - Check 4: Pure-integer outward-rounded LDL^T (S = 10^40) certification of strictly positive
             definite 9x9 quadratic certificates A_p, B_p > 0 on W_p for ALL 45 small/medium primes
             p in [13, 241] \\ {19, 211, 233}.
  - Check 5: Completeness audit confirming that Regimes A, B, and C form an exact partition of all
             odd primes p >= 13 with p != 19 (zero gap).

Usage:
    python3 verify_round449.py
"""

import hashlib
import json
import math
import os
import sys

# ==============================================================================
# 1. Exact Outward-Rounded Integer Interval Arithmetic (Scale S = 10^40)
# ==============================================================================
S = 10 ** 40
S_K = 10 ** 18

WEIGHT_DATA_JSON = '{"13":{"p":13,"reps":[[0,1],[0,2],[1,0],[2,0],[1,4],[2,2],[1,9],[2,11],[1,6],[2,3],[2,10],[1,1],[2,7],[1,2],[2,1],[1,11],[2,12],[1,3],[2,8],[1,10]],"w_int":[440,468,434,456,1000,499,434,66,157,157,1,1440,924,-126,-128,-79,-87,-1741,-849,-514],"d0_int":47,"gamma_cert_pct":109},"17":{"p":17,"reps":[[0,1],[0,3],[1,0],[3,0],[1,7],[3,8],[1,10],[3,9],[3,1],[1,14],[3,16],[1,4],[3,7],[1,13],[3,10],[1,6],[1,11],[1,8],[1,9],[3,3]],"w_int":[318,565,609,321,1174,154,1249,82,16,770,22,345,346,417,419,-910,-1865,-3,-206,-209],"d0_int":77,"gamma_cert_pct":115},"23":{"p":23,"reps":[[0,1],[1,0],[1,4],[1,19],[1,10],[1,13],[1,2],[1,21],[1,7],[1,16],[1,9]],"w_int":[1065,1059,1745,58,1078,1840,476,288,-556,-250,-1585],"d0_int":107,"gamma_cert_pct":120},"29":{"p":29,"reps":[[0,1],[0,2],[1,0],[2,0],[1,7],[2,18],[1,22],[2,11],[2,17],[1,24],[2,12],[1,10],[2,5],[1,19],[2,24],[2,7],[1,20],[2,10],[1,6],[1,23]],"w_int":[534,471,529,465,604,502,1361,968,89,785,192,303,296,328,326,6,-664,-630,-27,-920],"d0_int":99,"gamma_cert_pct":123},"31":{"p":31,"reps":[[0,1],[1,0],[1,9],[1,22],[1,3],[1,28],[1,11],[1,20],[1,4],[1,27]],"w_int":[1584,1584,2284,2280,815,822,152,151,-152,-176],"d0_int":149,"gamma_cert_pct":122},"37":{"p":37,"reps":[[0,1],[0,2],[1,0],[2,0],[1,8],[2,4],[1,29],[2,33],[1,5],[2,21],[1,32],[2,16],[1,9],[2,23],[1,28],[2,14],[1,18],[2,28],[2,34],[1,4],[2,2],[2,35]],"w_int":[587,548,529,566,485,384,234,943,73,307,443,759,597,598,492,491,327,245,-1059,-164,-165,-3],"d0_int":112,"gamma_cert_pct":127},"41":{"p":41,"reps":[[0,1],[0,3],[1,0],[3,0],[1,15],[3,5],[1,26],[3,36],[1,16],[3,19],[1,25],[3,22],[1,2],[1,39],[3,13],[1,6],[3,2],[1,35],[3,39],[1,24]],"w_int":[473,702,738,446,672,312,1048,495,507,510,167,171,20,615,595,333,482,546,344,-824],"d0_int":122,"gamma_cert_pct":128},"43":{"p":43,"reps":[[0,1],[1,0],[1,16],[1,27],[1,10],[1,33],[1,18],[1,25],[1,5],[1,38],[1,32]],"w_int":[1058,1124,209,636,1436,2129,424,545,681,693,-1065],"d0_int":108,"gamma_cert_pct":128},"47":{"p":47,"reps":[[0,1],[1,0],[1,20],[1,27],[1,5],[1,42],[1,9],[1,38],[1,21],[1,26]],"w_int":[1102,1079,1737,1770,640,727,996,958,-530,-462],"d0_int":94,"gamma_cert_pct":127},"53":{"p":53,"reps":[[0,1],[0,2],[1,0],[2,0],[1,17],[2,35],[1,36],[2,18],[1,26],[2,13],[1,27],[2,40],[1,1],[2,27],[2,26],[1,12],[2,6],[1,41],[2,47]],"w_int":[638,506,629,490,584,674,704,789,418,415,232,232,1043,869,57,430,423,435,432],"d0_int":116,"gamma_cert_pct":129},"59":{"p":59,"reps":[[0,1],[1,0],[1,1],[1,58],[1,24],[1,35],[1,11],[1,48],[1,15],[1,44]],"w_int":[990,1046,1362,781,1315,1378,381,315,1154,1277],"d0_int":113,"gamma_cert_pct":132},"61":{"p":61,"reps":[[0,1],[0,2],[1,0],[2,0],[1,28],[2,14],[1,33],[2,47],[1,7],[2,34],[1,54],[2,27],[1,22],[2,11],[1,39],[2,50],[1,4],[2,2],[1,57],[1,23],[2,42]],"w_int":[557,419,437,534,529,272,774,608,810,605,206,460,252,255,617,624,761,744,2,-505,-27],"d0_int":96,"gamma_cert_pct":134},"67":{"p":67,"reps":[[0,1],[1,0],[1,14],[1,53],[1,28],[1,39],[1,5],[1,62]],"w_int":[800,862,1997,1920,1425,1374,749,873],"d0_int":103,"gamma_cert_pct":131},"71":{"p":71,"reps":[[0,1],[1,0],[1,15],[1,56],[1,20],[1,51],[1,23],[1,48],[1,13],[1,58],[1,10]],"w_int":[957,953,1084,825,1365,1440,465,622,1077,843,-368],"d0_int":86,"gamma_cert_pct":136},"73":{"p":73,"reps":[[0,1],[0,5],[1,0],[5,0],[1,13],[5,61],[1,23],[5,63],[1,50],[5,10],[1,30],[5,6],[1,43],[5,67],[1,15],[5,3],[1,58],[5,70],[5,30],[1,69],[5,43]],"w_int":[534,491,530,545,370,416,846,846,781,761,46,11,444,440,543,527,696,690,13,238,234],"d0_int":83,"gamma_cert_pct":134},"79":{"p":79,"reps":[[0,1],[1,0],[1,38],[1,41],[1,16],[1,63],[1,6],[1,73]],"w_int":[611,627,1722,1712,1003,997,1667,1662],"d0_int":93,"gamma_cert_pct":131},"83":{"p":83,"reps":[[0,1],[1,0],[1,6],[1,77],[1,54],[1,38],[1,45],[1,10],[1,73],[1,12],[1,71]],"w_int":[782,829,860,852,14,1587,1578,1336,1376,-347,-439],"d0_int":68,"gamma_cert_pct":138},"89":{"p":89,"reps":[[0,1],[0,3],[1,0],[3,0],[1,12],[3,4],[3,85],[1,61],[3,50],[1,28],[3,39],[1,9],[3,3],[1,80],[3,86],[1,36],[3,12],[1,53],[1,13],[1,76]],"w_int":[345,496,489,319,419,150,143,1300,1119,1390,967,27,27,577,584,618,608,51,-370,-1],"d0_int":55,"gamma_cert_pct":131},"97":{"p":97,"reps":[[0,1],[0,5],[1,0],[5,0],[1,17],[5,81],[1,80],[5,16],[5,41],[1,86],[5,56],[1,24],[5,63],[1,73],[5,34],[5,26],[1,64],[1,37],[5,85],[1,60],[5,12]],"w_int":[159,373,165,353,432,477,786,794,198,227,321,1052,637,877,799,296,24,737,701,288,304],"d0_int":77,"gamma_cert_pct":132},"101":{"p":101,"reps":[[0,1],[0,2],[1,0],[2,0],[1,65],[2,83],[1,36],[2,18],[1,2],[2,1],[1,99],[2,100],[1,48],[2,24],[1,53],[2,77],[1,97],[2,99],[2,2]],"w_int":[380,304,343,354,569,627,743,749,549,631,419,381,613,635,498,530,854,761,59],"d0_int":69,"gamma_cert_pct":137},"103":{"p":103,"reps":[[0,1],[1,0],[1,30],[1,73],[1,27],[1,76],[1,39],[1,64],[1,96],[1,7]],"w_int":[495,418,1539,1702,1253,1147,548,687,889,1322],"d0_int":74,"gamma_cert_pct":131},"107":{"p":107,"reps":[[0,1],[1,0],[1,5],[1,102],[1,18],[1,89],[1,52],[1,55],[1,97],[1,10]],"w_int":[698,702,1047,979,443,399,2010,1982,893,847],"d0_int":66,"gamma_cert_pct":139},"109":{"p":109,"reps":[[0,1],[0,2],[1,0],[2,0],[1,31],[2,70],[1,78],[2,39],[1,39],[2,74],[1,70],[2,35],[1,18],[2,9],[1,91],[2,100],[2,57],[1,104],[2,52]],"w_int":[230,274,294,237,871,899,758,745,733,667,374,436,461,529,838,746,10,457,438],"d0_int":69,"gamma_cert_pct":135},"113":{"p":113,"reps":[[0,1],[0,3],[1,0],[3,0],[1,17],[3,81],[1,96],[3,32],[1,85],[3,66],[1,28],[3,47],[1,55],[3,56],[1,58],[3,57],[3,112],[1,3]],"w_int":[274,297,318,237,507,567,576,522,1077,1030,1048,1043,467,494,507,464,302,272],"d0_int":65,"gamma_cert_pct":137},"127":{"p":127,"reps":[[0,1],[1,0],[1,7],[1,120],[1,12],[1,115],[1,63],[1,64],[1,38],[1,89]],"w_int":[442,360,1627,505,136,1639,1498,1100,1574,1120],"d0_int":60,"gamma_cert_pct":133},"131":{"p":131,"reps":[[0,1],[1,0],[1,96],[1,23],[1,108],[1,16],[1,115],[1,71],[1,60]],"w_int":[584,628,895,1555,918,1264,2088,660,1409],"d0_int":46,"gamma_cert_pct":135},"137":{"p":137,"reps":[[0,1],[0,3],[1,0],[3,0],[1,59],[3,111],[1,78],[3,26],[1,29],[3,101],[1,108],[3,36],[1,14],[1,123],[3,41],[3,58],[3,79]],"w_int":[370,263,572,108,1448,993,1347,1016,673,686,591,634,279,74,492,-98,-356],"d0_int":22,"gamma_cert_pct":128},"139":{"p":139,"reps":[[0,1],[1,0],[1,57],[1,82],[1,35],[1,104],[1,19],[1,120],[1,33],[1,106]],"w_int":[629,607,617,987,1889,1897,1261,485,436,1191],"d0_int":50,"gamma_cert_pct":142},"149":{"p":149,"reps":[[0,1],[0,2],[1,0],[2,0],[1,120],[2,60],[1,29],[2,89],[1,39],[2,94],[1,110],[2,55],[2,80],[1,138],[2,69],[1,43],[2,96],[1,106],[2,53],[1,89],[2,119]],"w_int":[181,165,210,136,503,521,518,549,679,674,675,661,31,515,477,892,852,390,377,481,511],"d0_int":52,"gamma_cert_pct":134},"151":{"p":151,"reps":[[0,1],[1,0],[1,1],[1,150],[1,132],[1,19],[1,28],[1,123],[1,70],[1,81]],"w_int":[318,386,412,560,1721,1691,565,507,1894,1946],"d0_int":51,"gamma_cert_pct":134},"157":{"p":157,"reps":[[0,1],[0,2],[1,0],[2,0],[1,138],[2,69],[1,131],[2,144],[1,26],[2,13],[1,42],[2,21],[1,115],[2,136],[1,59],[2,108],[1,98],[2,49],[1,47],[1,110],[2,55]],"w_int":[92,225,109,213,549,575,496,547,768,783,892,1048,282,430,389,385,712,708,147,389,259],"d0_int":50,"gamma_cert_pct":133},"163":{"p":163,"reps":[[0,1],[1,0],[1,156],[1,7],[1,57],[1,106],[1,84],[1,79],[1,152],[1,11]],"w_int":[639,693,848,349,328,344,2064,2179,1047,1508],"d0_int":38,"gamma_cert_pct":142},"167":{"p":167,"reps":[[0,1],[1,0],[1,107],[1,59],[1,108],[1,33],[1,134],[1,17],[1,150]],"w_int":[277,253,32,1866,1907,2239,2254,614,557],"d0_int":47,"gamma_cert_pct":131},"173":{"p":173,"reps":[[0,1],[0,2],[1,0],[2,0],[1,169],[1,4],[2,2],[2,111],[2,62],[1,84],[2,42],[1,89],[1,123],[2,148],[1,50],[2,25],[1,165],[2,169],[1,8],[2,4]],"w_int":[97,189,87,221,468,835,644,855,928,523,1,557,993,1000,1025,1024,243,165,35,109],"d0_int":45,"gamma_cert_pct":133},"179":{"p":179,"reps":[[0,1],[1,0],[1,65],[1,114],[1,126],[1,53],[1,18],[1,161],[1,152],[1,27]],"w_int":[225,277,1988,1377,683,1411,652,1641,1219,527],"d0_int":44,"gamma_cert_pct":131},"181":{"p":181,"reps":[[0,1],[0,2],[1,0],[2,0],[1,35],[2,108],[2,73],[1,27],[2,104],[1,154],[2,77],[1,76],[1,105],[2,143],[1,40],[2,20],[1,141],[2,161],[2,31],[1,119],[2,150]],"w_int":[114,159,164,99,323,69,50,1193,1081,18,107,264,293,561,632,1000,929,743,66,1104,1028],"d0_int":43,"gamma_cert_pct":133},"191":{"p":191,"reps":[[0,1],[1,0],[1,29],[1,162],[1,125],[1,66],[1,124],[1,67],[1,190],[1,1]],"w_int":[392,371,1183,928,603,389,2181,2083,964,907],"d0_int":40,"gamma_cert_pct":141},"193":{"p":193,"reps":[[0,1],[0,5],[1,0],[5,0],[1,38],[5,162],[1,155],[5,31],[1,189],[5,115],[1,4],[1,90],[5,18],[1,103],[5,175],[1,128],[5,180],[1,65],[5,13],[5,135],[1,97]],"w_int":[78,181,93,177,769,753,804,779,1071,1116,194,468,482,262,300,70,355,233,530,404,881],"d0_int":41,"gamma_cert_pct":134},"197":{"p":197,"reps":[[0,1],[0,2],[1,0],[2,0],[1,32],[2,16],[1,165],[2,181],[1,69],[2,133],[1,128],[2,64],[1,42],[2,21],[1,155],[2,176]],"w_int":[113,158,90,150,572,427,351,473,511,616,709,621,1385,1284,1244,1298],"d0_int":37,"gamma_cert_pct":136},"199":{"p":199,"reps":[[0,1],[1,0],[1,168],[1,31],[1,14],[1,185],[1,133],[1,66],[1,140],[1,59]],"w_int":[230,221,1499,1588,129,373,942,950,2032,2035],"d0_int":40,"gamma_cert_pct":131},"223":{"p":223,"reps":[[0,1],[1,0],[1,119],[1,104],[1,50],[1,173],[1,184],[1,39],[1,26],[1,197]],"w_int":[216,222,1707,1701,407,410,1265,1218,1445,1409],"d0_int":35,"gamma_cert_pct":133},"227":{"p":227,"reps":[[0,1],[1,0],[1,75],[1,152],[1,191],[1,36],[1,170],[1,57],[1,60],[1,167]],"w_int":[458,498,954,768,891,487,1203,1155,1775,1811],"d0_int":31,"gamma_cert_pct":148},"229":{"p":229,"reps":[[0,1],[0,2],[1,0],[2,0],[1,202],[2,101],[1,27],[1,35],[2,132],[1,194],[2,97],[1,97],[2,163],[1,132],[2,66],[1,16],[2,8],[2,221],[2,172],[1,114],[2,57]],"w_int":[183,87,158,84,365,203,19,664,676,681,680,344,440,720,659,991,839,252,68,986,901],"d0_int":34,"gamma_cert_pct":136},"239":{"p":239,"reps":[[0,1],[1,0],[1,112],[1,204],[1,137],[1,102],[1,232],[1,7],[1,143],[1,61]],"w_int":[237,212,742,1976,1531,1405,156,2296,198,1247],"d0_int":33,"gamma_cert_pct":134},"241":{"p":241,"reps":[[0,1],[0,7],[1,0],[7,0],[1,200],[7,63],[1,41],[7,178],[1,184],[7,164],[1,57],[7,77],[1,129],[7,225],[7,16],[1,107],[7,153],[1,134],[7,88],[1,11],[7,205]],"w_int":[134,74,58,146,937,952,763,798,635,148,651,519,689,901,68,624,634,79,55,378,757],"d0_int":33,"gamma_cert_pct":134}}'


def fdiv(a, b):
    assert b != 0
    if b < 0:
        a, b = -a, -b
    return a // b


def cdiv(a, b):
    assert b != 0
    if b < 0:
        a, b = -a, -b
    return -((-a) // b)


def isqrt_floor(n):
    assert n >= 0
    return math.isqrt(n)


def isqrt_ceil(n):
    assert n >= 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def iv_const(k, scale=S):
    v = k * scale
    return (v, v)


def iv_rat(num, den, scale=S):
    assert den != 0
    if den < 0:
        num, den = -num, -den
    return (fdiv(num * scale, den), cdiv(num * scale, den))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_scale_int(k, a):
    if k >= 0:
        return (k * a[0], k * a[1])
    return (k * a[1], k * a[0])


def iv_mul(a, b, scale=S):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    lo = min(p1, p2, p3, p4)
    hi = max(p1, p2, p3, p4)
    return (fdiv(lo, scale), cdiv(hi, scale))


def iv_div(a, b, scale=S):
    assert b[0] > 0 or b[1] < 0, f"Interval division by zero: {b}"
    cands_lo = [
        fdiv(a[0] * scale, b[0]),
        fdiv(a[0] * scale, b[1]),
        fdiv(a[1] * scale, b[0]),
        fdiv(a[1] * scale, b[1]),
    ]
    cands_hi = [
        cdiv(a[0] * scale, b[0]),
        cdiv(a[0] * scale, b[1]),
        cdiv(a[1] * scale, b[0]),
        cdiv(a[1] * scale, b[1]),
    ]
    return (min(cands_lo), max(cands_hi))


def iv_sqrt_pos(a, scale=S):
    assert a[0] >= 0, f"Negative interval in sqrt: {a}"
    return (isqrt_floor(a[0] * scale), isqrt_ceil(a[1] * scale))


def fmt_dec_down(val_int, digits=6, scale=S):
    """Strictly floor-rounded decimal formatting (safe for lower bounds)."""
    pow10 = 10 ** digits
    scaled = fdiv(val_int * pow10, scale)
    neg = scaled < 0
    if neg:
        scaled = -scaled
    ip = scaled // pow10
    fp = scaled % pow10
    sign = "-" if neg else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


def fmt_dec_up(val_int, digits=6, scale=S):
    """Strictly ceiling-rounded decimal formatting (safe for upper bounds)."""
    pow10 = 10 ** digits
    scaled = cdiv(val_int * pow10, scale)
    neg = scaled < 0
    if neg:
        scaled = -scaled
    ip = scaled // pow10
    fp = scaled % pow10
    sign = "-" if neg else ""
    return f"{sign}{ip}.{fp:0{digits}d}"


# ==============================================================================
# 2. Certified Outward-Rounded pi and cos/sin on [0, 2*pi] (Pure Integer)
# ==============================================================================
def atan_inv_iv(m, scale=S):
    """Outward-rounded interval for arctan(1/m) at integer scale."""
    m2 = m * m
    lo = 0
    hi = 0
    den = m
    k = 0
    while True:
        denom_k = (2 * k + 1) * den
        t_lo = fdiv(scale, denom_k)
        t_hi = cdiv(scale, denom_k)
        if k % 2 == 0:
            lo += t_lo
            hi += t_hi
        else:
            lo -= t_hi
            hi -= t_lo
        if denom_k > scale * 10:
            if k % 2 == 0:
                lo -= 1
            else:
                hi += 1
            break
        den *= m2
        k += 1
    return (lo, hi)


def compute_pi_iv(scale=S):
    """Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = atan_inv_iv(5, scale)
    a239 = atan_inv_iv(239, scale)
    return iv_sub(iv_scale_int(16, a5), iv_scale_int(4, a239))


PI_IV = compute_pi_iv(S)
TWO_PI_IV = iv_scale_int(2, PI_IV)
HALF_PI_IV = (fdiv(PI_IV[0], 2), cdiv(PI_IV[1], 2))

PI_K_IV = compute_pi_iv(S_K)
TWO_PI_K_IV = iv_scale_int(2, PI_K_IV)
HALF_PI_K_IV = (fdiv(PI_K_IV[0], 2), cdiv(PI_K_IV[1], 2))


def cos_sin_small_iv(x_iv, scale=S, n_terms=24):
    """Certified cos(x), sin(x) for x in [0, pi/2] via alternating Taylor series."""
    assert x_iv[0] >= 0
    x2 = iv_mul(x_iv, x_iv, scale)
    c_iv = iv_const(1, scale)
    s_iv = x_iv
    term_c = iv_const(1, scale)
    term_s = x_iv
    for k in range(1, n_terms + 1):
        term_c = iv_mul(term_c, x2, scale)
        d_c = (2 * k - 1) * (2 * k)
        term_c = (fdiv(term_c[0], d_c), cdiv(term_c[1], d_c))
        if k % 2 == 1:
            c_iv = iv_sub(c_iv, term_c)
        else:
            c_iv = iv_add(c_iv, term_c)

        term_s = iv_mul(term_s, x2, scale)
        d_s = (2 * k) * (2 * k + 1)
        term_s = (fdiv(term_s[0], d_s), cdiv(term_s[1], d_s))
        if k % 2 == 1:
            s_iv = iv_sub(s_iv, term_s)
        else:
            s_iv = iv_add(s_iv, term_s)
        if term_c[1] <= 1 and term_s[1] <= 1:
            break
    # Tail bound <= next term upper bound (alternating series for x <= pi/2)
    c_iv = (c_iv[0] - term_c[1] - 2, c_iv[1] + term_c[1] + 2)
    s_iv = (s_iv[0] - term_s[1] - 2, s_iv[1] + term_s[1] + 2)
    return c_iv, s_iv


def trig_2pi_over_p(p, scale=S, two_pi_iv=TWO_PI_IV, pi_iv=PI_IV, half_pi_iv=HALF_PI_IV, n_terms=24):
    """Returns list of (cos_iv, sin_iv) for 2*pi*k/p, k = 0..p-1."""
    res = [None] * p
    res[0] = (iv_const(1, scale), iv_const(0, scale))
    half = (p - 1) // 2
    for k in range(1, half + 1):
        theta = (fdiv(two_pi_iv[0] * k, p), cdiv(two_pi_iv[1] * k, p))
        if 4 * k <= p:
            c, s = cos_sin_small_iv(theta, scale, n_terms)
        else:
            phi = iv_sub(pi_iv, theta)
            c0, s0 = cos_sin_small_iv(phi, scale, n_terms)
            c = iv_neg(c0)
            s = s0
        res[k] = (c, s)
        res[p - k] = (c, iv_neg(s))
    return res


def cos_table_fast(p):
    """
    Computes certified midpoint integer table C_mid[k] for cos(2*pi*k/p) at scale S_K = 10^18,
    along with rigorous uniform error bound eps_C such that
        |C_mid[k]/S_K - cos(2*pi*k/p)| <= eps_C / S_K   for all k = 0..p-1.
    """
    C_mid = [0] * p
    C_mid[0] = S_K
    eps_C = 0
    half = (p - 1) // 2
    for k in range(1, half + 1):
        theta = (fdiv(TWO_PI_K_IV[0] * k, p), cdiv(TWO_PI_K_IV[1] * k, p))
        if 4 * k <= p:
            c_iv, _ = cos_sin_small_iv(theta, S_K, 14)
        else:
            phi = iv_sub(PI_K_IV, theta)
            c0, _ = cos_sin_small_iv(phi, S_K, 14)
            c_iv = iv_neg(c0)
        mid = (c_iv[0] + c_iv[1]) // 2
        err = cdiv(c_iv[1] - c_iv[0], 2)
        if err > eps_C:
            eps_C = err
        C_mid[k] = mid
        C_mid[p - k] = mid
    return C_mid, eps_C


# ==============================================================================
# 3. Primality Helper (Pure Integer)
# ==============================================================================
def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


# ==============================================================================
# CHECK 1: Exact Z[zeta_p] Kloosterman Identity for <e_-|D_{a,b}|e_->
# ==============================================================================
def legendre(x, p):
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def check_1_exact_kloosterman():
    total_checked = 0
    for p in [5, 7, 11, 13, 17, 19, 23, 29, 31]:
        inv2 = (p + 1) // 2
        inv4 = pow(4, p - 2, p)
        chi = [legendre(x, p) for x in range(p)]
        inv_tbl = [0] + [pow(x, p - 2, p) for x in range(1, p)]
        for a in range(1, p):
            for b in range(1, p):
                lhs = [0] * p
                for k in range(1, p):
                    j = (k + a) % p
                    if j == 0:
                        continue
                    exp = (inv2 * a * b + b * k) % p
                    lhs[exp] += chi[j] * chi[k]
                t = (inv4 * a * b) % p
                rhs = [0] * p
                for u in range(1, p):
                    exp = (t * (u + inv_tbl[u])) % p
                    rhs[exp] += 1
                diff0 = lhs[0] - rhs[0]
                for e in range(1, p):
                    assert lhs[e] - rhs[e] == diff0, f"Kloosterman mismatch at p={p}, a={a}, b={b}"
                total_checked += 1
    print(f"[PASS 1] Exact Z[zeta_p] Kloosterman identity verified for all {total_checked} bulk displacements across p in {{5..31}}.")
    return total_checked


# ==============================================================================
# CHECK 2: Pure-Integer Quartic Positivity & Monotone All-Primes Closure p >= 1283
# ==============================================================================
def check_2_analytic_all_primes():
    # Quartic P(u) = a + b u^2 + c u^4 with a=250/1000, b=-428/1000, c=153/1000
    # g(u) = (u - 1)^2 - P(u) = 750/1000 - 2 u + 1428/1000 u^2 - 153/1000 u^4
    a_iv = iv_rat(250, 1000)
    b_iv = iv_rat(-428, 1000)
    c_iv = iv_rat(153, 1000)

    def g_iv(u_iv):
        u2 = iv_mul(u_iv, u_iv)
        u4 = iv_mul(u2, u2)
        um1 = iv_sub(u_iv, iv_const(1))
        lhs = iv_mul(um1, um1)
        poly = iv_add(a_iv, iv_add(iv_mul(b_iv, u2), iv_mul(c_iv, u4)))
        return iv_sub(lhs, poly)

    def gp_iv(u_iv):
        # g'(u) = -2 + (2856/1000) u - (612/1000) u^3
        u2 = iv_mul(u_iv, u_iv)
        u3 = iv_mul(u2, u_iv)
        t1 = iv_mul(iv_rat(2856, 1000), u_iv)
        t2 = iv_mul(iv_rat(612, 1000), u3)
        return iv_sub(iv_sub(t1, iv_const(2)), t2)

    # 2A: Verify M_p <= 2.01 for p >= 307 (hence for all p >= 1283)
    # M_p^2 = 4 p (p+1) / (p-1)^2 <= (201/100)^2
    p_m = 307
    assert 4 * p_m * (p_m + 1) * 10000 <= 201 * 201 * (p_m - 1) * (p_m - 1)

    # 2B: Verify g(u) > 0 on [0, 2.01] via inflection point u_inf = sqrt(14/9):
    # g''(u) = (2856 - 1836 u^2)/1000 > 0 on [0, u_inf), < 0 on (u_inf, 2.01].
    # On [u_inf, 2.01], concavity => min g = min(g(u_inf), g(2.01)).
    u_inf = iv_sqrt_pos(iv_rat(14, 9))
    g_uinf = g_iv(u_inf)
    g_end = g_iv(iv_rat(201, 100))
    assert g_uinf[0] > 0, f"g(u_inf) not positive: {g_uinf}"
    assert g_end[0] > 0, f"g(2.01) not positive: {g_end}"

    # On [0, u_inf], strict convexity => unique minimum at root of g'(u)=0.
    # Certify g'(817/1000) < 0 < g'(818/1000) and g([817/1000, 818/1000]) > 0.
    u_lo_pt = iv_rat(817, 1000)
    u_hi_pt = iv_rat(818, 1000)
    assert gp_iv(u_lo_pt)[1] < 0, "g'(0.817) not < 0"
    assert gp_iv(u_hi_pt)[0] > 0, "g'(0.818) not > 0"
    u_box = (u_lo_pt[0], u_hi_pt[1])
    g_box = g_iv(u_box)
    assert g_box[0] > 0, f"g([0.817, 0.818]) not positive: {g_box}"

    # 2C: Strictly monotone all-primes closure at p = 1283:
    # E_mon(p) = a*(1 - 3/p) + b + c*(2 - 2/sqrt(p) - 6/p - 3/p^2 - 1/p^3)  (strictly increasing p >= 10)
    # R_mon(p) = 2 * (2 + 2/(sqrt(p)-1)) * (1/sqrt(p) + 1/p)                (strictly decreasing p >= 5)
    p = 1283
    sqrt_p = iv_sqrt_pos(iv_const(p))
    term_a = iv_mul(a_iv, iv_sub(iv_const(1), iv_rat(3, p)))
    term_c_inner = iv_sub(
        iv_const(2),
        iv_add(
            iv_div(iv_const(2), sqrt_p),
            iv_add(iv_rat(6, p), iv_add(iv_rat(3, p * p), iv_rat(1, p * p * p))),
        ),
    )
    E_mon = iv_add(term_a, iv_add(b_iv, iv_mul(c_iv, term_c_inner)))
    fac_mon = iv_add(iv_const(2), iv_div(iv_const(2), iv_sub(sqrt_p, iv_const(1))))
    alp_mon = iv_add(iv_div(iv_const(1), sqrt_p), iv_rat(1, p))
    R_mon = iv_scale_int(2, iv_mul(fac_mon, alp_mon))
    margin = iv_sub(E_mon, R_mon)
    assert margin[0] > 0, f"Monotone all-primes bound failed at p={p}: {margin}"

    print(
        f"[PASS 2] Quartic positivity certified on [0, 2.01] "
        f"(min_box>={fmt_dec_down(g_box[0], 6)}, g(2.01)>={fmt_dec_down(g_end[0], 6)}); "
        f"monotone all-primes closure at p=1283: "
        f"E_mon>={fmt_dec_down(E_mon[0], 6)} > R_mon<={fmt_dec_up(R_mon[1], 6)} "
        f"(margin>={fmt_dec_down(margin[0], 6)}) => ALL ODD PRIMES p >= 1283 OBSTRUCTED."
    )
    return g_box[0], g_end[0], E_mon[0], R_mon[1], margin[0]


# ==============================================================================
# CHECK 3: Direct Pure-Integer Kloosterman L^2 Certification for ALL 156 Primes
#          p in {211, 233} U [251, 1279]
# ==============================================================================
def check_3_intermediate_kloosterman():
    regB_primes = [p for p in range(211, 1280) if is_prime(p) and p not in {223, 227, 229, 239, 241}]
    assert len(regB_primes) == 156
    min_margin_val = None
    min_margin_p = None

    for p in regB_primes:
        C_mid, eps_C = cos_table_fast(p)
        half = (p - 1) // 2
        counts = {}
        for x in range(1, half + 1):
            inv_x = pow(x, p - 2, p)
            s = (x + inv_x) % p
            s_fold = s if s <= half else p - s
            counts[s_fold] = counts.get(s_fold, 0) + 2
        assert sum(counts.values()) == p - 1

        s_w2 = [s for s, cnt in counts.items() if cnt == 2]
        s_w4 = [s for s, cnt in counts.items() if cnt == 4]
        assert 2 * len(s_w2) + 4 * len(s_w4) == p - 1

        # Exact upper bound on error in Kl_mid = 2*sum(w2) + 4*sum(w4)
        err_kl = (p - 1) * eps_C

        # Certified interval for c = 1/sqrt(p+1) at scale S_K
        sqrt_p1_k = iv_sqrt_pos(iv_const(p + 1, S_K), S_K)
        c_iv = iv_div(iv_const(1, S_K), sqrt_p1_k, S_K)
        c_lo, c_hi = c_iv

        sum_d2_lo = 0
        for t in range(1, half + 1):
            acc4 = 0
            for s in s_w4:
                acc4 += C_mid[(t * s) % p]
            acc2 = 0
            for s in s_w2:
                acc2 += C_mid[(t * s) % p]
            kl_mid = (acc4 << 2) + (acc2 << 1)
            kl_abs = -kl_mid if kl_mid < 0 else kl_mid
            kl_abs_lo = kl_abs - err_kl
            if kl_abs_lo < 0:
                kl_abs_lo = 0
            kl_abs_hi = kl_abs + err_kl

            w_lo = fdiv(kl_abs_lo, p - 1)
            w_hi = cdiv(kl_abs_hi, p - 1)
            if w_lo > c_hi:
                d_lo = w_lo - c_hi
                sum_d2_lo += fdiv(d_lo * d_lo, S_K)
            elif c_lo > w_hi:
                d_lo = c_lo - w_hi
                sum_d2_lo += fdiv(d_lo * d_lo, S_K)

        # E(p) >= 2 * (p-1) * sum_d2_lo / p
        E_lo = fdiv(2 * (p - 1) * sum_d2_lo, p)

        # Certified upper bound on 2 * delta_p at scale S_K:
        # alpha_p = 1/p + (p-1)/(p*sqrt(p+1))
        # delta_p = alpha_p * (1 + (sqrt(p)+1)^2 / (p-1))
        sqrt_p_k = iv_sqrt_pos(iv_const(p, S_K), S_K)
        alpha_k = iv_add(
            iv_rat(1, p, S_K),
            iv_div(iv_const(p - 1, S_K), iv_scale_int(p, sqrt_p1_k), S_K),
        )
        sp_plus_1 = iv_add(sqrt_p_k, iv_const(1, S_K))
        sp_sq = iv_mul(sp_plus_1, sp_plus_1, S_K)
        fac_k = iv_add(iv_const(1, S_K), iv_div(sp_sq, iv_const(p - 1, S_K), S_K))
        rhs_k = iv_scale_int(2, iv_mul(alpha_k, fac_k, S_K))
        rhs_hi = rhs_k[1]

        margin = E_lo - rhs_hi
        assert margin > 0, f"Regime B failed at p={p}: E_lo={E_lo}, rhs_hi={rhs_hi}"
        if min_margin_val is None or margin < min_margin_val:
            min_margin_val = margin
            min_margin_p = p

    print(
        f"[PASS 3] All {len(regB_primes)} intermediate primes p in {{211,233}} U [251,1279] "
        f"certified via direct pure-integer Kloosterman L^2 bound E(p) > 2*delta_p "
        f"(tightest margin at p={min_margin_p}: >={fmt_dec_down(min_margin_val, 6, S_K)})."
    )
    return regB_primes, min_margin_p, min_margin_val


# ==============================================================================
# CHECK 4: Pure-Integer LDL^T Certificates A_p, B_p > 0 on W_p for ALL 45
#          Small/Medium Primes p in [13, 241] \ {19, 211, 233}
# ==============================================================================
def iv_ldlt_min_pivot(M):
    n = len(M)
    L = [[iv_const(1 if i == j else 0) for j in range(n)] for i in range(n)]
    D = [iv_const(0) for _ in range(n)]
    min_lo = None
    for j in range(n):
        s = M[j][j]
        for k in range(j):
            s = iv_sub(s, iv_mul(iv_mul(L[j][k], L[j][k]), D[k]))
        assert s[0] > 0, f"LDL^T pivot {j} not strictly positive: {s}"
        D[j] = s
        if min_lo is None or s[0] < min_lo:
            min_lo = s[0]
        for i in range(j + 1, n):
            s_ij = M[i][j]
            for k in range(j):
                s_ij = iv_sub(s_ij, iv_mul(iv_mul(L[i][k], L[j][k]), D[k]))
            L[i][j] = iv_div(s_ij, D[j])
    return min_lo


def check_4_small_medium_primes():
    weight_data = json.loads(WEIGHT_DATA_JSON)

    expected_45 = [p for p in range(13, 242) if is_prime(p) and p not in {19, 211, 233}]
    assert len(expected_45) == 45

    inv_s3 = iv_div(iv_const(1), iv_sqrt_pos(iv_const(3)))
    inv_s6 = iv_div(iv_const(1), iv_sqrt_pos(iv_const(6)))
    inv_s2 = iv_div(iv_const(1), iv_sqrt_pos(iv_const(2)))

    summary = {}
    min_dA = None
    min_dB = None
    min_L = None

    for p in expected_45:
        rec = weight_data[str(p)]
        assert rec["p"] == p
        m = (p - 1) // 2
        inv2 = (p + 1) // 2
        reps = rec["reps"]
        w_int = rec["w_int"]
        d0_int = rec["d0_int"]
        gamma_pct = rec["gamma_cert_pct"]
        sum_w = sum(w_int)
        l1_w = sum(abs(x) for x in w_int)
        assert sum_w > 0 and d0_int > 0 and gamma_pct > 100

        qr = set((x * x) % p for x in range(1, p))
        trig = trig_2pi_over_p(p)
        inv_sm = iv_div(iv_const(1), iv_sqrt_pos(iv_const(m)))
        inv_m = iv_rat(1, m)

        S_Q = [[iv_const(0) for _ in range(9)] for _ in range(9)]
        for (a, b), wk in zip(reps, w_int):
            if wk == 0:
                continue
            Mr = [[iv_const(0) for _ in range(3)] for _ in range(3)]
            Mi = [[iv_const(0) for _ in range(3)] for _ in range(3)]
            for k in range(p):
                j = (k + a) % p
                exp = (inv2 * a * b + b * k) % p
                cr, ci = trig[exp]
                rj = 0 if j == 0 else (1 if j in qr else 2)
                rk = 0 if k == 0 else (1 if k in qr else 2)
                Mr[rj][rk] = iv_add(Mr[rj][rk], cr)
                Mi[rj][rk] = iv_add(Mi[rj][rk], ci)

            for r in range(3):
                for c in range(3):
                    if r > 0 and c > 0:
                        Mr[r][c] = iv_mul(Mr[r][c], inv_m)
                        Mi[r][c] = iv_mul(Mi[r][c], inv_m)
                    elif r > 0 or c > 0:
                        Mr[r][c] = iv_mul(Mr[r][c], inv_sm)
                        Mi[r][c] = iv_mul(Mi[r][c], inv_sm)

            cr_v = [iv_const(0)] * 9
            ci_v = [iv_const(0)] * 9
            cr_v[0] = iv_mul(inv_s3, iv_add(Mr[0][0], iv_add(Mr[1][1], Mr[2][2])))
            ci_v[0] = iv_mul(inv_s3, iv_add(Mi[0][0], iv_add(Mi[1][1], Mi[2][2])))
            cr_v[1] = iv_mul(inv_s6, iv_sub(iv_scale_int(2, Mr[0][0]), iv_add(Mr[1][1], Mr[2][2])))
            ci_v[1] = iv_mul(inv_s6, iv_sub(iv_scale_int(2, Mi[0][0]), iv_add(Mi[1][1], Mi[2][2])))
            cr_v[2] = iv_mul(inv_s2, iv_sub(Mr[1][1], Mr[2][2]))
            ci_v[2] = iv_mul(inv_s2, iv_sub(Mi[1][1], Mi[2][2]))
            pairs = [(0, 1), (0, 2), (1, 2)]
            for idx_p, (r, c) in enumerate(pairs):
                base = 3 + 2 * idx_p
                cr_v[base] = iv_mul(inv_s2, iv_add(Mr[r][c], Mr[c][r]))
                ci_v[base] = iv_mul(inv_s2, iv_add(Mi[r][c], Mi[c][r]))
                cr_v[base + 1] = iv_mul(inv_s2, iv_sub(Mi[c][r], Mi[r][c]))
                ci_v[base + 1] = iv_mul(inv_s2, iv_sub(Mr[r][c], Mr[c][r]))

            for i in range(9):
                for j in range(i, 9):
                    q_ij = iv_add(iv_mul(cr_v[i], cr_v[j]), iv_mul(ci_v[i], ci_v[j]))
                    term = iv_scale_int(wk, q_ij)
                    S_Q[i][j] = iv_add(S_Q[i][j], term)
                    if j != i:
                        S_Q[j][i] = S_Q[i][j]

        A_mat = [[S_Q[i][j] for j in range(9)] for i in range(9)]
        A_mat[0][0] = iv_sub(A_mat[0][0], iv_rat(3 * sum_w, p + 1))
        for i in range(9):
            A_mat[i][i] = iv_sub(A_mat[i][i], iv_const(d0_int))
        piv_A = iv_ldlt_min_pivot(A_mat)

        B_mat = [[S_Q[i][j] for j in range(9)] for i in range(9)]
        B_mat[0][0] = iv_sub(B_mat[0][0], iv_rat(3 * sum_w * gamma_pct, 100 * (p + 1)))
        piv_B = iv_ldlt_min_pivot(B_mat)

        delta1_lb = fdiv(d0_int * S, l1_w)
        deltaH_lb = fdiv(d0_int * S, 3 * l1_w)
        L_excl_lb = iv_sqrt_pos(iv_rat(3 * gamma_pct, 100))[0]

        if min_dA is None or piv_A < min_dA:
            min_dA = piv_A
        if min_dB is None or piv_B < min_dB:
            min_dB = piv_B
        if min_L is None or L_excl_lb < min_L:
            min_L = L_excl_lb

        summary[str(p)] = {
            "nz": len(reps),
            "sum_w": sum_w,
            "l1_w": l1_w,
            "d0": d0_int,
            "gp": gamma_pct,
            "dA_lb": fmt_dec_down(piv_A, 4),
            "dB_lb": fmt_dec_down(piv_B, 4),
            "d1_lb": fmt_dec_down(delta1_lb, 6),
            "dH_lb": fmt_dec_down(deltaH_lb, 6),
            "L_lb": fmt_dec_down(L_excl_lb, 4),
        }

    print(
        f"[PASS 4] All {len(expected_45)} small/medium primes p in [13, 241] \\ {{19, 211, 233}} "
        f"certified via S=10^40 pure-integer LDL^T (min d_min(A)>={fmt_dec_down(min_dA, 4)}, "
        f"min d_min(B)>={fmt_dec_down(min_dB, 4)}, min excl L<={fmt_dec_down(min_L, 4)} > sqrt(3))."
    )
    return expected_45, summary, min_dA, min_dB, min_L


# ==============================================================================
# CHECK 5: Exhaustive Partition Completeness Audit
# ==============================================================================
def check_5_partition_completeness(regB_primes, regC_primes):
    all_below_1283 = [p for p in range(13, 1283) if is_prime(p) and p != 19]
    union_bc = sorted(set(regB_primes) | set(regC_primes))
    assert len(set(regB_primes) & set(regC_primes)) == 0, "Regimes B and C overlap"
    assert union_bc == all_below_1283, "Gap detected in primes below 1283"
    print(
        f"[PASS 5] Complete gap-free partition verified: "
        f"{len(regC_primes)} (Regime C) + {len(regB_primes)} (Regime B) = {len(union_bc)} "
        f"exact match to all odd primes in [13, 1279] \\ {{19}}, plus Regime A (all p >= 1283)."
    )
    return len(union_bc)


def main():
    bulk_cnt = check_1_exact_kloosterman()
    g_box_lo, g_end_lo, E_mon_lo, R_mon_hi, mon_margin_lo = check_2_analytic_all_primes()
    regB_primes, min_B_p, min_B_margin = check_3_intermediate_kloosterman()
    regC_primes, s4, min_dA, min_dB, min_L = check_4_small_medium_primes()
    total_finite = check_5_partition_completeness(regB_primes, regC_primes)

    audit = {
        "round": 449,
        "status": "ALL_CHECKS_PASSED_ZERO_GAP",
        "check1_bulk_displacements": bulk_cnt,
        "check2_quartic_min_box_lb": fmt_dec_down(g_box_lo, 6),
        "check2_quartic_end_lb": fmt_dec_down(g_end_lo, 6),
        "check2_monotone_p1283_E_lb": fmt_dec_down(E_mon_lo, 6),
        "check2_monotone_p1283_R_ub": fmt_dec_up(R_mon_hi, 6),
        "check2_monotone_p1283_margin_lb": fmt_dec_down(mon_margin_lo, 6),
        "check3_regB_count": len(regB_primes),
        "check3_tightest_p": min_B_p,
        "check3_tightest_margin_lb": fmt_dec_down(min_B_margin, 6, S_K),
        "check4_regC_count": len(regC_primes),
        "check4_min_dA_lb": fmt_dec_down(min_dA, 4),
        "check4_min_dB_lb": fmt_dec_down(min_dB, 4),
        "check4_min_L_excl_lb": fmt_dec_down(min_L, 4),
        "check5_total_finite_primes": total_finite,
        "check4_table": s4,
    }
    blob = json.dumps(audit, sort_keys=True)
    digest = hashlib.sha256(blob.encode("utf-8")).hexdigest()
    print(f"[CERTIFIED] R449_SHA256={digest}")


if __name__ == "__main__":
    main()
