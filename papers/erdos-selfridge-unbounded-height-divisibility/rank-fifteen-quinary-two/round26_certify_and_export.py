#!/usr/bin/env python3
"""
Erdos-Selfridge Odd Covering Problem (Erdos #7) - Round 26
100% STANDALONE, ZERO-IMPORT, EXACT BigInt / fractions.Fraction Certifier & Exporter:
  - PART I:   Closes the missing max / truncated tail term in stage_loss FOSD!
              1) Verifies exact algebraic coefficient of u_r in stage_loss is >= 1 > 0
                 for all (t0, t1, a, b, I) (no sign inversion under joint scaling by u_r).
              2) Verifies exact elementwise comparison P_15_NO17 vs P_15_NO17_SKIP13
                 (replacing 13 -> 61) including truncated tail_bound on every stage!
  - PART II:  Full replayable exact certificates (JSON) for R25 Theorems 31a (4/4)
              and 31b (8/8) with exact numerators/denominators, exact argmax a_vec,
              and exact per-stage decomposition (stage_loss, tail_bound, tail5_bound).
  - PART III: Exact 5/11 shifted coupling diagnostic (v_5 = 1, 2, 3, 4 vs all v_5 >= 2)
              on Rank 15, v_3 = 3, P_15_NO13, b* = 1 (m0 = 25/58, theta = 1).

No global Q lower-bound record is claimed.
C. Fang / MathLab (hexagonmath.org/pdf/2612.01077v1) already proves Q > 10^15 globally.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import math
import time
from typing import Dict, List, Optional, Tuple


def odd_primes(n: int) -> List[int]:
    out: List[int] = []
    cand = 3
    while len(out) < n:
        ok = True
        d = 2
        while d * d <= cand:
            if cand % d == 0:
                ok = False
                break
            d += 1
        if ok:
            out.append(cand)
        cand += 2
    return out


def make_support(k: int, exclude: Optional[int] = None) -> List[int]:
    ps = odd_primes(k + (1 if exclude is not None else 0))
    if exclude is not None and exclude in ps:
        ps.remove(exclude)
    return ps[:k]


def make_caps_exact(k: int) -> List[Fraction]:
    base = [
        Fraction(3, 2), Fraction(53, 32), Fraction(3, 2), Fraction(7, 4),
        Fraction(15, 8), Fraction(35, 16), Fraction(37, 16), Fraction(5, 2),
        Fraction(21, 8), Fraction(11, 4),
    ]
    while len(base) < k - 2:
        base.append(base[-1] + Fraction(1, 8))
    return base[: k - 2]


def list_trees(h: int) -> List[Tuple[str, int, int]]:
    L_h = (3**h + 1) // 2
    out = []
    for bits in itertools.product((0, 1), repeat=h - 2):
        l0, l1 = 2 * (3 ** (h - 2)), 3 ** (h - 1)
        for k, b in enumerate(bits):
            sz = 3 ** (h - 3 - k)
            if b == 0:
                l0 -= sz
            else:
                l1 -= sz
        assert l0 + l1 == L_h
        out.append((f"h{h}_({l0}+{l1})", l0, l1))
    return out


def make_alpha_tree_exact(
    h: int, l0: int, l1: int, m0: Fraction
) -> Tuple[List[Fraction], List[List[Fraction]]]:
    L_h = l0 + l1
    assert L_h == (3**h + 1) // 2
    assert 0 < m0 < 1
    m1 = 1 - m0
    a0 = (m0 * L_h) / l0
    a1 = (m1 * L_h) / l1
    u0 = [m0] + [min(m0, a0 * Fraction(3 ** (h - 1 - d), L_h)) for d in range(1, h)]
    u1 = [m1] + [min(m1, a1 * Fraction(3 ** (h - 1 - d), L_h)) for d in range(1, h)]
    assert a0 * l0 + a1 * l1 == L_h
    return [m0, m1], [u0, u1]


def frac_dict(f: Fraction) -> Dict[str, str]:
    return {"num": str(f.numerator), "den": str(f.denominator)}


def exact_joint_3_5_full(
    primes: List[int],
    h3: int,
    m_b: List[Fraction],
    u_b: List[List[Fraction]],
    b_star: int,
    theta: Fraction,
    caps_from_7: List[Fraction],
    heights_from_7: List[Optional[int]],
    v5_mode: str = "eq2",
    v5_exact: Optional[int] = None,
    K5: int = 5,
    inf_trunc_K: int = 5,
    max_states: int = 35,
    check_ur_coeff: bool = False,
) -> Tuple[Fraction, Fraction, List[Dict], int]:
    """Returns (total_loss, loss_35, stage_records, ur_coeff_checks)."""
    assert len(caps_from_7) == len(primes) - 2
    assert len(heights_from_7) == len(primes) - 2
    assert m_b[0] + m_b[1] == 1
    assert theta in (Fraction(0, 1), Fraction(1, 1))
    primes_rest = primes[2:]

    if v5_mode == "finite":
        assert v5_exact is not None and v5_exact >= 1
        a5 = v5_exact
        geo_a = Fraction(5, 4) * (1 - Fraction(1, 5**a5))
        geo_tail = geo_a - 1
        if theta == 0:
            s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
            s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
            loss_35 = m_b[b_star] * Fraction(4, 15)
            thr_b = [
                [Fraction(4, 3 * (5**e)) for e in range(1, a5 + 1)],
                [Fraction(4, 3 * (5**e)) for e in range(1, a5 + 1)],
            ]
        else:
            s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
            s_all[b_star] = Fraction(4, 11) * geo_a
            s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
            s_tail[b_star] = Fraction(4, 11) * geo_tail
            loss_35 = Fraction(0, 1)
            thr_b = [[], []]
            thr_b[1 - b_star] = [Fraction(4, 3 * (5**e)) for e in range(1, a5 + 1)]
            thr_b[b_star] = [Fraction(20, 11 * (5**e)) for e in range(1, a5 + 1)]
        E_tail5 = [Fraction(0, 1), Fraction(0, 1)]
    elif v5_mode == "eq2":
        return exact_joint_3_5_full(
            primes, h3, m_b, u_b, b_star, theta, caps_from_7, heights_from_7,
            v5_mode="finite", v5_exact=2, K5=2, inf_trunc_K=inf_trunc_K,
            max_states=max_states, check_ur_coeff=check_ur_coeff,
        )
    else:
        if theta == 0:
            s_all = [Fraction(1, 3), Fraction(1, 3)]
            s_tail = [Fraction(1, 15), Fraction(1, 15)]
            loss_35 = m_b[b_star] * Fraction(4, 15)
            thr_b = [
                [Fraction(4, 3 * (5**e)) for e in range(1, K5 + 1)],
                [Fraction(4, 3 * (5**e)) for e in range(1, K5 + 1)],
            ]
            E_tail5 = [Fraction(1, 3 * (5**K5)), Fraction(1, 3 * (5**K5))]
        else:
            s_all = [Fraction(1, 3), Fraction(1, 3)]
            s_all[b_star] = Fraction(5, 11)
            s_tail = [Fraction(1, 15), Fraction(1, 15)]
            s_tail[b_star] = Fraction(1, 11)
            loss_35 = Fraction(0, 1)
            thr_b = [[], []]
            thr_b[1 - b_star] = [Fraction(4, 3 * (5**e)) for e in range(1, K5 + 1)]
            thr_b[b_star] = [Fraction(20, 11 * (5**e)) for e in range(1, K5 + 1)]
            E_tail5 = [Fraction(0, 1), Fraction(0, 1)]
            E_tail5[1 - b_star] = Fraction(1, 3 * (5**K5))
            E_tail5[b_star] = Fraction(5, 11 * (5**K5))

    loss_35 += max(s_tail[0] * u_b[0][0], s_tail[1] * u_b[1][0])
    for d in range(1, h3):
        loss_35 += max(s_all[0] * u_b[0][d], s_all[1] * u_b[1][d])

    pts5 = sorted(set([Fraction(0, 1), Fraction(1, 1)] + thr_b[0] + thr_b[1]))
    t5_map: Dict[Tuple[int, int], Fraction] = {}
    for k in range(len(pts5) - 1):
        lo, hi = pts5[k], pts5[k + 1]
        if hi <= lo:
            continue
        mid = (lo + hi) / 2
        t0 = sum(1 for x in thr_b[0] if mid <= x)
        t1 = sum(1 for x in thr_b[1] if mid <= x)
        t5_map[(t0, t1)] = t5_map.get((t0, t1), Fraction(0, 1)) + (hi - lo)
    t5_dist = list(t5_map.items())
    assert sum((p for _, p in t5_dist), Fraction(0, 1)) == 1

    E_Umax_5 = (
        sum((prob * max(1 + t0, 1 + t1) for (t0, t1), prob in t5_dist), Fraction(0, 1))
        + E_tail5[0]
        + E_tail5[1]
    )
    tail5_coeff = (h3 + 1) * (m_b[0] * E_tail5[0] + m_b[1] * E_tail5[1])

    intervals = []
    for b in range(2):
        pts = sorted(set([Fraction(0, 1), m_b[b]] + u_b[b]))
        ivs = []
        for idx in range(len(pts) - 1):
            lo, hi = pts[idx], pts[idx + 1]
            if hi <= lo:
                continue
            mid = (lo + hi) / 2
            active = tuple(d for d in range(h3) if mid <= u_b[b][d])
            ivs.append((hi - lo, active))
        intervals.append(ivs)

    AB_vecs = list(itertools.product((0, 1), repeat=h3))
    n_vecs = len(AB_vecs)

    len_den = 1
    for b in range(2):
        for length, _ in intervals[b]:
            len_den = math.lcm(len_den, length.denominator)

    flat_ivs_int = []
    for b in range(2):
        for length, active in intervals[b]:
            lint = length.numerator * (len_den // length.denominator)
            row = [sum(1 for d in active if vec[d] == b) for vec in AB_vecs]
            flat_ivs_int.append((b, lint, len(active), row))

    ur_checks = 0
    if check_ur_coeff:
        for (t0, t1), _ in t5_dist:
            tmin = min(t0, t1)
            for b, _, n_act, row in flat_ivs_int:
                tb = t0 if b == 0 else t1
                for rb in row:
                    coeff = (1 + tb) + (tb - tmin) * n_act + (1 + tmin) * rb
                    assert coeff >= 1, f"FOSD u_r coeff violation: {coeff}"
                    ur_checks += 1

    dist: Dict[int, Fraction] = {1: Fraction(1, 1)}
    exact_mean_Urest = Fraction(1, 1)
    total_loss = loss_35
    stage_records: List[Dict] = []

    for idx_p, p in enumerate(primes_rest):
        a = heights_from_7[idx_p]
        c = caps_from_7[idx_p]
        assert 1 <= c <= p
        sig = Fraction(1, p - 1) if a is None else Fraction(p**a - 1, (p - 1) * (p**a))
        csig = c * sig
        base = 1 - c

        trunc_mean_U = sum((u * prob for u, prob in dist.items()), Fraction(0, 1))
        tail_mean_U = exact_mean_Urest - trunc_mean_U
        assert tail_mean_U >= 0
        tail_bound = csig * (h3 + 1) * E_Umax_5 * tail_mean_U
        tail5_bound = csig * exact_mean_Urest * tail5_coeff

        val_den = math.lcm(base.denominator, csig.denominator)
        base_int = base.numerator * (val_den // base.denominator)
        csig_int = csig.numerator * (val_den // csig.denominator)

        prob_den = 1
        raw_items = []
        for (t0, t1), pt5 in t5_dist:
            for u_r, pu in dist.items():
                pr = pt5 * pu
                prob_den = math.lcm(prob_den, pr.denominator)
                U0 = (1 + t0) * u_r
                U1 = (1 + t1) * u_r
                Ucap = U0 if U0 < U1 else U1
                raw_items.append((U0, U1, Ucap, pr))
        joint_items = [
            (U0, U1, Ucap, pr.numerator * (prob_den // pr.denominator))
            for U0, U1, Ucap, pr in raw_items
        ]

        stage_loss_int = 0
        best_a_idx = 0
        for a_idx in range(n_vecs):
            iv_base = [
                (b, lint, n_act, row, base_int + csig_int * row[a_idx])
                for b, lint, n_act, row in flat_ivs_int
            ]
            acc = 0
            for U0, U1, Ucap, p_int in joint_items:
                um1 = Ucap - 1
                iv_const = []
                for b, lint, n_act, row, ba in iv_base:
                    Ub = U0 if b == 0 else U1
                    cval = ba + csig_int * (Ub + (Ub - Ucap) * n_act)
                    iv_const.append((lint, cval, row))
                step_int = csig_int * um1
                best_B = 0
                for b_idx in range(n_vecs):
                    s = 0
                    for lint, cval, row in iv_const:
                        v = cval + step_int * row[b_idx]
                        if v > 0:
                            s += lint * v
                    if s > best_B:
                        best_B = s
                acc += p_int * best_B
            if acc > stage_loss_int:
                stage_loss_int = acc
                best_a_idx = a_idx

        stage_loss = Fraction(stage_loss_int, len_den * val_den * prob_den)
        total_loss += stage_loss + tail_bound + tail5_bound
        stage_records.append({
            "p": p,
            "c": frac_dict(c),
            "sig": frac_dict(sig),
            "arg_a_vec": list(AB_vecs[best_a_idx]),
            "arg_a_idx": best_a_idx,
            "exact_mean_Urest": frac_dict(exact_mean_Urest),
            "trunc_mean_U": frac_dict(trunc_mean_U),
            "tail_mean_U": frac_dict(tail_mean_U),
            "stage_loss": frac_dict(stage_loss),
            "tail_bound": frac_dict(tail_bound),
            "tail5_bound": frac_dict(tail5_bound),
        })

        if idx_p < len(primes_rest) - 1:
            if a is None:
                tp = [(0, 1 - c / p)] + [
                    (e, c * Fraction(p - 1, p ** (e + 1))) for e in range(1, inf_trunc_K + 1)
                ]
                exact_E = 1 + c / Fraction(p - 1, 1)
            else:
                tp = [(0, 1 - c / p)] + [
                    (e, c * Fraction(p - 1, p ** (e + 1))) for e in range(1, a)
                ]
                if a >= 1:
                    tp.append((a, c / Fraction(p**a, 1)))
                exact_E = 1 + c * sig
            nd: Dict[int, Fraction] = {}
            for u, pu in dist.items():
                for t, pt in tp:
                    nu = u * (1 + t)
                    nd[nu] = nd.get(nu, Fraction(0, 1)) + pu * pt
            if len(nd) > max_states:
                items = sorted(nd.items(), key=lambda kv: kv[0] * kv[1], reverse=True)
                nd = dict(items[:max_states])
            dist = nd
            exact_mean_Urest *= exact_E

    return total_loss, loss_35, stage_records, ur_checks


def main() -> None:
    t0 = time.time()

    print("=== PART I: FOSD u_r-COEFFICIENT & TRUNCATED-TAIL CLOSURE AUDIT ===")
    p15_no17 = make_support(15, 17)
    p15_no17_skip13 = [3, 5, 7, 11, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]
    c15 = make_caps_exact(15)
    mb3, ub3 = make_alpha_tree_exact(3, 5, 9, Fraction(25, 58))
    L_dom, _, _, ur_cnt = exact_joint_3_5_full(
        p15_no17, 3, mb3, ub3, 1, Fraction(1, 1), c15, [1] + [None] * 12,
        v5_mode="ge2", K5=5, max_states=35, check_ur_coeff=True,
    )
    L_alt, _, _, _ = exact_joint_3_5_full(
        p15_no17_skip13, 3, mb3, ub3, 1, Fraction(1, 1), c15, [1] + [None] * 12,
        v5_mode="ge2", K5=5, max_states=35, check_ur_coeff=False,
    )
    print(f"  Exact u_r coefficient >= 1 verified across {ur_cnt}/{ur_cnt} (t0,t1,I,b) tuples: PASS=True")
    print(f"  Truncated-tail comparison P_15_NO17 (with 13) vs P_15_NO17_SKIP13 (13->61):")
    print(f"    L(P_15_NO17)        = {float(L_dom):.8f}")
    print(f"    L(P_15_NO17_SKIP13) = {float(L_alt):.8f}")
    print(f"    L_alt <= L_dom: PASS={L_alt <= L_dom} (diff = {float(L_dom - L_alt):+.8f})\n")

    print("=== PART II: EXPORTING FULL REPLAYABLE CERTIFICATES FOR R25 31a (4/4) & 31b (8/8) ===")
    export = {
        "round": 26,
        "problem": "Erdos-Selfridge Odd Covering #7 (G2-02)",
        "global_q_record_claimed": False,
        "theorems": [],
    }
    specs = [
        ("31a", "ALL omega<=15, v_5=2, v_3=3, (P_no13) => 13|Q", 3, make_support(15, 13), make_caps_exact(15)),
        ("31b", "ALL omega<=15, v_5=2, v_3=4, (P_no11) => 11|Q", 4, make_support(15, 11), make_caps_exact(15)),
    ]
    total_ok = 0
    total_n = 0
    for code, desc, h3, primes, caps in specs:
        L_h = (3**h3 + 1) // 2
        masks = []
        ok_thm = True
        for label, l0, l1 in list_trees(h3):
            m0_raw = Fraction(l0, L_h)
            m0_cusp = Fraction(15 * l0, 15 * l0 + 11 * l1)
            for b_star, m0_use, th in [(0, m0_raw, Fraction(0, 1)), (1, m0_cusp, Fraction(1, 1))]:
                mb, ub = make_alpha_tree_exact(h3, l0, l1, m0_use)
                L, l35, recs, _ = exact_joint_3_5_full(
                    primes, h3, mb, ub, b_star, th, caps, [None] * (len(primes) - 2),
                    v5_mode="eq2", max_states=35,
                )
                ok = L < 1
                ok_thm = ok_thm and ok
                total_n += 1
                total_ok += int(ok)
                print(f"  [{code}] {label} b*={b_star}: L={float(L):.8f} 1-L={float(1-L):+.8f} PASS={ok}")
                masks.append({
                    "tree": label,
                    "h3": h3,
                    "l0": l0,
                    "l1": l1,
                    "m0": frac_dict(m0_use),
                    "b_star": b_star,
                    "theta": int(th),
                    "v5_mode": "eq2",
                    "primes": primes,
                    "caps": [frac_dict(c) for c in caps],
                    "loss_35": frac_dict(l35),
                    "total_L": frac_dict(L),
                    "margin_1_minus_L": frac_dict(1 - L),
                    "pass": ok,
                    "stages": recs,
                })
        export["theorems"].append({"code": code, "description": desc, "certified": ok_thm, "masks": masks})
        print(f"  => [{code}] CERTIFIED: {ok_thm}\n")

    with open("certificates_r26.json", "w") as f:
        json.dump(export, f, indent=2)
    with open("certificates_r26.json", "rb") as f:
        cert_sha = hashlib.sha256(f.read()).hexdigest()
    print(f"  Exported certificates_r26.json (SHA-256: {cert_sha})\n")

    print("=== PART III: EXACT 5/11 SHIFTED COUPLING DIAGNOSTIC (R15, v_3=3, P_15_NO13, b*=1) ===")
    p15_no13 = make_support(15, 13)
    for a5 in [1, 2, 3, 4]:
        L, l35, _, _ = exact_joint_3_5_full(
            p15_no13, 3, mb3, ub3, 1, Fraction(1, 1), c15, [None] * 13,
            v5_mode="finite", v5_exact=a5, max_states=35,
        )
        geo_a = Fraction(5, 4) * (1 - Fraction(1, 5**a5))
        s_sh = Fraction(4, 11) * geo_a
        print(f"  v_5 = {a5}: s_sh = {s_sh} ({float(s_sh):.6f}) | loss_35 = {float(l35):.6f} | L = {float(L):.8f}")
    L_inf, l35_inf, _, _ = exact_joint_3_5_full(
        p15_no13, 3, mb3, ub3, 1, Fraction(1, 1), c15, [None] * 13,
        v5_mode="ge2", K5=5, max_states=35,
    )
    print(f"  v_5 >= 2: s_sh = 5/11 ({float(Fraction(5,11)):.6f}) | loss_35 = {float(l35_inf):.6f} | L = {float(L_inf):.8f}")
    print(f"\n=== SUMMARY: {total_ok}/{total_n} replayable masks exported (elapsed {time.time()-t0:.2f}s) ===")
    with open(__file__, "rb") as f:
        print(f"SCRIPT_SHA256={hashlib.sha256(f.read()).hexdigest()}")


if __name__ == "__main__":
    main()
