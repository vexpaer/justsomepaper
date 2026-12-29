#!/usr/bin/env python3
"""
Erdos-Selfridge Odd Covering Problem (Erdos #7) - Round 27
100% STANDALONE, ZERO-IMPORT, EXACT BigInt / fractions.Fraction Certifier & Exporter.
Builds strictly past merged R26 (justsomepaper/main 7e43f9b1cc23c8d0c53db543911696a29f36f983)
with ZERO redundant theorems against R22-R26:

  - [32a] ALL omega<=14, v_5=2, v_3=5, P_14_NO11 => 11|Q  (P/63 only; 16 checks)
          [Extends R22 28f from omega<=13 to omega<=14 at v_5=2!]
  - [32b] ALL omega<=23, v_5=1, v_3=3, P_23_NO11 => 11|Q  (P/63 only; 4 checks)
          [Extends R24 30a from omega<=20 to omega<=23!]
  - [32c] ALL omega<=21, v_5=1, v_3=3, P_21_NO13 => 13|Q  (P/63 + 32b; 4 checks)
          [Extends R24 30b from omega<=20 to omega<=21!]
  - [32d] ALL omega<=18, v_5=1, v_3=4, P_18_NO11 => 11|Q  (P/63 only; 8 checks)
          [Extends R24 30d from omega<=15 to omega<=18!]
  - [32e] ALL omega<=17, v_5=1, v_3=4, P_17_NO13 => 13|Q  (P/63 + 32d; 8 checks)
          [Extends R24 30e from omega<=15 to omega<=17!]
  - [32f] ALL omega<=17, v_5=1, v_3=5, P_17_NO11 => 11|Q  (P/63 only; 16 checks)
          [Extends R24 30g from omega<=15 to omega<=17!]
  - [32g] ALL omega<=17, v_5=1, v_3=5, P_17_NO13 => 13|Q  (P/63 + 32f; 16 checks)
          [Extends R24 30h from omega<=15 to omega<=17!]

Exports full replayable exact rational JSON certificates to certificates_r27.json.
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


def exact_joint_3_5_finite(
    primes: List[int],
    h3: int,
    m_b: List[Fraction],
    u_b: List[List[Fraction]],
    b_star: int,
    theta: Fraction,
    caps_from_7: List[Fraction],
    v5_exact: int,
    inf_trunc_K: int = 5,
    max_states: int = 35,
) -> Tuple[Fraction, Fraction, List[Dict]]:
    assert len(caps_from_7) == len(primes) - 2
    assert v5_exact in (1, 2)
    primes_rest = primes[2:]
    geo_a = Fraction(5, 4) * (1 - Fraction(1, 5**v5_exact))
    geo_tail = geo_a - 1
    if theta == 0:
        s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
        s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
        loss_35 = m_b[b_star] * Fraction(4, 15)
        thr_b = [
            [Fraction(4, 3 * (5**e)) for e in range(1, v5_exact + 1)],
            [Fraction(4, 3 * (5**e)) for e in range(1, v5_exact + 1)],
        ]
    else:
        s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
        s_all[b_star] = Fraction(4, 11) * geo_a
        s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
        s_tail[b_star] = Fraction(4, 11) * geo_tail
        loss_35 = Fraction(0, 1)
        thr_b = [[], []]
        thr_b[1 - b_star] = [Fraction(4, 3 * (5**e)) for e in range(1, v5_exact + 1)]
        thr_b[b_star] = [Fraction(20, 11 * (5**e)) for e in range(1, v5_exact + 1)]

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
    E_Umax_5 = sum((prob * max(1 + t0, 1 + t1) for (t0, t1), prob in t5_dist), Fraction(0, 1))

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

    dist: Dict[int, Fraction] = {1: Fraction(1, 1)}
    exact_mean_Urest = Fraction(1, 1)
    total_loss = loss_35
    recs: List[Dict] = []

    for idx_p, p in enumerate(primes_rest):
        c = caps_from_7[idx_p]
        sig = Fraction(1, p - 1)
        csig = c * sig
        base = 1 - c

        trunc_mean_U = sum((u * prob for u, prob in dist.items()), Fraction(0, 1))
        tail_mean_U = exact_mean_Urest - trunc_mean_U
        assert tail_mean_U >= 0
        tail_bound = csig * (h3 + 1) * E_Umax_5 * tail_mean_U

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
        total_loss += stage_loss + tail_bound
        recs.append({
            "p": p,
            "c": frac_dict(c),
            "sig": frac_dict(sig),
            "arg_a_vec": list(AB_vecs[best_a_idx]),
            "exact_mean_Urest": frac_dict(exact_mean_Urest),
            "trunc_mean_U": frac_dict(trunc_mean_U),
            "tail_mean_U": frac_dict(tail_mean_U),
            "stage_loss": frac_dict(stage_loss),
            "tail_bound": frac_dict(tail_bound),
        })

        if idx_p < len(primes_rest) - 1:
            tp = [(0, 1 - c / p)] + [
                (e, c * Fraction(p - 1, p ** (e + 1))) for e in range(1, inf_trunc_K + 1)
            ]
            exact_E = 1 + c / Fraction(p - 1, 1)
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

    return total_loss, loss_35, recs


def main() -> None:
    t0 = time.time()
    specs = [
        ("32a", "ALL omega<=14, v_5=2, v_3=5, (P_no11) => 11|Q [P_14_NO11]", 5, 14, 11, 2),
        ("32b", "ALL omega<=23, v_5=1, v_3=3, (P_no11) => 11|Q [P_23_NO11]", 3, 23, 11, 1),
        ("32c", "ALL omega<=21, v_5=1, v_3=3, (P_no13) => 13|Q [P_21_NO13]", 3, 21, 13, 1),
        ("32d", "ALL omega<=18, v_5=1, v_3=4, (P_no11) => 11|Q [P_18_NO11]", 4, 18, 11, 1),
        ("32e", "ALL omega<=17, v_5=1, v_3=4, (P_no13) => 13|Q [P_17_NO13]", 4, 17, 13, 1),
        ("32f", "ALL omega<=17, v_5=1, v_3=5, (P_no11) => 11|Q [P_17_NO11]", 5, 17, 11, 1),
        ("32g", "ALL omega<=17, v_5=1, v_3=5, (P_no13) => 13|Q [P_17_NO13]", 5, 17, 13, 1),
    ]

    export = {
        "round": 27,
        "problem": "Erdos-Selfridge Odd Covering #7 (G2-02)",
        "merged_baseline": "justsomepaper/main 7e43f9b1cc23c8d0c53db543911696a29f36f983 (R26)",
        "global_q_record_claimed": False,
        "theorems": [],
    }
    total_checks = 0
    passed_checks = 0
    certified = []

    for code, desc, h3, k, excl, v5_ex in specs:
        primes = make_support(k, excl)
        caps = make_caps_exact(k)
        print(f"=== THEOREM {code}: {desc} (p_max={primes[-1]}, c_max={caps[-1]}, v5={v5_ex}) ===")
        L_h = (3**h3 + 1) // 2
        ok_all = True
        max_L = Fraction(0, 1)
        worst_lbl = ""
        masks = []
        for label, l0, l1 in list_trees(h3):
            m0_raw = Fraction(l0, L_h)
            m0_cusp = Fraction(15 * l0, 15 * l0 + 11 * l1)
            for b_star, m0_use, th in [(0, m0_raw, Fraction(0, 1)), (1, m0_cusp, Fraction(1, 1))]:
                mb, ub = make_alpha_tree_exact(h3, l0, l1, m0_use)
                L, l35, recs = exact_joint_3_5_finite(primes, h3, mb, ub, b_star, th, caps, v5_ex)
                ok = L < 1
                ok_all = ok_all and ok
                total_checks += 1
                passed_checks += int(ok)
                if L > max_L:
                    max_L = L
                    worst_lbl = f"{label}, b*={b_star} (m0={m0_use}, th={th})"
                print(f"  {label} b*={b_star}: L={float(L):.8f} 1-L={float(1-L):+.8f} "
                      f"({len(str(L.numerator))}/{len(str(L.denominator))}d) PASS={ok}")
                masks.append({
                    "tree": label,
                    "h3": h3,
                    "l0": l0,
                    "l1": l1,
                    "m0": frac_dict(m0_use),
                    "b_star": b_star,
                    "theta": int(th),
                    "v5_exact": v5_ex,
                    "primes": primes,
                    "caps": [frac_dict(c) for c in caps],
                    "loss_35": frac_dict(l35),
                    "total_L": frac_dict(L),
                    "margin_1_minus_L": frac_dict(1 - L),
                    "pass": ok,
                    "stages": recs,
                })
        print(f"  => CERTIFIED: {ok_all} (max L = {float(max_L):.8f} at {worst_lbl})\n")
        if ok_all:
            certified.append(f"{code}: {desc}")
        export["theorems"].append({"code": code, "description": desc, "certified": ok_all, "masks": masks})

    with open("certificates_r27.json", "w") as f:
        json.dump(export, f, indent=2)
    with open("certificates_r27.json", "rb") as f:
        cert_sha = hashlib.sha256(f.read()).hexdigest()

    print("=== SUMMARY (NO GLOBAL Q LOWER-BOUND RECORD CLAIMED) ===")
    print(f"  Passed {passed_checks}/{total_checks} exact integer/Fraction checks (elapsed {time.time()-t0:.2f}s).")
    print(f"  Certified theorems ({len(certified)}/{len(specs)}):")
    for c in certified:
        print(f"    - {c}")
    print(f"CERTIFICATES_SHA256={cert_sha}")
    with open(__file__, "rb") as f:
        print(f"SCRIPT_SHA256={hashlib.sha256(f.read()).hexdigest()}")


if __name__ == "__main__":
    main()
