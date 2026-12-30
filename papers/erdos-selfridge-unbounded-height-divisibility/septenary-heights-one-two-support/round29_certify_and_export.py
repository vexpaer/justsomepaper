#!/usr/bin/env python3
"""
Erdos-Selfridge Odd Covering Problem (Erdos #7) - Round 29
100% STANDALONE, ZERO-IMPORT, EXACT BigInt / fractions.Fraction Certifier & Exporter.
Builds strictly past merged R28 (justsomepaper/main 56d493a5) toward unbounded v_5>=2,
v_7=2 (7^3 not dividing Q), and higher-rank (up to omega<=25 at v_3=4,5) exclusions
with ZERO redundancy against R22-R28:

  Group A: Unbounded v_5 >= 2 with v_7 = 1, 13|Q exclusions (K5 = 5 exact infinite tail):
  - [34a] ALL omega<=15, v_5>=2, v_3=4, v_7=1, P_15_NO13 => (7^2|Q) v (13|Q)  (P/63 + R28 33c; 8 checks)
  - [34b] ALL omega<=14, v_5>=2, v_3=5, v_7=1, P_14_NO13 => (7^2|Q) v (13|Q)  (P/63 + R28 33d; 16 checks)

  Group B: New v_7 = 2 (7^3 not dividing Q) layer with v_5 = 1, v_3 = 3:
  - [34c] ALL omega<=24, v_5=1, v_3=3, v_7=2, P_24_NO11 => (7^3|Q) v (11|Q)   (P/63; 4 checks)
  - [34d] ALL omega<=22, v_5=1, v_3=3, v_7=2, P_22_NO13 => (7^3|Q) v (13|Q)   (P/63 + 34c; 4 checks)

  Group C: Higher-rank v_5 = 1 with v_7 = 1 at v_3 = 4, 5 (up to omega<=25):
  - [34e] ALL omega<=25, v_5=1, v_3=4, v_7=1, P_25_NO11 => (7^2|Q) v (11|Q)   (P/63; 8 checks)
  - [34f] ALL omega<=23, v_5=1, v_3=4, v_7=1, P_23_NO13 => (7^2|Q) v (13|Q)   (P/63 + 34e; 8 checks)
  - [34g] ALL omega<=24, v_5=1, v_3=5, v_7=1, P_24_NO11 => (7^2|Q) v (11|Q)   (P/63; 16 checks)
  - [34h] ALL omega<=22, v_5=1, v_3=5, v_7=1, P_22_NO13 => (7^2|Q) v (13|Q)   (P/63 + 34g; 16 checks)

Exports full replayable exact rational JSON certificates to certificates_r29.json.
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
    v5_mode: str = "ge2",
    v5_exact: Optional[int] = None,
    K5: int = 5,
    inf_trunc_K: int = 5,
    max_states: int = 35,
) -> Tuple[Fraction, Fraction, List[Dict]]:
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
    elif v5_mode == "ge2":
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
            E_tail5 = [Fraction(1, 3 * (5**K5)), Fraction(1, 3 * (5**K5))]
            E_tail5[b_star] = Fraction(5, 11 * (5**K5))
    else:
        raise ValueError(f"Unsupported v5_mode: {v5_mode}")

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
    tail5_coeff = (h3 + 1) * max(E_tail5[0], E_tail5[1])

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
        recs.append({
            "p": p,
            "a_height": a,
            "c": frac_dict(c),
            "sig": frac_dict(sig),
            "arg_a_vec": list(AB_vecs[best_a_idx]),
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

    return total_loss, loss_35, recs


def main() -> None:
    t0 = time.time()
    specs = [
        ("34a", "ALL omega<=15, v_5>=2, v_3=4, v_7=1, (P_no13) => (7^2|Q) v (13|Q) [P_15_NO13]", 15, 4, 13, "ge2", None, 1, "P/63 + R28 33c"),
        ("34b", "ALL omega<=14, v_5>=2, v_3=5, v_7=1, (P_no13) => (7^2|Q) v (13|Q) [P_14_NO13]", 14, 5, 13, "ge2", None, 1, "P/63 + R28 33d"),
        ("34c", "ALL omega<=24, v_5=1, v_3=3, v_7=2, (P_no11) => (7^3|Q) v (11|Q) [P_24_NO11]", 24, 3, 11, "finite", 1, 2, "P/63"),
        ("34d", "ALL omega<=22, v_5=1, v_3=3, v_7=2, (P_no13) => (7^3|Q) v (13|Q) [P_22_NO13]", 22, 3, 13, "finite", 1, 2, "P/63 + 34c"),
        ("34e", "ALL omega<=25, v_5=1, v_3=4, v_7=1, (P_no11) => (7^2|Q) v (11|Q) [P_25_NO11]", 25, 4, 11, "finite", 1, 1, "P/63"),
        ("34f", "ALL omega<=23, v_5=1, v_3=4, v_7=1, (P_no13) => (7^2|Q) v (13|Q) [P_23_NO13]", 23, 4, 13, "finite", 1, 1, "P/63 + 34e"),
        ("34g", "ALL omega<=24, v_5=1, v_3=5, v_7=1, (P_no11) => (7^2|Q) v (11|Q) [P_24_NO11]", 24, 5, 11, "finite", 1, 1, "P/63"),
        ("34h", "ALL omega<=22, v_5=1, v_3=5, v_7=1, (P_no13) => (7^2|Q) v (13|Q) [P_22_NO13]", 22, 5, 13, "finite", 1, 1, "P/63 + 34g"),
    ]
    bundle = {
        "schema": "erdos_selfridge_7_r29_exact_rational_v1",
        "upstream_merge": "56d493a5",
        "theorems": [],
    }
    total_checks = 0
    total_passed = 0
    cert_theorems = []

    for tid, title, k, h3, excl, v5_mode, v5_exact, v7_exact, dep in specs:
        primes = make_support(k, excl)
        caps = make_caps_exact(k)
        heights = [v7_exact] + [None] * (k - 3)
        L_h = (3**h3 + 1) // 2
        v5_label = f"v5={v5_exact}" if v5_mode == "finite" else "v5>=2(K5=5)"
        print(f"=== THEOREM {tid}: {title} (p_max={primes[-1]}, c_max={caps[-1]}, {v5_label}, v7={v7_exact}) ===")
        t_rec = {
            "id": tid,
            "title": title,
            "omega_max": k,
            "v3_exact": h3,
            "v5_mode": v5_mode,
            "v5_exact": v5_exact,
            "v7_exact": v7_exact,
            "K5": 5 if v5_mode == "ge2" else v5_exact,
            "excluded_prime": excl,
            "dependency": dep,
            "primes": primes,
            "caps_from_7": [frac_dict(c) for c in caps],
            "heights_from_7": heights,
            "masks": [],
        }
        all_ok = True
        max_L = Fraction(0, 1)
        worst = ""
        for lbl, l0, l1 in list_trees(h3):
            m0_r = Fraction(l0, L_h)
            m0_c = Fraction(15 * l0, 15 * l0 + 11 * l1)
            for bs, th, m0 in [(0, Fraction(0, 1), m0_r), (1, Fraction(1, 1), m0_c)]:
                mb, ub = make_alpha_tree_exact(h3, l0, l1, m0)
                L, l35, s_recs = exact_joint_3_5_full(
                    primes, h3, mb, ub, bs, th, caps, heights,
                    v5_mode=v5_mode, v5_exact=v5_exact, K5=5,
                )
                ok = L < 1
                total_checks += 1
                if ok:
                    total_passed += 1
                else:
                    all_ok = False
                if L > max_L:
                    max_L = L
                    worst = f"{lbl}, b*={bs} (m0={m0}, th={th})"
                print(
                    f"  {lbl:11s} b*={bs}: L={float(L):.8f} 1-L={float(1-L):+.8f} "
                    f"({len(str(L.numerator))}/{len(str(L.denominator))}d) PASS={ok}"
                )
                t_rec["masks"].append({
                    "tree_label": lbl,
                    "l0": l0,
                    "l1": l1,
                    "b_star": bs,
                    "theta": frac_dict(th),
                    "m0": frac_dict(m0),
                    "m_b": [frac_dict(mb[0]), frac_dict(mb[1])],
                    "u_b": [[frac_dict(x) for x in ub[0]], [frac_dict(x) for x in ub[1]]],
                    "loss_35": frac_dict(l35),
                    "total_loss": frac_dict(L),
                    "margin_1_minus_L": frac_dict(1 - L),
                    "pass": ok,
                    "stages": s_recs,
                })
        print(f"  => CERTIFIED: {all_ok} (max L = {float(max_L):.8f} at {worst})\n")
        if all_ok:
            cert_theorems.append(f"{tid}: {title}")
        bundle["theorems"].append(t_rec)

    out_path = "certificates_r29.json"
    with open(out_path, "w") as f:
        json.dump(bundle, f, indent=2)
    h_json = hashlib.sha256(open(out_path, "rb").read()).hexdigest()
    h_py = hashlib.sha256(open(__file__, "rb").read()).hexdigest()

    print("=== SUMMARY (NO GLOBAL Q LOWER-BOUND RECORD CLAIMED) ===")
    print(f"  Passed {total_passed}/{total_checks} exact integer/Fraction checks (elapsed {time.time()-t0:.2f}s).")
    print(f"  Certified theorems ({len(cert_theorems)}/{len(specs)}):")
    for s in cert_theorems:
        print(f"    - {s}")
    print(f"CERTIFICATES_SHA256={h_json}")
    print(f"SCRIPT_SHA256={h_py}")


if __name__ == "__main__":
    main()
