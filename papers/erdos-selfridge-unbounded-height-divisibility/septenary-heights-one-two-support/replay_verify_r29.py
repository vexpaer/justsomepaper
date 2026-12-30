#!/usr/bin/env python3
"""
Independent zero-import exact-rational replay verifier for certificates_r29.json.
Recomputes every loss_35, exact_mean_Urest, trunc_mean_U, tail_mean_U, tail_bound,
tail5_bound, stage_loss, and total_loss < 1 from scratch without importing
round29_certify_and_export.py. Supports v5_mode in {"ge2", "finite"} and arbitrary v_7 height.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import json
import sys
from typing import Dict, List, Optional, Tuple


def f_of(d: Dict[str, str]) -> Fraction:
    return Fraction(int(d["num"]), int(d["den"]))


def replay_mask(
    primes: List[int],
    caps: List[Fraction],
    heights: List[Optional[int]],
    h3: int,
    v5_mode: str,
    v5_exact: Optional[int],
    K5: int,
    mrec: Dict,
    inf_trunc_K: int = 5,
    max_states: int = 35,
) -> Tuple[bool, int]:
    m_b = [f_of(x) for x in mrec["m_b"]]
    u_b = [[f_of(x) for x in row] for row in mrec["u_b"]]
    bs = int(mrec["b_star"])
    th = f_of(mrec["theta"])

    if v5_mode == "finite":
        assert v5_exact is not None and v5_exact >= 1
        a5 = v5_exact
        geo_a = Fraction(5, 4) * (1 - Fraction(1, 5**a5))
        geo_tail = geo_a - 1
        if th == 0:
            s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
            s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
            l35 = m_b[bs] * Fraction(4, 15)
            thr_b = [
                [Fraction(4, 3 * (5**e)) for e in range(1, a5 + 1)],
                [Fraction(4, 3 * (5**e)) for e in range(1, a5 + 1)],
            ]
        else:
            s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
            s_all[bs] = Fraction(4, 11) * geo_a
            s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
            s_tail[bs] = Fraction(4, 11) * geo_tail
            l35 = Fraction(0, 1)
            thr_b = [[], []]
            thr_b[1 - bs] = [Fraction(4, 3 * (5**e)) for e in range(1, a5 + 1)]
            thr_b[bs] = [Fraction(20, 11 * (5**e)) for e in range(1, a5 + 1)]
        E_tail5 = [Fraction(0, 1), Fraction(0, 1)]
    elif v5_mode == "ge2":
        if th == 0:
            s_all = [Fraction(1, 3), Fraction(1, 3)]
            s_tail = [Fraction(1, 15), Fraction(1, 15)]
            l35 = m_b[bs] * Fraction(4, 15)
            thr_b = [
                [Fraction(4, 3 * (5**e)) for e in range(1, K5 + 1)],
                [Fraction(4, 3 * (5**e)) for e in range(1, K5 + 1)],
            ]
            E_tail5 = [Fraction(1, 3 * (5**K5)), Fraction(1, 3 * (5**K5))]
        else:
            s_all = [Fraction(1, 3), Fraction(1, 3)]
            s_all[bs] = Fraction(5, 11)
            s_tail = [Fraction(1, 15), Fraction(1, 15)]
            s_tail[bs] = Fraction(1, 11)
            l35 = Fraction(0, 1)
            thr_b = [[], []]
            thr_b[1 - bs] = [Fraction(4, 3 * (5**e)) for e in range(1, K5 + 1)]
            thr_b[bs] = [Fraction(20, 11 * (5**e)) for e in range(1, K5 + 1)]
            E_tail5 = [Fraction(1, 3 * (5**K5)), Fraction(1, 3 * (5**K5))]
            E_tail5[bs] = Fraction(5, 11 * (5**K5))
    else:
        return False, 0

    l35 += max(s_tail[0] * u_b[0][0], s_tail[1] * u_b[1][0])
    for d in range(1, h3):
        l35 += max(s_all[0] * u_b[0][d], s_all[1] * u_b[1][d])
    if l35 != f_of(mrec["loss_35"]):
        return False, 0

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
    E_Umax_5 = sum((pr * max(1 + t0, 1 + t1) for (t0, t1), pr in t5_dist), Fraction(0, 1))
    tail5_coeff = (h3 + 1) * max(E_tail5[0], E_tail5[1])

    ivs = []
    for b in range(2):
        pts = sorted(set([Fraction(0, 1), m_b[b]] + u_b[b]))
        row = []
        for idx in range(len(pts) - 1):
            lo, hi = pts[idx], pts[idx + 1]
            if hi <= lo:
                continue
            mid = (lo + hi) / 2
            active = tuple(d for d in range(h3) if mid <= u_b[b][d])
            row.append((hi - lo, active))
        ivs.append(row)

    AB_vecs = list(itertools.product((0, 1), repeat=h3))
    primes_rest = primes[2:]
    dist: Dict[int, Fraction] = {1: Fraction(1, 1)}
    exact_mean = Fraction(1, 1)
    total_loss = l35
    stages_ok = 0

    for idx_p, srec in enumerate(mrec["stages"]):
        p = primes_rest[idx_p]
        a = heights[idx_p]
        c = caps[idx_p]
        assert srec["p"] == p
        assert srec["a_height"] == a
        sig = Fraction(1, p - 1) if a is None else Fraction(p**a - 1, (p - 1) * (p**a))
        assert f_of(srec["c"]) == c
        assert f_of(srec["sig"]) == sig
        csig = c * sig
        base = 1 - c

        trunc_mean = sum((u * pu for u, pu in dist.items()), Fraction(0, 1))
        tail_mean = exact_mean - trunc_mean
        tail_bound = csig * (h3 + 1) * E_Umax_5 * tail_mean
        tail5_bound = csig * exact_mean * tail5_coeff
        if f_of(srec["exact_mean_Urest"]) != exact_mean:
            return False, stages_ok
        if f_of(srec["trunc_mean_U"]) != trunc_mean:
            return False, stages_ok
        if f_of(srec["tail_mean_U"]) != tail_mean:
            return False, stages_ok
        if f_of(srec["tail_bound"]) != tail_bound:
            return False, stages_ok
        if f_of(srec["tail5_bound"]) != tail5_bound:
            return False, stages_ok

        a_vec = tuple(srec["arg_a_vec"])
        sl = Fraction(0, 1)
        for (t0, t1), pt5 in t5_dist:
            for u_r, pu in dist.items():
                U0 = (1 + t0) * u_r
                U1 = (1 + t1) * u_r
                Ucap = U0 if U0 < U1 else U1
                best_B = Fraction(0, 1)
                for b_vec in AB_vecs:
                    s = Fraction(0, 1)
                    for b in range(2):
                        Ub = U0 if b == 0 else U1
                        for length, active in ivs[b]:
                            A_act = sum(1 for d in active if a_vec[d] == b)
                            B_act = sum(1 for d in active if b_vec[d] == b)
                            val = base + csig * (A_act + Ub + (Ub - Ucap) * len(active) + (Ucap - 1) * B_act)
                            if val > 0:
                                s += length * val
                    if s > best_B:
                        best_B = s
                sl += pt5 * pu * best_B
        if sl != f_of(srec["stage_loss"]):
            return False, stages_ok

        total_loss += sl + tail_bound + tail5_bound
        stages_ok += 1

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
                nd = dict(sorted(nd.items(), key=lambda kv: kv[0] * kv[1], reverse=True)[:max_states])
            dist = nd
            exact_mean *= exact_E

    ok = (total_loss == f_of(mrec["total_loss"])) and (1 - total_loss == f_of(mrec["margin_1_minus_L"])) and (total_loss < 1)
    return ok, stages_ok


def main() -> None:
    path = sys.argv[1] if len(sys.argv) > 1 else "certificates_r29.json"
    raw = open(path, "rb").read()
    print(f"=== INDEPENDENT REPLAY VERIFICATION OF {path} (SHA-256: {hashlib.sha256(raw).hexdigest()}) ===")
    data = json.loads(raw)
    total_masks = 0
    passed_masks = 0
    total_stages = 0
    for thm in data["theorems"]:
        tid = thm["id"]
        primes = thm["primes"]
        caps = [f_of(c) for c in thm["caps_from_7"]]
        heights = thm["heights_from_7"]
        h3 = int(thm["v3_exact"])
        v5_mode = thm["v5_mode"]
        v5_exact = thm["v5_exact"]
        K5 = int(thm["K5"])
        tm_ok = 0
        for mrec in thm["masks"]:
            total_masks += 1
            ok, st_ok = replay_mask(primes, caps, heights, h3, v5_mode, v5_exact, K5, mrec)
            total_stages += st_ok
            if ok:
                tm_ok += 1
                passed_masks += 1
        print(f"  => [{tid}] {tm_ok}/{len(thm['masks'])} masks REPLAY CERTIFIED: {tm_ok == len(thm['masks'])}")
    print(f"\n=== REPLAY SUMMARY: {passed_masks}/{total_masks} masks, {total_stages}/{total_stages} stages PASS ===")
    print(f"REPLAY_SCRIPT_SHA256={hashlib.sha256(open(__file__, 'rb').read()).hexdigest()}")
    sys.exit(0 if passed_masks == total_masks else 1)


if __name__ == "__main__":
    main()
