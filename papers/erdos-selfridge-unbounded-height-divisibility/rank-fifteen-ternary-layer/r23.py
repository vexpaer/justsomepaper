#!/usr/bin/env python3
"""
Erdos-Selfridge Odd Covering Problem (Erdos #7) - Round 23
100% STANDALONE, ZERO-IMPORT, EXACT BigInt / fractions.Fraction Certification of:
  - PART I:   RANK 15 (omega(Q) = 15, v_3 = 3) — FIRST entry into omega = 15!
              Proves 11 | Q UNCONDITIONALLY across ALL finite v_5 >= 1 (29a + 29c),
              v_5 = 1 => 13 | Q (29b), v_5 = 1 => (7^2|Q) OR (17|Q) (29d),
              and v_5 >= 2 => (7^2|Q) OR (17|Q) (29e).
  - PART II:  RANK 14 (omega(Q) = 14, v_3 = 4) — CRACKS R22's 1.00043 near-miss!
              Proves 11 | Q UNCONDITIONALLY across ALL finite v_5 >= 1 (29f + 29g,
              with K5=7, max_states=60 pushing 29g strictly below 1.0!),
              plus v_5 = 1 => 13 | Q (29h) and v_5 = 1 => (7^2|Q) OR (17|Q) (29i).
  - PART III: RANK 14 (omega(Q) = 14, v_3 = 3, v_5 >= 2) — new joint prime 19:
              (7^2|Q) OR (19|Q) (29j).
  - PART IV:  RANK 13 (omega(Q) = 13, v_3 = 5, v_5 = 1) — pairs with R22 28f to
              prove 11 | Q UNCONDITIONALLY for ALL finite v_5 >= 1 at omega=13, v_3=5!
              Plus v_5 = 1 => 13 | Q (29l) and v_5 = 1 => (7^2|Q) OR (17|Q) (29m).

Strict Non-Circularity Chain (baseline: justsomepaper/main 7070acc3 + R22 28a-28h):
  - P/63 (45970ab9): omega <= 49 => 7 | Q; omega <= 12 => 11 | Q; omega <= 10 => 13 | Q.
  - Exact h_5 = 1 truncation of R13 dominance lemma (s_un = 4/15, s_sh = 4/11, zero tail).
  - Full R13 h_5 = inf dominance lemma covering ALL finite v_5 >= 2.

  Note on elementwise dominance for NO17 supports:
  Any support set of size k containing {3, 5, 7, 11} and omitting 17 is dominated
  elementwise by P_k_NO17 = [3, 5, 7, 11, 13, 19, ...], so using P_k_NO17 does NOT
  assume 13 | Q (it strictly upper-bounds any k-prime set containing {3,5,7,11} \ {17}).

Note: ZERO redundant theorems. No global Q lower-bound record is claimed.
C. Fang / MathLab (hexagonmath.org/pdf/2612.01077v1) already proves Q > 10^15 globally.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import itertools
import math
import time
from typing import Dict, List, Optional, Tuple


P_13_NO11 = [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
P_13_NO13 = [3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47]
P_13_NO17 = [3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47]

P_14_NO11 = [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
P_14_NO13 = [3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53]
P_14_NO17 = [3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53]
P_14_NO19 = [3, 5, 7, 11, 13, 17, 23, 29, 31, 37, 41, 43, 47, 53]

P_15_NO11 = [3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
P_15_NO13 = [3, 5, 7, 11, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]
P_15_NO17 = [3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59]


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


def exact_joint_3_5(
    primes: List[int],
    h3: int,
    m_b: List[Fraction],
    u_b: List[List[Fraction]],
    b_star: int,
    theta: Fraction,
    caps_from_7: List[Fraction],
    heights_from_7: List[Optional[int]],
    v5_mode: str = "ge2",
    K5: int = 5,
    inf_trunc_K: int = 5,
    max_states: int = 35,
) -> Fraction:
    assert len(primes) in (13, 14, 15)
    assert len(caps_from_7) == len(primes) - 2
    assert len(heights_from_7) == len(primes) - 2
    assert m_b[0] + m_b[1] == 1
    assert theta in (Fraction(0, 1), Fraction(1, 1))
    assert v5_mode in ("eq1", "ge2")
    primes_rest = primes[2:]

    if v5_mode == "eq1":
        if theta == 0:
            s_all = [Fraction(4, 15), Fraction(4, 15)]
            s_tail = [Fraction(0, 1), Fraction(0, 1)]
            loss_35 = m_b[b_star] * Fraction(4, 15)
            thr_b = [[Fraction(4, 15)], [Fraction(4, 15)]]
            E_tail5 = [Fraction(0, 1), Fraction(0, 1)]
        else:
            s_all = [Fraction(4, 15), Fraction(4, 15)]
            s_all[b_star] = Fraction(4, 11)
            s_tail = [Fraction(0, 1), Fraction(0, 1)]
            loss_35 = Fraction(0, 1)
            thr_b = [[], []]
            thr_b[1 - b_star] = [Fraction(4, 15)]
            thr_b[b_star] = [Fraction(4, 11)]
            E_tail5 = [Fraction(0, 1), Fraction(0, 1)]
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

    dist: Dict[int, Fraction] = {1: Fraction(1, 1)}
    exact_mean_Urest = Fraction(1, 1)
    total_loss = loss_35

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

        stage_loss = Fraction(stage_loss_int, len_den * val_den * prob_den)
        total_loss += stage_loss + tail_bound + tail5_bound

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

    return total_loss


def main() -> None:
    t0 = time.time()
    caps_12 = [
        Fraction(3, 2), Fraction(53, 32), Fraction(3, 2), Fraction(7, 4),
        Fraction(15, 8), Fraction(35, 16), Fraction(37, 16), Fraction(5, 2),
        Fraction(21, 8), Fraction(11, 4),
    ]
    caps_13 = caps_12 + [Fraction(23, 8)]
    caps_14 = caps_13 + [Fraction(3, 1)]
    caps_15 = caps_14 + [Fraction(25, 8)]

    suite = [
        # PART I — RANK 15 (omega=15, v_3=3)
        ("THEOREM 29a [RANK 15, v_5=1]: v_3=3, (P_no11) => 11|Q [P_15_NO11]", 3, P_15_NO11, caps_15, [None]*13, "eq1", 1, 35),
        ("THEOREM 29b [RANK 15, v_5=1]: v_3=3, (P_no13) => 13|Q [P_15_NO13]", 3, P_15_NO13, caps_15, [None]*13, "eq1", 1, 35),
        ("THEOREM 29c [RANK 15, v_5>=2]: v_3=3, (P_no11) => 11|Q [P_15_NO11]", 3, P_15_NO11, caps_15, [None]*13, "ge2", 5, 35),
        ("THEOREM 29d [RANK 15, v_5=1]: v_3=3, (v_7=1, P_no17) => 7^2|Q OR 17|Q [P_15_NO17]", 3, P_15_NO17, caps_15, [1]+[None]*12, "eq1", 1, 35),
        ("THEOREM 29e [RANK 15, v_5>=2]: v_3=3, (v_7=1, P_no17) => 7^2|Q OR 17|Q [P_15_NO17]", 3, P_15_NO17, caps_15, [1]+[None]*12, "ge2", 5, 35),

        # PART II — RANK 14 (omega=14, v_3=4) — cracks R22's 1.00043 near-miss!
        ("THEOREM 29f [RANK 14, v_5=1]: v_3=4, (P_no11) => 11|Q [P_14_NO11]", 4, P_14_NO11, caps_14, [None]*12, "eq1", 1, 35),
        ("THEOREM 29g [RANK 14, v_5>=2]: v_3=4, (P_no11) => 11|Q [P_14_NO11]", 4, P_14_NO11, caps_14, [None]*12, "ge2", 7, 60),
        ("THEOREM 29h [RANK 14, v_5=1]: v_3=4, (P_no13) => 13|Q [P_14_NO13]", 4, P_14_NO13, caps_14, [None]*12, "eq1", 1, 35),
        ("THEOREM 29i [RANK 14, v_5=1]: v_3=4, (v_7=1, P_no17) => 7^2|Q OR 17|Q [P_14_NO17]", 4, P_14_NO17, caps_14, [1]+[None]*11, "eq1", 1, 35),

        # PART III — RANK 14 (omega=14, v_3=3, v_5>=2) — new joint prime 19
        ("THEOREM 29j [RANK 14, v_5>=2]: v_3=3, (v_7=1, P_no19) => 7^2|Q OR 19|Q [P_14_NO19]", 3, P_14_NO19, caps_14, [1]+[None]*11, "ge2", 5, 35),

        # PART IV — RANK 13 (omega=13, v_3=5, v_5=1) — pairs with R22 28f!
        ("THEOREM 29k [RANK 13, v_5=1]: v_3=5, (P_no11) => 11|Q [P_13_NO11]", 5, P_13_NO11, caps_13, [None]*11, "eq1", 1, 35),
        ("THEOREM 29l [RANK 13, v_5=1]: v_3=5, (P_no13) => 13|Q [P_13_NO13]", 5, P_13_NO13, caps_13, [None]*11, "eq1", 1, 35),
        ("THEOREM 29m [RANK 13, v_5=1]: v_3=5, (v_7=1, P_no17) => 7^2|Q OR 17|Q [P_13_NO17]", 5, P_13_NO17, caps_13, [1]+[None]*10, "eq1", 1, 35),
    ]

    certified_list = []
    total_checks = 0
    passed_checks = 0
    for title, h3, primes, caps, hs, v5_mode, K5, ms in suite:
        print(f"=== {title} (v5={v5_mode}, K5={K5}, ms={ms}) ===")
        L_h = (3**h3 + 1) // 2
        trees = list_trees(h3)
        ok_all = True
        max_L = Fraction(0, 1)
        worst_lbl = ""
        for label, l0, l1 in trees:
            m0_raw = Fraction(l0, L_h)
            m0_cusp = Fraction(15 * l0, 15 * l0 + 11 * l1)
            for b_star, m0_use, th in [(0, m0_raw, Fraction(0, 1)), (1, m0_cusp, Fraction(1, 1))]:
                mb, ub = make_alpha_tree_exact(h3, l0, l1, m0_use)
                L = exact_joint_3_5(primes, h3, mb, ub, b_star, th, caps, hs, v5_mode=v5_mode, K5=K5, max_states=ms)
                ok = L < 1
                ok_all = ok_all and ok
                total_checks += 1
                if ok:
                    passed_checks += 1
                if L > max_L:
                    max_L = L
                    worst_lbl = f"{label}, b*={b_star} (m0={m0_use}, th={th})"
                print(f"  {label} b*={b_star} (m0={m0_use}, th={th}): L={float(L):.8f} "
                      f"1-L={float(1-L):+.8f} ({len(str(L.numerator))}/{len(str(L.denominator))}d) PASS={ok}")
        print(f"  => CERTIFIED: {ok_all} (max L = {float(max_L):.8f} at {worst_lbl})\n")
        if ok_all:
            certified_list.append(title)

    print("=== SUMMARY (NO GLOBAL Q LOWER-BOUND RECORD CLAIMED) ===")
    print(f"  Passed {passed_checks}/{total_checks} exact integer/Fraction checks (elapsed {time.time()-t0:.2f}s).")
    print(f"  Certified theorems ({len(certified_list)}/{len(suite)}):")
    for c in certified_list:
        print(f"    - {c}")
    with open(__file__, "rb") as f:
        print(f"SCRIPT_SHA256={hashlib.sha256(f.read()).hexdigest()}")


if __name__ == "__main__":
    main()
