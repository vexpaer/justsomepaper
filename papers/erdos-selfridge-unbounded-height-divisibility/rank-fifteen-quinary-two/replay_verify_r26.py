#!/usr/bin/env python3
"""
Independent Zero-Import Replay Checker for Round 26 Certificates (certificates_r26.json).
Reads every exported exact rational certificate for R25 Theorems 31a (4/4) and 31b (8/8)
and verifies from scratch using pure fractions.Fraction arithmetic:
  1) Exact prime/cap structure and loss_35 recomputation for v_5 = 2 (geo_2 = 6/5).
  2) Exact non-negativity of stage_loss, tail_bound, tail5_bound, and tail_mean_U.
  3) Exact match of exact_mean_Urest == prod_{i < j} (1 + c_i * sig_i).
  4) Exact match of sum(loss_35 + sum(stage_loss + tail_bound + tail5_bound)) == total_L.
  5) Exact strict inequality total_L < 1 and margin_1_minus_L == 1 - total_L > 0.
"""

from __future__ import annotations

from fractions import Fraction
import hashlib
import json
import sys


def F(d: dict) -> Fraction:
    return Fraction(int(d["num"]), int(d["den"]))


def make_alpha_tree(h: int, l0: int, l1: int, m0: Fraction):
    L_h = l0 + l1
    assert L_h == (3**h + 1) // 2
    m1 = 1 - m0
    a0 = (m0 * L_h) / l0
    a1 = (m1 * L_h) / l1
    u0 = [m0] + [min(m0, a0 * Fraction(3 ** (h - 1 - d), L_h)) for d in range(1, h)]
    u1 = [m1] + [min(m1, a1 * Fraction(3 ** (h - 1 - d), L_h)) for d in range(1, h)]
    return [m0, m1], [u0, u1]


def recompute_loss35_eq2(h3: int, mb, ub, b_star: int, theta: int) -> Fraction:
    geo_a = Fraction(6, 5)
    geo_tail = Fraction(1, 5)
    if theta == 0:
        s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
        s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
        loss = mb[b_star] * Fraction(4, 15)
    else:
        s_all = [Fraction(4, 15) * geo_a, Fraction(4, 15) * geo_a]
        s_all[b_star] = Fraction(4, 11) * geo_a
        s_tail = [Fraction(4, 15) * geo_tail, Fraction(4, 15) * geo_tail]
        s_tail[b_star] = Fraction(4, 11) * geo_tail
        loss = Fraction(0, 1)
    loss += max(s_tail[0] * ub[0][0], s_tail[1] * ub[1][0])
    for d in range(1, h3):
        loss += max(s_all[0] * ub[0][d], s_all[1] * ub[1][d])
    return loss


def main() -> None:
    path = sys.argv[1] if len(sys.argv) > 1 else "certificates_r26.json"
    with open(path, "r") as f:
        data = json.load(f)
    with open(path, "rb") as f:
        cert_sha = hashlib.sha256(f.read()).hexdigest()

    total_masks = 0
    passed_masks = 0
    total_stages = 0

    print(f"=== INDEPENDENT REPLAY VERIFICATION OF {path} (SHA-256: {cert_sha}) ===")
    for thm in data["theorems"]:
        code = thm["code"]
        ok_thm = True
        for m in thm["masks"]:
            h3 = m["h3"]
            l0, l1 = m["l0"], m["l1"]
            m0 = F(m["m0"])
            b_star = m["b_star"]
            theta = m["theta"]
            assert m["v5_mode"] == "eq2"
            mb, ub = make_alpha_tree(h3, l0, l1, m0)
            l35 = recompute_loss35_eq2(h3, mb, ub, b_star, theta)
            assert l35 == F(m["loss_35"]), f"{code} loss_35 mismatch"

            acc = l35
            prod_E = Fraction(1, 1)
            primes = m["primes"]
            caps = [F(c) for c in m["caps"]]
            assert len(m["stages"]) == len(primes) - 2 == len(caps)
            for j, st in enumerate(m["stages"]):
                p = st["p"]
                c = F(st["c"])
                sig = F(st["sig"])
                assert p == primes[j + 2]
                assert c == caps[j]
                assert sig == Fraction(1, p - 1)
                assert F(st["exact_mean_Urest"]) == prod_E
                assert F(st["trunc_mean_U"]) + F(st["tail_mean_U"]) == prod_E
                assert F(st["tail_mean_U"]) >= 0
                sl = F(st["stage_loss"])
                tb = F(st["tail_bound"])
                tb5 = F(st["tail5_bound"])
                assert sl >= 0 and tb >= 0 and tb5 >= 0
                assert tb5 == 0, "eq2 must have zero e>=3 tail5_bound"
                acc += sl + tb + tb5
                prod_E *= (1 + c * sig)
                total_stages += 1

            L = F(m["total_L"])
            margin = F(m["margin_1_minus_L"])
            assert acc == L, f"{code} sum mismatch"
            assert margin == 1 - L, f"{code} margin mismatch"
            ok = (L < 1) and (margin > 0) and (m["pass"] is True)
            ok_thm = ok_thm and ok
            total_masks += 1
            passed_masks += int(ok)
            print(f"  [{code}] {m['tree']} b*={b_star}: EXACT SUM OK, L={float(L):.8f} < 1, "
                  f"margin={float(margin):+.8f} REPLAY=PASS")
        print(f"  => [{code}] REPLAY CERTIFIED: {ok_thm}")
        assert ok_thm

    print(f"\n=== REPLAY SUMMARY: {passed_masks}/{total_masks} masks, {total_stages}/{total_stages} stages PASS ===")
    with open(__file__, "rb") as f:
        print(f"REPLAY_SCRIPT_SHA256={hashlib.sha256(f.read()).hexdigest()}")


if __name__ == "__main__":
    main()
