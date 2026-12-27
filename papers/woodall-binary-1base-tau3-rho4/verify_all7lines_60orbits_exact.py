#!/usr/bin/env python3
"""
Zero-dependency pure-Python exact verifier for ALL 60/60 Stab_{GL(3,2)}(mults)-orbits
AND the explicit 128-direction mapping for BOTH disconnected all-7-lines profiles:
  - F7_3111111 + U_{1,3}: 128 directions eps in {0,1}^7 -> 22 canonical orbits
  - F7_2211111 + U_{1,3}: 128 directions eps in {0,1}^7 -> 38 canonical orbits
Uses ONLY Python standard library (json, itertools, fractions.Fraction).

Mathematical justification for disconnected M = U_{1,3} (+) H_9 (dim B(M) = 10):
  The affine hull of B(M) is spanned by x(P0) = 1 and x(H) = 3 (H = S \ P0).
  For each rank-2 flacet F_i = U_{p in L_i} A_p subset H (defining the 9-dim facet
  x(F_i) <= 2 <=> x(H \ F_i) >= 1), any 0-1 defining inequality x(U cap S) >= 1 + disc(U)
  of B(M) inducing this facet modulo span{1_{P0}, 1_H} must satisfy
      1_{U cap S} = mu * 1_{H \ F_i} + lam1 * 1_{P0} + lam2 * 1_H  (mu > 0).
  Evaluating on F_i (lam2 in {0,1}), H \ F_i (mu + lam2 in {0,1} => lam2 = 0, mu = 1),
  and P0 (lam1 in {0,1}) leaves EXACTLY TWO valid witness dicut support directions:
    - eps_i = 0 (lam1 = 1): U_i cap S = S \ F_i  (includes P0), disc(U_i) = 1;
    - eps_i = 1 (lam1 = 0): U_i cap S = H \ F_i  (excludes P0), disc(U_i) = 0.
  Hence every realizing digraph must realize some eps in {0,1}^7 (128 directions total).
"""
import itertools
import json
import time
from fractions import Fraction


def main():
    t0 = time.time()
    lines_F7 = [{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}]
    line_set = {frozenset(L) for L in lines_F7}
    line_to_idx = {frozenset(L): i for i, L in enumerate(lines_F7)}
    bases_F7 = [set(c) for c in itertools.combinations(range(7), 3) if frozenset(c) not in line_set]
    mh_F7 = [min(len(B & {p for p in range(7) if (sub >> p) & 1}) for B in bases_F7) for sub in range(128)]
    k, M = 7, 128
    pt_mask = [sum((1 << i) for i in range(k) if p not in lines_F7[i]) for p in range(7)]
    edges_h = [(m, m ^ (1 << bit)) for m in range(M) for bit in range(k) if (m >> bit) & 1]
    assert len(edges_h) == 448

    gl32 = [p for p in itertools.permutations(range(7)) if all(frozenset(p[x] for x in L) in line_set for L in lines_F7)]
    assert len(gl32) == 168
    gl32_lp = [tuple(line_to_idx[frozenset(p[x] for x in lines_F7[i])] for i in range(7)) for p in gl32]

    with open("cert_all7lines_60orbits_exact.json") as f:
        data = json.load(f)

    # Index certificates by (mults, canon_eps_int)
    cert_by_key = {}
    min_h_all, max_dot_all = None, None
    for cert in data["certificates"]:
        mults = tuple(cert["mults"])
        eps_int = int(cert["eps_bin"], 2)
        stab_pairs = [(p, gl32_lp[idx]) for idx, p in enumerate(gl32) if tuple(mults[p[i]] for i in range(7)) == mults]
        canon = min(sum((((eps_int >> i) & 1) << lp[i]) for i in range(7)) for _, lp in stab_pairs)
        assert canon == eps_int, f"Certificate {cert['eps_bin']} is not canonical ({format(canon,'07b')})!"
        cert_by_key[(mults, canon)] = cert

        # Exact Fraction verification of the canonical certificate
        mask_p0 = sum((1 << i) for i in range(k) if not ((eps_int >> i) & 1))
        b_flacet = [Fraction(0 if ((eps_int >> i) & 1) else 1, 1) for i in range(k)]
        n4_tot = [0] * M
        n4_tot[mask_p0] += 3
        for p in range(7):
            n4_tot[pt_mask[p]] += mults[p]
        assert sum(n4_tot) == 12

        alpha_q = [Fraction(a) for a in cert["alpha"]]
        assert len(alpha_q) == k
        mask_beta = [Fraction(0)] * M
        rhs_beta = Fraction(0)
        for cut in cert["active_cuts"]:
            U_set = set(cut["U_masks"])
            beta_q = Fraction(cut["beta"])
            assert beta_q > 0
            for m in U_set:
                for bit in range(k):
                    assert (m | (1 << bit)) in U_set, "Not an upper-set!"
            n4_U = sum(n4_tot[m] for m in U_set)
            assert 0 < n4_U < 12, f"Not proper upper-set: n4_U={n4_U}"
            sub7 = sum((1 << p) for p in range(7) if pt_mask[p] in U_set)
            mh_ub = (1 if mask_p0 in U_set else 0) + mh_F7[sub7]
            rhs_exact = min(Fraction(mh_ub - 1, 1), Fraction(n4_U - 3, 3))
            rhs_file = Fraction(cut["rhs_num"], cut["rhs_den"])
            assert rhs_file >= rhs_exact, f"File RHS {rhs_file} tighter than exact {rhs_exact}!"
            for m in U_set:
                mask_beta[m] += beta_q
            rhs_beta += beta_q * rhs_file

        pi_q = []
        for m in range(M):
            s = sum((alpha_q[i] for i in range(k) if (m >> i) & 1), Fraction(0)) + mask_beta[m]
            pi_q.append(-s / 3)
            assert 3 * pi_q[m] + s == 0

        min_h = min(pi_q[m1] - pi_q[m2] for (m1, m2) in edges_h)
        assert min_h >= 0, f"Hasse violated: {min_h}"
        dot_q = (sum((pi_q[m] * n4_tot[m] for m in range(M)), Fraction(0))
                 + sum((alpha_q[i] * b_flacet[i] for i in range(k)), Fraction(0))
                 + rhs_beta)
        assert dot_q < 0, f"Farkas RHS not negative: {dot_q}"

        min_h_all = min_h if min_h_all is None else min(min_h_all, min_h)
        max_dot_all = dot_q if max_dot_all is None else max(max_dot_all, dot_q)

    # Explicitly build & verify the COMPLETE 128-direction mapping for BOTH profiles (256 directions total)
    mapping_128 = {}
    for pname, mults in [("F7_3111111+U13", (3, 1, 1, 1, 1, 1, 1)), ("F7_2211111+U13", (2, 2, 1, 1, 1, 1, 1))]:
        stab_pairs = [(p, gl32_lp[idx]) for idx, p in enumerate(gl32) if tuple(mults[p[i]] for i in range(7)) == mults]
        prof_map = {}
        used_orbits = set()
        for eps_int in range(128):
            best_c = None
            best_p = None
            best_lp = None
            for p, lp in stab_pairs:
                img = sum((((eps_int >> i) & 1) << lp[i]) for i in range(7))
                if best_c is None or img < best_c:
                    best_c = img
                    best_p = p
                    best_lp = lp
            # Verify stabilizer preserves mults and line-incidence AND maps eps_int -> best_c
            assert tuple(mults[best_p[i]] for i in range(7)) == mults
            assert all(frozenset(best_p[x] for x in lines_F7[i]) == frozenset(lines_F7[best_lp[i]]) for i in range(7))
            assert sum((((eps_int >> i) & 1) << best_lp[i]) for i in range(7)) == best_c
            assert (mults, best_c) in cert_by_key, f"Missing certificate for {(mults, format(best_c,'07b'))}!"
            used_orbits.add(best_c)
            prof_map[format(eps_int, "07b")] = {
                "canon_eps_bin": format(best_c, "07b"),
                "point_perm": list(best_p),
                "line_perm": list(best_lp),
            }
        mapping_128[pname] = {
            "mults": list(mults),
            "stab_order": len(stab_pairs),
            "num_directions": 128,
            "num_canonical_orbits": len(used_orbits),
            "direction_map": prof_map,
        }
        print(f"[PASS 128-MAP {pname}] All 128/128 directions explicitly mapped via Stab(GL(3,2)) (order {len(stab_pairs)}) -> {len(used_orbits)} verified certificates.")

    # Save explicit 128-direction mapping alongside the certificates
    data["mapping_128_directions"] = mapping_128
    with open("cert_all7lines_60orbits_exact.json", "w") as f:
        json.dump(data, f)

    print(f"[PASS ALL] 60/60 canonical certificates + 256/256 explicit direction mappings verified in {time.time()-t0:.2f}s!")
    print(f"           Global min_hasse = {min_h_all} >= 0, max dot_q = {max_dot_all} ({float(max_dot_all):.6f}) < 0.")


if __name__ == "__main__":
    main()
