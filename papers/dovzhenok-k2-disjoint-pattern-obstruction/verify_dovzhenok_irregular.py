#!/usr/bin/env python3
"""
Standalone verification script for the K2-disjoint-H obstruction associated with:
Tatiana Dovzhenok, "Totally colored (F, phi)-irregular graphs",
arXiv:2612.05704v1 (Dec. 3, 2026). The exact 2K2 refutation of Problem 1(2)
is prior art (TrureTuring PR #39693); this script checks the fixed witness and
computational consequences of the parameterized extension.

Checks:
1. Exhaustive verification of ALL totally 2-colored simple graphs of order
   n = 2 (12 instances), n = 3 (216 instances), and n = 4 (11,664 instances)
   for F = K_2 ⊔ K_2 with phi|_{K_2^(1)} ≡ 0 and phi|_{K_2^(2)} ≡ 1:
   zero instances are (F, phi)-irregular.
2. Exact factorization identity deg_{K_2 ⊔ H, phi}(v) = deg_{G_1}(v) * N_H
   and equality of two vertices' (F, phi)-degrees for F = K_2 ⊔ P_3 and
   F = K_2 ⊔ K_3 on sampled totally 3-colored graphs of orders n = 5, 6, 7.
3. Positive control: verifies a (P_3, phi)-irregular totally 2-colored
   complete host K_5 (confirming the evaluator detects genuine irregularity).
"""

import itertools
import json
import random
from typing import Dict, List, Set, Tuple


def all_color_iso_subgraphs(
    n_G: int,
    edges_G: Set[Tuple[int, int]],
    vc_G: Tuple[int, ...],
    ec_G: Dict[Tuple[int, int], int],
    n_F: int,
    edges_F: Set[Tuple[int, int]],
    vc_F: Tuple[int, ...],
    ec_F: Dict[Tuple[int, int], int],
) -> Set[Tuple[frozenset, frozenset]]:
    """Return all subgraphs S = (V(S), E(S)) of G color-isomorphic to (F, phi)."""
    adj_G = [[False] * n_G for _ in range(n_G)]
    for u, v in edges_G:
        adj_G[u][v] = adj_G[v][u] = True
    adj_F = [[False] * n_F for _ in range(n_F)]
    for u, v in edges_F:
        adj_F[u][v] = adj_F[v][u] = True

    found: Set[Tuple[frozenset, frozenset]] = set()
    # Backtracking injection iso: V(F) -> V(G)
    used = [False] * n_G
    iso = [-1] * n_F

    def backtrack(idx: int) -> None:
        if idx == n_F:
            # Verify induced edge-preservation & edge colors for all pairs
            # Wait: subgraph S has V(S) = im(iso), E(S) = { {iso(x), iso(y)} : {x,y} in E(F) }
            # Check vertex/edge-color and that no extra edges? No, subgraph isomorphism
            # only requires E(S) <= E(G) and (V(S), E(S)) ~= F!
            e_S = set()
            for x in range(n_F):
                for y in range(x + 1, n_F):
                    if adj_F[x][y]:
                        u, v = iso[x], iso[y]
                        if not adj_G[u][v]:
                            return
                        uv = (min(u, v), max(u, v))
                        if ec_G[uv] != ec_F[(x, y)]:
                            return
                        e_S.add(uv)
            found.add((frozenset(iso), frozenset(e_S)))
            return

        req_c = vc_F[idx]
        for v in range(n_G):
            if not used[v] and vc_G[v] == req_c:
                # Quick partial edge check against already placed vertices
                ok = True
                for prev in range(idx):
                    if adj_F[prev][idx]:
                        u = iso[prev]
                        if not adj_G[u][v]:
                            ok = False
                            break
                        uv = (min(u, v), max(u, v))
                        if ec_G[uv] != ec_F[(prev, idx)]:
                            ok = False
                            break
                if ok:
                    used[v] = True
                    iso[idx] = v
                    backtrack(idx + 1)
                    used[v] = False

    backtrack(0)
    return found


def f_degrees(
    n_G: int,
    edges_G: Set[Tuple[int, int]],
    vc_G: Tuple[int, ...],
    ec_G: Dict[Tuple[int, int], int],
    n_F: int,
    edges_F: Set[Tuple[int, int]],
    vc_F: Tuple[int, ...],
    ec_F: Dict[Tuple[int, int], int],
) -> List[int]:
    subs = all_color_iso_subgraphs(n_G, edges_G, vc_G, ec_G, n_F, edges_F, vc_F, ec_F)
    degs = [0] * n_G
    for vs, _ in subs:
        for v in vs:
            degs[v] += 1
    return degs


def test_exhaustive_k2_k2() -> dict:
    """Test ALL totally 2-colored graphs on n = 2, 3, 4 for F = K_2 ⊔ K_2."""
    n_F = 4
    edges_F = {(0, 1), (2, 3)}
    vc_F = (0, 0, 1, 1)
    ec_F = {(0, 1): 0, (2, 3): 1}

    results = {}
    for n in [2, 3, 4]:
        all_pairs = [(i, j) for i in range(n) for j in range(i + 1, n)]
        total_checked = 0
        irregular_found = 0
        max_distinct_degs = 0

        for edge_mask in range(1 << len(all_pairs)):
            edges_G = {all_pairs[k] for k in range(len(all_pairs)) if (edge_mask >> k) & 1}
            edge_list = sorted(edges_G)
            m_e = len(edge_list)
            for vc in itertools.product([0, 1], repeat=n):
                for ec_tuple in itertools.product([0, 1], repeat=m_e):
                    ec_G = {edge_list[k]: ec_tuple[k] for k in range(m_e)}
                    total_checked += 1
                    degs = f_degrees(n, edges_G, vc, ec_G, n_F, edges_F, vc_F, ec_F)
                    distinct = len(set(degs))
                    if distinct > max_distinct_degs:
                        max_distinct_degs = distinct
                    if distinct == n:
                        irregular_found += 1

        assert irregular_found == 0, f"Unexpected irregular graph at n={n}!"
        results[f"n={n}"] = {
            "total_totally_2colored_graphs": total_checked,
            "irregular_count": irregular_found,
            "max_distinct_f_degrees": max_distinct_degs,
        }
    return results


def test_factorization_and_obstruction_general() -> dict:
    """Verify deg_{K_2 ⊔ H}(v) = deg_{G_1}(v) * N_H on K_2 ⊔ P_3 and K_2 ⊔ K_3."""
    rng = random.Random(20261208)
    families = {
        "K2_disjoint_P3": (
            5,
            {(0, 1), (2, 3), (3, 4)},
            (0, 0, 1, 1, 2),
            {(0, 1): 0, (2, 3): 1, (3, 4): 2},
            3,
            {(0, 1), (1, 2)},
            (1, 1, 2),
            {(0, 1): 1, (1, 2): 2},
        ),
        "K2_disjoint_K3": (
            5,
            {(0, 1), (2, 3), (2, 4), (3, 4)},
            (0, 0, 1, 2, 1),
            {(0, 1): 0, (2, 3): 1, (2, 4): 2, (3, 4): 1},
            3,
            {(0, 1), (0, 2), (1, 2)},
            (1, 2, 1),
            {(0, 1): 1, (0, 2): 2, (1, 2): 1},
        ),
    }

    summary = {}
    for name, (n_F, e_F, vc_F, ec_F, n_H, e_H, vc_H, ec_H) in families.items():
        trials = 100
        for t in range(trials):
            n_G = rng.choice([5, 6, 7])
            edges_G = set()
            ec_G = {}
            for i in range(n_G):
                for j in range(i + 1, n_G):
                    if rng.random() < 0.65:
                        edges_G.add((i, j))
                        ec_G[(i, j)] = rng.choice([0, 1, 2])
            vc_G = tuple(rng.choice([0, 1, 2]) for _ in range(n_G))

            degs = f_degrees(n_G, edges_G, vc_G, ec_G, n_F, e_F, vc_F, ec_F)
            assert len(set(degs)) < n_G, f"{name} unexpectedly irregular!"

            # Compute N_H outside V_1 = {v : vc_G[v] == 0}
            outside_H_subs = [
                (vs, es)
                for (vs, es) in all_color_iso_subgraphs(
                    n_G, edges_G, vc_G, ec_G, n_H, e_H, vc_H, ec_H
                )
                if all(vc_G[w] != 0 for w in vs)
            ]
            N_H = len(outside_H_subs)

            # Check the factorization on every v in V_1 and the two cases of the proof.
            V1 = [v for v in range(n_G) if vc_G[v] == 0]
            if len(V1) <= 1:
                assert all(d == 0 for d in degs), (
                    f"A host with |V1| <= 1 had a nonzero pattern degree: {degs}"
                )
            else:
                assert len({degs[v] for v in V1}) < len(V1), (
                    f"The c1-class degrees were unexpectedly all distinct: {degs}"
                )
                for v in V1:
                    deg_G1 = sum(
                        1
                        for u in V1
                        if u != v
                        and (min(u, v), max(u, v)) in edges_G
                        and ec_G[(min(u, v), max(u, v))] == 0
                    )
                    assert degs[v] == deg_G1 * N_H, (
                        f"Factorization mismatch: {degs[v]} != {deg_G1} * {N_H}"
                    )

        summary[name] = {
            "trials_checked": trials,
            "factorization_verified": True,
            "irregular_found": 0,
        }
    return summary


def test_positive_control() -> dict:
    """Verify a connected (P_3, phi)-irregular graph on n = 5 vertices."""
    n_F = 3
    e_F = {(0, 1), (1, 2)}
    vc_F = (0, 0, 1)
    ec_F = {(0, 1): 0, (1, 2): 1}

    n = 5
    edges_G = {(i, j) for i in range(n) for j in range(i + 1, n)}
    vc = (0, 0, 1, 0, 0)
    ec_G = {
        (0, 1): 0, (0, 2): 1, (0, 3): 0, (0, 4): 0,
        (1, 2): 1, (1, 3): 1, (1, 4): 0,
        (2, 3): 0, (2, 4): 1,
        (3, 4): 1,
    }
    # Deterministic search over edge colorings on K_5 with vc=(0,0,1,0,0)
    edge_list = sorted(edges_G)
    for ec_tuple in itertools.product([0, 1], repeat=len(edge_list)):
        ec_cand = {edge_list[k]: ec_tuple[k] for k in range(len(edge_list))}
        degs = f_degrees(n, edges_G, vc, ec_cand, n_F, e_F, vc_F, ec_F)
        if len(set(degs)) == n:
            return {
                "F": "P3_connected",
                "n": n,
                "edges": [list(e) for e in edge_list],
                "vColors": list(vc),
                "eColors": list(ec_tuple),
                "f_degrees": degs,
            }
    raise AssertionError("Positive control not found")


def main() -> None:
    res_exhaustive = test_exhaustive_k2_k2()
    res_factor = test_factorization_and_obstruction_general()
    res_pos = test_positive_control()

    cert = {
        "paper": "Tatiana Dovzhenok, Totally colored (F, phi)-irregular graphs, arXiv:2612.05704v1",
        "problem_status": "The universal sufficient condition in Problem 1(2) was already refuted in prior work (TrureTuring issue #39677 / PR #39693, 2026-12-04).",
        "new_result": "Parameterized obstruction for every F = K_2 disjoint union H with monochromatic c1 on K2 and no H-vertex colored c1.",
        "new_result_priority": "Provisional; exact 2K2 refutation is prior art.",
        "prior_art": "https://github.com/the-omega-institute/trureturing/pull/39693",
        "counterexample": "F = K_2 disjoint union K_2, first component all color 0, second component all color 1",
        "exhaustive_k2_k2": res_exhaustive,
        "general_k2_disjoint_H_factorization": res_factor,
        "positive_control_connected_P3": res_pos,
        "all_checks_passed": True,
    }
    with open("certificate_dovzhenok_irregular.json", "w") as f:
        json.dump(cert, f, indent=2)

    print("ALL VERIFICATION CHECKS PASSED:")
    print(json.dumps(cert, indent=2))


if __name__ == "__main__":
    main()
