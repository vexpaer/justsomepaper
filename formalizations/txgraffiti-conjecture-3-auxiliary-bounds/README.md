# TxGraffiti Conjecture 3 — auxiliary bounds and selected families

**Author:** Ximing Wang  
**Status:** Lean-only scoped formalization. Mathematical priority is not claimed. The exact auxiliary package is a **provisional first Lean formalization** based on targeted public code searches; this is not a Lean proof or disproof of TxGraffiti Conjecture 3 itself.

**Release:** [v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/txgraffiti-conjecture-3-auxiliary-bounds-v1.0.0) · **CI:** [Lean verification](https://github.com/vexpaer/justsomepaper/actions/workflows/txgraffiti-conjecture-3-auxiliary-lean.yml) — [runs #1–#3 passed](https://github.com/vexpaer/justsomepaper/actions/runs/49019990028).

## Scope

This project formalizes a collection of auxiliary results for finite simple graphs:

1. **Regular-graph saturation lower bound**
   \[
   (4r-2)\,\mu^*(G)\geq rn
   \]
   for an (r)-regular graph on (n) vertices.
2. **Independent-domination upper bound**
   \[
   i(G)\leq n-\mu^*(G).
   \]
3. The half-matching threshold, the (1)-regular case, individual cycle graphs, disjoint-union closure, complete graphs, complete bipartite graphs, and a Petersen-graph witness.

Core Lean declarations include:

- `SimpleGraph.saturation_lower_bound`
- `SimpleGraph.indepDom_le_sub_saturation`
- `SimpleGraph.tx_graffiti_3_of_half_le_saturation`
- `SimpleGraph.tx_graffiti_3_regular_one`
- `SimpleGraph.cycleGraph_tx_graffiti_3`
- `SimpleGraph.disjointUnion_tx_graffiti_3`
- `SimpleGraph.completeGraph_tx_graffiti_3`
- `SimpleGraph.completeBipartite_tx_graffiti_3`
- `SimpleGraph.petersen_tx_graffiti_3`
- `SimpleGraph.petersen_saturation_eq_three`

## Prior mathematical results and priority

**The regular-graph lower bound is prior mathematics.** Caro, Davila, Henning and Pepper proved the stronger minimum-degree/maximum-degree inequality
[
\mu^*(G)\geq \frac{\delta n}{2(\Delta+\delta-1)}
]
in Theorem 9 of [arXiv:2104.01092](https://arxiv.org/abs/2104.01092) (2021 preprint; published in *Australasian Journal of Combinatorics* 84(2), 258–274 (2022)). The displayed regular-graph inequality is its specialization \\(\delta=\Delta=r\\).

The independent-domination bound is also not claimed as new mathematics: it follows from
[
i(G)\leq\alpha(G)\leq n-\nu(G)\leq n-\mu^*(G),
]
where \\(\nu(G)\\) is the maximum matching number. The formalization gives a direct independent-extension proof.

### The original conjecture has already been refuted

TxGraffiti Conjecture 3 asserts (i(G)\leq\mu^*(G)) for every finite regular graph of positive degree. This statement is false. The public [counterexample repository](https://github.com/HirotadaIwane/independent-domination-counterexample) records connected cubic counterexamples, including 50-vertex graphs with
[
i(G)=16>15=\mu^*(G).
]
A separate Lean formal disproof was merged in [Left to Solve PR #1190](https://github.com/lefttosolve2/open-math-agents/pull/1190) on 2026-11-27. This project does not contain that counterexample proof and does not resolve the conjecture.

The earlier Lean disproof is prior work on the same conjecture, but it is not an equivalent formalization of the auxiliary bounds listed above. Targeted exact-identifier searches found no prior Lean artifact for this precise auxiliary package; the Lean-priority assessment therefore remains provisional.

## Formalization coverage and limitations

The original manuscript is preserved unchanged under `paper/`. Its priority statements need the correction in [paper/ERRATA.md](paper/ERRATA.md).

- The Lean cycle results prove the required inequality for each cycle graph. They do **not** prove the exact identity (i(C_m)=\lceil m/3\rceil).
- The Petersen formalization proves a size-three independent-dominating witness and \\(\mu^*(P)=3\\). It does **not** prove (i(P)=3).
- The Lean development proves the inequality for cycle graphs and closure under disjoint unions. It does **not** formalize the classification theorem that every finite 2-regular graph is a disjoint union of cycles.
- The finite Python checks are sanity checks on the stated finite ranges, not a proof of the universal conjecture.

## Reproducing the Lean build

The original archive is preserved at `lean/txgraffiti_3_lean.tar.gz`. It contains the Lean 4.36.0 Init-only Lake project.

```bash
cd lean
tar -xzf txgraffiti_3_lean.tar.gz
cd txgraffiti_3_lean
lake build
lake env lean TxGraffiti3/Main.lean
```

The supplied report states that Gemini completed the Lean build. The archive contains no `sorry`, `admit` or custom `axiom` declarations; `TxGraffiti3/Main.lean` audits the main declarations with `#print axioms`. The repository CI independently replays the build and axiom audit.

The original Python verifier is in `scripts/verify_txgraffiti_3.py`; it passed all 4/4 test suites in the migration check.

## Preserved source files

The original PDF and TeX are retained byte-for-byte in `paper/`; the Python verifier and Lean archive are retained under `scripts/` and `lean/`. Their SHA-256 hashes are recorded in [SHA256SUMS](SHA256SUMS).

- [Original Drive folder](https://drive.google.com/drive/folders/1nCEWUCqTHYUUaauEbljY2Y7Yl3l9bOBS)
- [Original PDF](https://drive.google.com/file/d/19rqKdTYD41TES5LNAlfdNeSJufBVHDpe/view)
- [Original TeX](https://drive.google.com/file/d/1HAc6IH4WXdrvUVHZMYBSTZBSmB4Ig062/view)
- [Python verifier](https://drive.google.com/file/d/1I16b74W3MLBcwA0oKlEVpNeWT77jrrXy/view)
- [Lean archive](https://drive.google.com/file/d/1mymeJ32gsE20YzbYP2L-Bsw67oX2yLAL/view)
