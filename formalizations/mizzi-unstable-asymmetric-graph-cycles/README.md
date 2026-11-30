# A Pure Lean 4 Formalization of Mizzi's Unstable Asymmetric Graph Cycle Conjecture

**Author:** Ximing Wang (`vexpaer@gmail.com`)

A complete, `sorry`-free, Mathlib-free Lean 4 formalization of Russell Mizzi's revised conjecture that every unstable asymmetric graph contains both (C_k) and (C_{2k}) for some odd (k), together with a vertex-disjoint strengthening and a connectedness-necessity example.

This directory is a **formalization**. The underlying mathematical proof is **not first**.

## Credit for the prior proof

The same conjecture, with the same core mechanism (odd-prime-order inverse TF pair, independent moved orbits, non-bipartite moved-orbit quotient, reflection matchings, lift of an odd quotient cycle to (C_k) and (C_{2k}), and the stronger ((p-1)/2) disjoint copies of (C_{2k})), was already publicly outlined on 30 October 2026:

- The Omega Institute / [trureturing Issue #24285](https://github.com/the-omega-institute/trureturing/issues/24285), *Open problem (preregistration): prove Mizzi’s unnumbered Section 7 Conjecture, second assertion (arXiv:2603.27559v3)… (Proved)*, opened by [ElonSG](https://github.com/ElonSG) at 2026-10-30 15:58:21 UTC (still open; no later comments).
- Supporting computational checks: [trureturing-experiments commit 3fea4c04](https://github.com/the-omega-institute/trureturing-experiments/commit/3fea4c04eda30c60dfde4b73d1e688387ddfa81b), 2026-10-30 15:45:57 UTC.

The contribution here is the Lean 4 formalization and the accompanying manuscript, not a first mathematical proof of the conjecture.

## Lean formalization priority

A first-publication review on 1 December 2026 (Asia/Shanghai) did not find an earlier complete Lean proof of the same main theorems. Issue #24285 records definitions and the claim, and planned a module path that was not present; no later Lean proof was found in that repository. A related Left to Solve formalization ([PR #55943](https://github.com/lefttosolve2/open-math-agents/pull/55943), [review issue #162677](https://github.com/lefttosolve2/open-math-agents/issues/162677)) covers already-proved construction theorems from Mizzi's paper, not the (C_k)/(C_{2k}) existence conjecture.

This Lean-first assessment is **provisional**.

## Source of the conjecture

Russell Mizzi, *Lifting and Folding: A Framework for Unstable Graphs and TF-Cousins*, [arXiv:2603.27559v4](https://arxiv.org/abs/2603.27559), 16 November 2026, abstract and Section 7. An earlier version without the asymmetry restriction was refuted by P. R. Srivastava, [arXiv:2608.15281](https://arxiv.org/abs/2608.15281), 14 August 2026. Ingredients of the argument also appear in Lauri–Mizzi–Scapellato (2011, 2019) and Bychawski (2024).

## Formalized theorems

| Lean theorem | Statement |
| --- | --- |
| `UnstableAsymmetricCycles.mizzi_conjecture_tf` | Every finite asymmetric simple graph admitting a nontrivial two-fold automorphism ((\alpha,\beta)) ((\alpha\neq\beta)) contains an odd simple cycle (C_k) ((k\ge 3)) and a **vertex-disjoint** simple cycle (C_{2k}). |
| `UnstableAsymmetricCycles.mizzi_conjecture_cdc` | Every finite connected, asymmetric, unstable simple graph contains an odd simple cycle (C_k) and a **vertex-disjoint** simple cycle (C_{2k}). |
| `UnstableAsymmetricCycles.disconnected_necessity_T7_K1` | Connectedness cannot be omitted: the 8-vertex forest (T_7\dot\cup K_1) is asymmetric and acyclic, yet unstable. |

**Scope note.** The prior outline and the manuscript also discuss ((p-1)/2) pairwise vertex-disjoint copies of (C_{2k}). The Lean main theorems formalize existence of at least one disjoint pair (C_k\sqcup C_{2k}), not that stronger counting statement.

## Verification

- Toolchain: `leanprover/lean4:v4.36.0` (no Mathlib dependency).
- Independently checked on 2026-12-01 (Asia/Shanghai): `lake build` exit 0, zero `sorry`/`admit`, no custom `axiom`/`opaque`.
- Axiom audit of the three main theorems: `[propext, Classical.choice, Quot.sound]`.

[![Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mizzi-unstable-asymmetric-graph-cycles-lean.yml/badge.svg)](https://github.com/vexpaer/justsomepaper/actions/workflows/mizzi-unstable-asymmetric-graph-cycles-lean.yml)

```bash
git clone https://github.com/vexpaer/justsomepaper
cd justsomepaper/formalizations/mizzi-unstable-asymmetric-graph-cycles
lake build
lake env lean Audit.lean
# optional computational checks (the p=5 / 20-vertex case may be slow):
python3 verify_mizzi_asymmetric.py
```

## Manuscript

The original English LaTeX manuscript is preserved in [`paper/Mizzi_Unstable_Asymmetric_Graph_Cycles_Proof.tex`](paper/Mizzi_Unstable_Asymmetric_Graph_Cycles_Proof.tex). Historical manuscript wording may still describe the work as a proof of the conjecture; the priority assessment above supersedes that framing.

Generative AI was used substantially in the proof development and formalization.
