# Bartier et al. Question 4.1 — Lean formalization

**Mathematical priority: not first resolution. Lean priority: provisional first complete formalization.**

Original problem: Bartier, Bénéteau, Bonamy, La and Narboni, *A note on deterministic zombies*, Discrete Applied Mathematics 301 (2021), 65–68, [arXiv:2008.03587](https://arxiv.org/abs/2008.03587). A prior publicly documented [59-vertex cactus counterexample](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/main/verification_astra/SUMMARY.md) already disproves Question 4.1 (problem ID `2008.03587__00`). The present independent 10-vertex base graph is a smaller explicit witness, not claimed to be globally minimal or the first mathematical solution. The original manuscript predates this priority correction; its claim of no earlier solution is superseded here.

## Formal scope

- `ZombiePendant.FinGraph.zombiesWin_addPendant`: monotonicity for single-leaf attachment (iterable).
- `ZombiePendant.FinGraph.zombiesWin_one_iff_addPendant`: invariance of one-zombie winnability.
- `ZombiePendant.Counterexample.bartier_et_al_question_4_1_disproved`: a finite connected graph and one leaf attachment, with base graph winning with three but not two zombies, extension winning with two but not one. The game allows choice of geodesic steps; it is not restricted to a fixed tie-breaking policy.

Gemini reports Lean 4.36.0 build success, zero sorry and standard axioms only. Independent Python reproduction on 2026-12-01 passed (258 safe states, base number 3, extension number 2). [Collection CI](https://github.com/vexpaer/justsomepaper/actions/workflows/bartier-deterministic-zombies-pendant-lean.yml) separately replays Lean and audits axioms. No earlier equivalent complete Lean proof found in the 2026-12-01 literature and code search; priority remains provisional.

## Artifacts and reproduction

- [Original manuscript PDF](paper/manuscript.pdf), [TeX](paper/manuscript.tex), [unchanged original ZIP](original.zip).
- Original raw Lean modules, Python and manuscripts imported byte-for-byte; Lean project files taken from the original ZIP. `cd lean && lake build`; from the project root, `python3 verify.py`.
- [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/bartier-deterministic-zombies-pendant-v1.0.0) is published by CI after successful verification.

AI-assisted research and formalization by Vexpaer & many AI; attribution to earlier mathematics is retained above.
