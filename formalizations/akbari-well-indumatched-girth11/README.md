# Girth-11 well-indumatched graph characterization — Lean 4

Independent formalization by Vexpaer & many AI. **Prior mathematical result, provisional first Lean formalization.**

## Prior work and priority

Akbari, Ekim, Ghodrati and Zare posed Conjecture 4.1 in [arXiv:1903.03197](https://arxiv.org/abs/1903.03197) (2019 preprint; AJC 85(1), 61–81, 2023). Finbow, Hartnell and Plummer, Discrete Applied Mathematics 321 (2022), 261–271, [DOI 10.1016/j.dam.2022.06.041](https://doi.org/10.1016/j.dam.2022.06.041) had already settled the conjecture; their characterization covers girth at least 8. [Büyükçolak–Gözüpek–Özkan (2025)](https://doi.org/10.1016/j.dam.2024.09.018) confirms the prior result. This repository does not claim the first mathematical proof. The original manuscript's novelty assertion was incorrect and is not republished here.

Priority review (2026-12-03): literature and GitHub searches found no earlier equivalent Lean formalization (keywords: well-indumatched, well-indumatchable, WellIndumatched, WellIndumatchedGirth11, akbari_conjecture_4_1). Provisional only.

## Formal result

For every finite simple graph on Fin n, connectedness, girth exactly 11 and equality of cardinalities of all maximal induced matchings are equivalent to graph isomorphism to C11. Main theorems: `WellIndumatchedGirth11.SimpleGraph.akbari_conjecture_4_1` and `WellIndumatchedGirth11.SimpleGraph.akbari_conjecture_4_1_iff`.

The proof uses induction on vertex count and two cases depending on edges in the distance-at-least-two layer. Source files unchanged from the supplied ZIP, with each Git blob SHA independently matched. Gemini reported Lean 4.36.0, 12/12 jobs, zero errors/warnings, no sorry or native_decide, and standard kernel axioms only. ZIP integrity (11/11 files) and Python verification checked locally; Lean was not independently compiled at admission. CI replay and axiom audit are pending.

## Reproduction

```sh
lake build
python3 verify.py
```

[CI](https://github.com/vexpaer/justsomepaper/actions/workflows/akbari-well-indumatched-girth11-lean.yml) · release is published by CI after successful verification.
