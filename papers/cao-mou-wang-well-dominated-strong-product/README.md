# Resolution of the Cao–Mou–Wang Conjecture on Well-Dominated Strong Product Graphs

**Author:** Ximing Wang.

**Priority:** provisional first mathematical proof and provisional first Lean formalization (public literature and code search, December 2–3, 2026). AI-assisted research by Vexpaer & many AI.

## Scope

For every nonempty finite well-dominated graph G that is not trivially well-dominated, some strong power H = G^(⊠m), m ≥ 1, is well-dominated, but G ⊠ H is not. This proves the conjecture and gives a stronger witness. The converse is Cao–Mou–Wang's already known Theorem 1.1, not a new mathematical result.

## Proof and priority evidence

- Original conjecture: [arXiv:2407.01121](https://arxiv.org/abs/2407.01121), [Discrete Mathematics 349(1), 114718](https://doi.org/10.1016/j.disc.2025.114718).
- Earlier necessary condition and complete-factor special case: [Rall, arXiv:2105.09797](https://arxiv.org/abs/2105.09797).
- Earlier fractional-domination/strong-product background: [SIAM J. Discrete Math.](https://doi.org/10.1137/S0895480191217806); these are not the conjecture's general resolution.
- No earlier full proof or matching Lean theorem located in public searches, including GitHub search for `cao_mou_wang_conjecture`. Priority remains provisional.
- Original TeX is authoritative: the synchronized Google Doc has erroneous weighted-uncovered-set exposition and an incorrect vertex-count identity. In the TeX the greedy bound correctly counts uncovered vertices via weighted averaging, and the power bound correctly uses N=n^M < 2^(Mn). The proof uses fractional packing support, simplicial clique partition, integer greedy covering, and a least-failure transition.

## Verification

Original artifacts preserved: [PDF](paper.pdf), [TeX](paper.tex), [Lean ZIP](WellDomStrong_Lean4_v4.36.0.zip), [Python](verify_well_dominated_strong.py). All four MD5 checks matched Drive. ZIP integrity: 9/9 members. Python executed successfully, all 4 checks passed. Gemini reports Lean 4.36.0, 14/14 jobs, zero sorry, standard axioms only; accepted as reported, not independently recompiled during import. Main theorem statements and graph definitions inspected in ZIP. CI verifies and publishes a versioned release on success.

```sh
unzip WellDomStrong_Lean4_v4.36.0.zip
cd lean_project
lake build
```
