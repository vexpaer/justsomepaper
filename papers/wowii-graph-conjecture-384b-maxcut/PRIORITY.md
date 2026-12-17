# Priority audit — WOWII Conjecture 384b partial Max-Cut result

**Date:** 2026-12-13

- **Mathematical proof priority: 🟡 provisional first, partial scope only.** The official [DeepMind statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b/) remains research open. Its official Lean body contains sorry. [PR #9281](https://github.com/google-deepmind/formal-conjectures/pull/9281) introduced 384b as an open conjecture. Targeted literature and public GitHub searches found no equivalent V3-restricted Max-Cut 2-domination theorem or matching proof package. This is provisional priority, not a certified worldwide-first claim.
- **Lean priority: 🟡 provisional first for the exact partial package.** Searches for exists_maxCut_V3, TCard_le_uCount_add_two, holds384b_of_TCard_le_two_mul_ceil_u, and exists_2DomComp_ge_half_uCount found no public matches. The official full-conjecture declaration is still incomplete; this package formalizes only the partial results.
- **Main mathematical scope.** For V3={v:deg(v)≥3}, the Max-Cut argument gives a 2-dominated complement S⊆V3 with |S|≥ceil(|V3|/2). Together with |T|≤|V3|+2, this proves the conjecture in the stated parameter regimes, including minimum degree at least three, |T|≤|V3|, and |T|=|V3|+1 with odd |V3|, plus the separately formalized small cases and leaf reductions.
- **Remaining-gap correction.** The supplied manuscript leaves u≥3 and ceil(|T|/2)=ceil(u/2)+1, namely |T|=u+2, or |T|=u+1 with even u. This is broader than an even-u-only u=2m≥8 description.
- **Verification.** Gemini's supplied Lean report says 16/16 Lake jobs, zero warnings and no sorry; source inspection found no sorry, admit or custom axiom. Python independently passed 27,474 exhaustive connected graphs, 59 targeted samples, 445 minimum-degree-three random graphs and 1,050 leaf-attachment checks. The n≤17 C++ searches mentioned in the manuscript are not independently reproduced because their source was not supplied.
- **Formula.** The official target is floor(n−|T|/2)=n−ceil(|T|/2), not floor((n−|T|)/2); the supplied TeX and Lean use the official expression.
- **Repository.** [Project README](papers/wowii-graph-conjecture-384b-maxcut/README.md) · [Lean CI](.github/workflows/wowii-graph-conjecture-384b-maxcut-lean.yml) · [release](https://github.com/vexpaer/justsomepaper/releases/tag/wowii-graph-conjecture-384b-maxcut-v1.0.0).


## 2026-12-14 extension audit

- **Prior result separation:** the December 12 entry already proves the core Max-Cut bound, the distinct triangle-count bound, low-triangle-count closure cases, \(|V_3|\le1\), and leaf reductions. The December 14 manuscript reuses Theorems 1–3; only Theorem 4 (vertex-removal Max-Cut) and Theorem 5 (closure for \(|V_3|\le4\)) are treated as new.
- **Mathematical priority:** 🟡 provisional first for Theorems 4–5 only. Exact public GitHub searches for two_gamma2_le_vertex_removal and conjecture_of_countV3_le_four, plus targeted literature searches, returned no equivalent result. The official conjecture remains open at the [DeepMind statement](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/WrittenOnTheWallII/GraphConjecture384b/) and the [UHD WOWII register](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).
- **Lean priority:** 🟡 provisional first for the new Theorem 4–5 declarations. The supplied Lean 4.36.0 report says 14/14 jobs, zero sorry/admit/native_decide and zero warnings. The full conjecture is not formalized or solved.
- **Residual correction:** after Theorems 3–5, the theorem-level open regime is \(|V_3|\ge5\), \(|T(G)\cap\{0,1\}|=2\), with \(\max |N_2(u)|\le1\) when \(|V_3|\) is even and \(\max |N_2(u)|\le2\) when odd. The finite core-and-attachment checks for \(|V_3|=5,6\) do not prove a universal reduction.
- **Independent computation:** 994 connected graphs, 8,262 five-core configurations, 113,724 six-core configurations, and 667 random connected graphs passed; all four Python suites passed.
- **Repository:** papers/wowii-graph-conjecture-384b-maxcut/extension-2026-12-14/; this is an update to the existing paper entry, not a duplicate paper.

