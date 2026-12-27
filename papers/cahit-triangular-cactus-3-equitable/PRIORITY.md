# Priority audit

Date: 2026-12-10

## Verdict

- **Mathematical proof:** 🟡 provisional first complete proof of Cahit's general triangular-cactus conjecture.
- **Lean formalization:** 🟡 provisional first formalization of the complete recursive rooted-cactus argument.

## Mathematical prior art

1. **Cahit (1990), Utilitas Mathematica 37, 189–198.** The source of the conjecture. The known positive families discussed in later surveys include triangular snakes and friendship graphs; these are proper subclasses of triangular cacti.
2. **Gallian, Dynamic Survey of Graph Labeling, 29th ed. (2026), §3.9.** The survey explicitly states that Cahit conjectured a triangular cactus with n blocks is 3-equitable iff n is even. The general statement is still listed as open. This is the strongest current survey evidence for the open status.
3. **Speyer–Szaniszló (2000), “Every tree is 3-equitable,” Discrete Mathematics 220, 283–289.** This proves a theorem for trees. A triangular cactus with at least one block contains a triangle and is not a tree, so the result does not prove the present conjecture.

No earlier complete proof of the arbitrary triangular-cactus statement was located in the surveyed literature or exact-phrase searches. The priority claim remains provisional pending broader independent bibliographic confirmation.

## Code and Lean search

- No matching result was found in vexpaer/justsomepaper.
- GitHub code search for cahit_triangular_cactus_conjecture returned no result.
- No earlier Lean implementation of this conjecture was located in the code search.

The supplied Lean project has 8 files, 2,698 lines and 688 declarations. Gemini reports Lean 4.36.0, Init-only, lake clean && lake build passing 18/18 jobs, with no errors, warnings, sorry, or native_decide. The main theorem uses only [propext, Classical.choice, Quot.sound]. Repository CI is configured to replay the build and axiom audit.

## Formalization scope qualification

The Lean theorem is stated over the canonical inductive RootedCactus representation. The manuscript now includes a block-cutpoint-tree decomposition lemma proving that every finite triangular cactus has such a representation. That graph-to-datatype correspondence is not itself formalized as a theorem about arbitrary finite graphs. The Lean result is therefore a first formalization of the recursive proof model, with provisional priority, rather than a fully graph-library-level formalization.

## Evidence

- [Gallian 2026 survey, §3.9](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf)
- [Speyer–Szaniszló (2000), DOI](https://doi.org/10.1016/S0012-365X(00)00033-9)
- [Cahit 1990 bibliographic record](https://www.researchgate.net/publication/233792994_On_cordial_and_3-equitable_labelings_of_graphs)
- [Lean CI workflow](../../.github/workflows/cahit-triangular-cactus-3-equitable.yml)
