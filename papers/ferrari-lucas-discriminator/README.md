# Ferrari's Lucas discriminator conjecture (2021)

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

Provisional first complete resolution, with two-level rigidity and exact level-1 classification. For a prime R > 3 and integer p,q, all prime powers R^k are fixed points of the discriminator iff p ≡ 2 and q ≡ -1 modulo R; checking R and R² suffices.

Original conjecture: [Ferrari, INTEGERS 21 (2021), A116, p. 3](https://math.colgate.edu/~integers/v116/v116.pdf). The forward implication was already known.

[Complete original ZIP](ferrari_lucas_discriminator_lean4.zip) includes the manuscript PDF and TeX, independent Python verifier, README and full pure Lean source. Extract it and run `lake clean && lake build` inside `ferrari_lucas_discriminator`. Gemini reports 10/10 jobs, 0 sorry, Lean 4.36.0, no Mathlib; [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/ferrari-lucas-discriminator-lean.yml) independently checks the package. [Priority assessment](PRIORITY.md).

Headline Lean theorems: `level1_classification`, `two_level_forces_congruence`, `ferrari_conjecture`, `ferrari_complete_characterization`, `ferrari_two_level_equivalence`. The numerical count of residue pairs in the manuscript is a corollary of the classification; no separate Lean verification of that count is claimed here.
