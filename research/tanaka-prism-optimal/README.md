# Tanaka tree-prism supplement: exact odd maximum degree and one rung colour

Author: Ximing Wang. December 22, 2026.

Companion to the [existing Tanaka manuscript](../../papers/tanaka-linear-arboricity-products/).
For every finite nonempty forest of maximum degree d, the prism has linear
arboricity ceil((d+1)/2), except d=1 where it is 2. The construction also places
all vertical edges in one colour. In particular, for odd d=2k+1 >=3, the
original interval collapses to k+1, with a constructive Lean proof.

The numerical theorem follows from Wu's earlier general series-parallel
result ([2000](https://doi.org/10.1007/s373-000-8299-9)) and is not claimed as a
first mathematical resolution. The additional contribution is the explicit
uniform decomposition and its Lean verification for the odd range. No global
priority or new rating claim is made; the earlier manuscript and tagged
release are unchanged. This independent supplement is intentionally outside
the original automatic release workflow.

## Files and verification

- [Supplementary manuscript](supplement-prism.pdf), with [LaTeX source](supplement-prism.tex).
- [Prism.lean](Prism.lean): native existing graph definitions; three audited
  declarations for the lifting acyclicity lemma, the common-rung-colour
  witness including the matching lower bound, and exact odd-degree formula.
  No placeholders or custom axioms; Lean 4.36.0, no Mathlib dependency.
- [Axiom log](prism-axioms.log): only propext, Classical.choice, Quot.sound.
- [Python verifier](verify_prism.py): 283,393 labelled and deterministic
  random trees checked independently for coverage, maximum degrees, cycle
  exclusion, single rung colour, and optimal number of classes.
  The even-degree and exceptional cases are mathematical in this supplement,
  not newly claimed to be Lean-formalized.

To reproduce from the original source ZIP (SHA-256
`f507f55dd59c71fd02fab083a81d29b7fb17a87284308d479e6dce6f9d60411f`),
unzip `papers/tanaka-linear-arboricity-products/TanakaLinearArboricity_lean4.zip`
in a work directory, copy `Prism.lean` into its `TanakaLinearArboricity/`
directory, and from the extracted project root run:

```sh
lake build TanakaLinearArboricity.Prism
lake env lean TanakaLinearArboricity/Prism.lean
```

Also run `python3 verify_prism.py` separately.
