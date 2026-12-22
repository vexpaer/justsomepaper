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
  The original verifier checks the full range; the independent Lean extension below now also formalizes the even-degree and exceptional cases.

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

## Complete Lean extension (December 22, 2026)

[PrismAll.lean](PrismAll.lean) proves `prism_exact_all` directly in the original finite graph definitions, for every nonempty finite forest, including disconnected forests and isolated vertices. If \(d\) denotes maximum degree, the minimum number of linear forests is 2 for \(d=1\), and \(\lfloor(d+2)/2\rfloor\) otherwise. The positive even case pairs the proper edge colors on each layer and uses one additional color for the rungs. For \(d=0\), there are only rungs; for \(d=1\), an arbitrary base edge lifts to a four-cycle, which cannot be a single linear forest. The odd case uses the previously verified construction.

Place both Lean files in the extracted project's `TanakaLinearArboricity/` directory and run `lake build TanakaLinearArboricity.PrismAll`, then `lake env lean TanakaLinearArboricity/PrismAll.lean`. The [axiom audit](prism-all-axioms.log) covers all six exported extension theorems; there are no additional axioms or placeholders. This is a complete formalization of the known numerical special case in the original project's definitions, not a claim of mathematical priority, a Palomar registration, or a completed DeepMind submission.

## DeepMind API transfer (December 22, 2026)

[FCPrismLow.lean](FCPrismLow.lean) uses the actual definitions of DeepMind's
[LinearArboricityConjecture](https://github.com/google-deepmind/formal-conjectures/blob/e67fd72ee1f47cc0f1056536be90f642ba124d55/FormalConjectures/Wikipedia/LinearArboricityConjecture.lean)
without replacing them. It proves unconditional existence of a finite linear-forest
edge partition, the degree lower bound, the exact characterizations of linear
arboricity zero and one, prism maximum degree, and the full degree-zero/degree-one
prism formula (including explicit two-matching partition and four-cycle obstruction).
The complete all-degree transfer is given below.

Reproduce in the unmodified DeepMind checkout at commit `e67fd72ee1f47cc0f1056536be90f642ba124d55`,
with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`:

```sh
lake build FormalConjectures.Wikipedia.LinearArboricityConjecture
# Copy FCPrismLow.lean into the checkout root first.
lake env lean -DwarningAsError=true FCPrismLow.lean
```

The exact pinned unmodified target built 18,837 jobs, and the [15-theorem axiom audit](fc-prism-low-axioms.log)
contains only `propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`).
This is formalization support for a known result and a preparation for future upstream contribution;
no external PR has been submitted and no new mathematical priority is claimed.


## Complete DeepMind API transfer (December 22, 2026)

[FCBridge.lean](FCBridge.lean) proves `fc_prism_exact_all` on the actual
DeepMind definitions. It connects the native finite graph construction to
Mathlib by transporting cyclic lists to closed simple walks and conversely,
identifying neighbor cardinalities and maximum degrees, and turning each
symmetric edge coloring into the exact partition required by
`HasLinearForestDecomposition`. The equivalence between a finite forest
and its enumeration by `Fin (Fintype.card V)` is explicit; the encoded prism
is identified with `SimpleGraph.boxProd`. The all-degree upper bound now
holds for every nonempty finite forest (not just trees), and the lower bound
and degree-one exception yield the exact formula directly in the target
API. Disconnected forests and isolated vertices are included.

For reproduction, first follow the earlier native Lean build instructions for
`PrismAll.lean`. Build the unmodified pinned DeepMind module as above.
From the DeepMind checkout, append the native project's
`.lake/build/lib/lean` and this supplement directory to the Lean search
path provided by `lake env printenv LEAN_PATH`. Compile `FCPrismLow.lean`
with `lean -DwarningAsError=true -o FCPrismLow.olean FCPrismLow.lean`,
then run `lean -DwarningAsError=true FCBridge.lean` with the same path.
The [axiom audit](fc-prism-bridge-axioms.log) records the bridge and the
exact formula. This is a known graph-theoretic result with an explicit
formal decomposition, not a new resolution of the general linear
arboricity conjecture. No external PR or release has been made.
