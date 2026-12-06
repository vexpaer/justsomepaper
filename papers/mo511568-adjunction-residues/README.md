# Iterated free extensions of categories by adjunction residues (MO 511568)

**Status:** provisional original mathematical resolution; provisional first Lean formalization of the new core results. No earlier equivalent proof or code located as of 2026-12-07 (China time). This is a search-based priority assessment, not a proof of global priority.

Original question: [Victor Boscaro, MathOverflow 511568](https://mathoverflow.net/questions/511568/iterated-free-extensions-of-categories-by-adjunction-residues), May 22, 2026.

- Q1: contextual prior-art discussion and proof of edge-locality by evaluating the carrier presheaves at the starting object; the original post's no-new-path heuristic needs correction.
- Q2: immediate stabilization iff the initial functor is fully faithful; otherwise a free two-anchor composite and an internal carrier arrow have different anchor counts but identical comparison images. With the canonical cocontinuous extension into the fixed presheaf target, this yields non-stabilization by induction.
- Q3: injective free-monoid map into the reduced-word monoid on three group generators, and a torsion-free right act whose Kan unit is not monic. Explicit four-tier separating examples.

## Scope and verification

Gemini reports Lean 4.36.0, no Mathlib, six Lean files, 1,565 lines, 64 theorems, lake build 21/21, zero sorry, core axioms only. Compilation report accepted as supplied; no independent local compilation claimed. Source inspected: actual quotient path and coend constructions, one-step anchor duplication and edge locality, concrete torsion-free act and unit collapse. The general natural-language finite-stage induction with a large presheaf target is not itself encoded as an iterated-tower theorem; the one-step Lean result and Q3 are genuine scoped formalizations. The file labels the reduced-word monoid F3; full group universal property is not needed for the formal monoid counterexample. Prior-art absence in Q1 is a literature assessment, not a Lean proposition. Treat all original priority claims as provisional.

## Files

- [Paper](MO511568_Adjunction_Residues.pdf) and [TeX](MO511568_Adjunction_Residues.tex)
- [Original Lean source archive](MO511568_Lean_Source.zip)
- [Python verification](verify_mo511568.py)

Unzip the archive, enter `mo511568/`, and run `lake build` and `lake env lean Main.lean`. CI publishes the release only after verification succeeds.

## Prior art

- [Kelly, Basic Concepts of Enriched Category Theory (1982)](https://www.tac.mta.ca/tac/reprints/articles/10/tr10abs.html) and [free cocompletion overview](https://ncatlab.org/nlab/show/free%20cocompletion): classical Yoneda/free cocompletion framework, not this unquotiented anchor tower.
- [Presheaf extension in mathlib3](https://leanprover-community.github.io/mathlib_docs/category_theory/limits/presheaf.html): prior general categorical formalization, not the specific stabilization and counterexample.
- [Embedding Actions of Cancellative Directed Semigroups](https://www.academia.edu/91046510/Embedding_Actions_of_Cancellative_Directed_Semigroups) and [Localization of monoids and topos theory](https://arxiv.org/abs/2303.06781): related act-embedding/localization context; no exact equivalent to the submitted counterexample identified.
