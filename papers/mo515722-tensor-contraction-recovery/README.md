# MO 515722 — Tensor contraction recovery

**Priority: provisional original results; not a complete structural classification of all injectivity cases.**

Source: [MathOverflow 515722](https://mathoverflow.net/questions/515722/when-are-contractions-enough-to-recover-a-tensor-element-fully), asked 2026-10-04. The original page has partial comments on torsionless and reflexive modules, and finite projectivity, but no posted full answer as checked 2026-12-08.

The provisional original scope is the global surjectivity collapse to bidegree (1,1), equivalent to finite projectivity of the torsionless quotient, and explicit separation witnesses (particularly the countable-rank free module over a square-zero noncoherent ring failing injectivity at (0,2)). Global bijectivity is characterized by finite projectivity; classical dual-basis theory underlies the proof. The general pointwise injectivity iff left nondegeneracy is a reformulation and does not settle an independent module-theoretic classification of every bidegree or global injectivity. Likewise general pointwise surjectivity is not separately classified. The supplied manuscript's "complete resolution" title is broader than the established scope.

Prior work: T. Y. Lam, [Lectures on Modules and Rings](https://link.springer.com/book/10.1007/978-1-4612-0525-8), 1999 (dual basis lemma); [Mathlib dual definitions](https://github.com/leanprover-community/mathlib4/blob/master/Mathlib/LinearAlgebra/Dual/Defs.lean) and [dual lemmas](https://leanprover.github.io/hex/docs/Mathlib/LinearAlgebra/Dual/Lemmas.html). No matching full-scope earlier proof or Lean artifact located in the searches; priority provisional.

## Artifacts

- Original PDF and TeX, retained unchanged.
- MO515722_Lean_Source.zip: pure Lean 4.36.0, supplied report 14/14 build jobs, 0 sorry, 160 theorems, core axioms only. Master theorem `MO515722.mo515722_complete_resolution`; its actual statement covers the listed results, not a new characterization of all injective degrees.
- verify_mo515722.py: supplied independent computational audit.

Run `unzip MO515722_Lean_Source.zip && cd mo515722 && lake build`. CI rebuilds the archive, audits the master theorem's axioms, runs the Python check, and publishes a release only on success. Build status in this audit is accepted from the supplied Gemini report, not independently compiled locally.
