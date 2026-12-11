# MO 475014 — affine isotropic subspace poset v1.0.0

This release preserves the supplied manuscript PDF and TeX source, the Lean 4.36.0 archive, and the independent Python verifier.

- Mathematics: 🟡 provisional first scoped result for the proposed homotopy-type theorem and top-degree V-invariant calculation.
- Lean: 🟡 provisional first partial formalization of selected algebraic and arithmetic lemmas.
- O.W.L.: Pending.

The supplied README reports a Lean 4.36.0 build of 12/12 jobs with zero sorry, zero warnings, and no native_decide. Repository CI replays the archive build. The Python verifier passed 5/5 suites. The workflow compiles the original TeX source.

Scope warning: this is not a complete classification of the F₂[V]-module. The cyclic-subgroup theorem in Section 3.2 is stated without a proof in the submitted manuscript; only n = 2 ranks are independently computed. The n = 2 Loewy-layer and endomorphism-ring claims in Section 3.3 are not reproduced by the supplied code. The Lean archive does not formalize the general RAO induction, shellability, simplicial homology, or the module theorems. See README.md and SCOPE_REVIEW.md.

The original manuscript files are preserved verbatim; the scope warning records the intake audit rather than silently rewriting the submitted source.
