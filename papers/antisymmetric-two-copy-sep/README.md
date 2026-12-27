# Exact Two-Copy Separable Distillation of Antisymmetric States

Ximing Wang · December 2026 · standalone pure Lean 4.33.1 formalization (249 theorems, 77 axiom-audited, 0 sorry, CI-verified) + analytic proof & exact rational replay

Two copies of the antisymmetric Werner state have an exact expected
pure-entanglement yield under separable operations: (3 + log₂ 3)/4
bits for d=3, and 2(d+1)/(d(d−1)) bits for every d≥4.
Both exceed twice the single-copy optimum 1/(d−1). The exact curves
and mean yield also cover unequal dimensions d,e≥3, with explicit
special values for the (3,4) and (3,5) pairs.

The same work determines the entire exact probability curve for
rank-two pure targets, and the maximally entangled rank-three and
rank-four probabilities. A separate extendibility argument gives the
exact one-way LOCC success probability to any entangled rank-two
target for an arbitrary number of copies. The two-copy separable
protocols are not claimed to be implementable by two-way LOCC.

- [Manuscript source](paper.tex)
- [Priority audit](PRIORITY.md) and [provisional rating](RATING.md)
- [Exact rational replay](verify.py): run python3 verify.py
- [Lean 4 formalization](lean/) (pure Lean 4.33.1, zero Mathlib, 6 library modules, 5,737 lines, 249 proved theorems, 77 headline theorems axiom-audited, 0 `sorry`, CI-verified via [`.github/workflows/antisymmetric-two-copy-sep-lean.yml`](../../.github/workflows/antisymmetric-two-copy-sep-lean.yml))
- [v1.3.0 Lean release](https://github.com/vexpaer/justsomepaper/releases/tag/antisymmetric-two-copy-sep-lean-v1.3.0) and [v1.2.0 PDF and sources](https://github.com/vexpaer/justsomepaper/releases/tag/antisymmetric-two-copy-sep-v1.2.0)

The asymptotic two-way LOCC rate in OQP E17 remains open here.
Compile locally with pdflatex paper.tex twice.
