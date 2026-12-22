Formal Resolution of Kurkov's Conjecture on OEIS A369425
Author: Ximing Wang (Ximing Wang@gmail.com)
Date: November 27, 2026
Overview
This package contains the complete mathematical proof, Lean 4 formalization, and publication-ready LaTeX paper resolving Mikhail Kurkov's June 13, 2026 open conjecture on OEIS A369425:


$$a(n) = b(n) - b(n-2), \qquad b(n) = \sum_{k=1}^{n} \mathrm{A142978}!\left(n - k + 1,, \mathrm{A003056}(k)\right).$$


We prove a General Threshold Identity over $\mathbb{Z}[[x]]$: for any strictly increasing $t : \mathbb{N} \to \mathbb{N}$ with $t(0) = 0$ and generalized inverse $u_t(k) = \max{m : t(m) \le k}$,


$$(1 - x^2) B_t(x) = \sum_{m=1}^{\infty} x^{t(m)} \left(\frac{1+x}{1-x}\right)^m.$$


Specializing to $t(m) = m(m+1)/2$ (whose generalized inverse is OEIS A003056) immediately resolves Kurkov's conjecture on OEIS A369425, via the Cayley-transform generating function identity for the cross-polytope figurate numbers OEIS A142978.
Contents
* 369425.lean — Complete Lean 4 formalization (FormalConjectures/OEIS/369425.lean, 607 lines, 0 sorry, 0 warnings, standard axioms only: propext, Classical.choice, Quot.sound).
* oeis_a369425_paper.tex — Publication-grade LaTeX source.
* oeis_a369425_paper.pdf — Compiled PDF paper.
* README.md — This file.
Verification
Built cleanly in the formal-conjectures Lean 4 / Mathlib environment:


lake build FormalConjectures.OEIS.«369425»

All 5 public theorems (A142978_cayley_spec, one_sub_X_sq_mul_BSeries_eq_aSeries, aSeq_eq_bSeq_sub, conjecture_kurkov_a369425, a369425_initial) depend strictly on [propext, Classical.choice, Quot.sound].

## Attribution and verification scope

The Cayley-transform coefficient identity is already recorded by Peter Bala in [OEIS A142978](https://oeis.org/A142978) (September 27, 2021); no mathematical priority is claimed for that auxiliary identity. The main contribution is the general threshold identity and its specialization to Kurkov's conjecture on [A369425](https://oeis.org/A369425). Priority remains provisional. The build and axiom audit above are reported by the supplied artifact and have not been independently reproduced for this publication.


## Reproducible audit (December 22, 2026)

The December 22 verification compared 300 initial terms of the public [b-file](https://oeis.org/A369425/b369425.txt) against the threshold generating function and the independently computed binomial convolution from [A142978](https://oeis.org/A142978). Every threshold difference matched. The [CI run](https://github.com/vexpaer/justsomepaper/actions/runs/46109710441) successfully built and audited five named declarations with Lean 4.33.1. The original Lean source (blob `988f75a027f55e2e7f556d27d9c80efa727926c0`) is byte-identical on the release, CI commit and current branch. OEIS [public revision history](https://oeis.org/history?seq=A369425) records editorial approval on December 22, 2026; the public entry now includes the proof link. That is an OEIS editorial approval, not journal peer review.

Run `python audit_a369425.py b369425.txt` with the original b-file downloaded from OEIS. The shared CI checkout was `670025e4e00f39c349112dcd7c012c5a868437bc`; the build script pins Formal Conjectures `f606af160664c5a10952e9a957b100a1cd45bbeb` and allows only propext, Classical.choice and Quot.sound in the named theorem audit. No new OEIS edit was submitted during this verification.
