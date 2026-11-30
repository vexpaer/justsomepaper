Constant-One Wigner–Husimi Inequality on Lacunary Multi-Level Fock Superpositions (v1.2.2, 2026-11-30)
This folder archives the v1.2.2 polish revision addressing P1–P5 from the 2026-11-30 review (chat), which accepted the main mathematical theorems of v1.2.1.


Strict Scope & Naming Notice:


* Correct title/scope: Constant-one Wigner–Husimi inequality on lacunary multi-level Fock superpositions ($S \subset \mathbb{N}_{\ge 8}$, $\delta(S) \le 1/40$, uniformly improved to $\frac{1520}{1521} < 1$, plus conditional vacuum-included Proposition 4.2). General F19 (arXiv:2611.30969) remains open and is NOT claimed to be solved.
* Frozen baselines untouched: Neither the frozen phase-invariant baseline (vexpaer/f19-wigner-phase-area, justsomepaper/papers/f19) nor the v4.1 operator-bridge archive (justsomepaper/research/f19/non-diagonal-operator-bridge) nor the PR #4 pure-state notes (justsomepaper/research/f19/pure-state) are modified.
Separate Status Reports
1. Mathematical Proof Status (f19_lacunary_multilevel_v1.2.2.tex)
* Core analytic proofs (Theorem 3.3, Corollary 3.4, Lemma 3.5, Theorem 3.6, Corollary 4.1, Proposition 4.2) were accepted in the v1.2.1 review.
* v1.2.2 applies P1 (refined Title/Abstract opening), P4 (exact coherent-state boundedness phrasing + 2-line derivation of $\rho(m,m+1) = 1 - \frac{1}{16m} + O(m^{-2})$), and P5 (tightened Remark 2.9 wording).
2. Lean 4 Formalization Status (F19_LacunaryMultiLevel.lean)
* Label: Lean 4 Formalization Draft — M1 Partial, 3 sorry, Uncompiled
* P2 Alignment: Upgraded lacunary_constants_comparison_quantitative (0 sorry) and main M1 theorem operator_displaced_lacunary_multilevel_gap_f19 to match Theorem 3.3's exact quantitative factor 1520 / 1521 (with operator_displaced_lacunary_multilevel_sharp_f19 as a 2-line corollary).
* Remaining 3 sorrys: crossWignerL1_lt_sqrt_two_mul_B, wignerW_displaced_finiteFockSuperposition_integrable, and operator_displaced_lacunary_multilevel_gap_f19.
* Infrastructure Blocker (Honest Report): Attempting lake exe cache get on /var/tmp in this sandbox caused leantar to fail with Os { code: 5, kind: Uncategorized, message: "I/O error" } while extracting ~9,000 Mathlib .ltar files onto container overlayfs, taking the sandbox shell offline. Completing lake build and #print axioms requires a standard local disk / CI runner with $\ge 5,\text{GB}$ free space.
3. PDF & Build Log Status
* Because the sandbox shell went offline during the leantar I/O error before pdflatex could be re-run on v1.2.2, this folder intentionally omits stale v1.2.1 PDF/log artifacts.
* To generate a completely clean PDF and build log from scratch (zero stale .aux/.out):


rm -f f19_lacunary_multilevel_v1.2.2.{aux,out,log,pdf}
pdflatex -interaction=nonstopmode f19_lacunary_multilevel_v1.2.2.tex
pdflatex -interaction=nonstopmode f19_lacunary_multilevel_v1.2.2.tex
Files in This Folder
* f19_lacunary_multilevel_v1.2.2.tex — Polished v1.2.2 LaTeX source (P1, P4, P5 applied).
* F19_LacunaryMultiLevel.lean — Lean 4 Formalization Draft — M1 Partial, 3 sorry, Uncompiled (P2 quantitative 1520/1521 alignment applied).
* REVISION_TABLE_v1.2.2.md — Point-by-point P1–P5 revision matrix.
* README.md — This status and reproducibility note.