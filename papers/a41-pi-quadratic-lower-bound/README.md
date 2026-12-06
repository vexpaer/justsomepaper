# A41 — Quadratic lower bound for permutation-invariant qubit codes (v1.1)

**Author:** Ximing Wang.

[Open Quantum Problem A41](https://openquantumproblems.com/p/A41) · Sharp horizon · partial progress toward the exact conjecture (Improved target).

## Results and scope

The manuscript claims an unconditional lower bound $n_{\min}(d)\ge 3d^2/8$ for single-logical-qubit PI codes and a stronger bound for $d\ge5$. The exact conjectured formula and matching optimal constructions remain open. Global priority has not been independently established in this migration; see the manuscript's bibliography, including Zhang's public $d=5$ proof candidate.

The Lean project verifies the arithmetic and dual-certificate chain **conditionally** on `SU2MacWilliamsFeasible`, the quantum Singleton inequality, and `CPTwirlingNonneg`. Character multiplication, the Clebsch–Gordan weight identity and character-square nonnegativity are proved unconditionally in `CharacterWeights`. The supplied audit lists 29 theorem checks; the allowed foundational axioms do not discharge explicit theorem hypotheses. No end-to-end Lean verification or catalogue badge is claimed.

## Reproduction

```sh
mkdir lean-project
 tar -xzf a41_lean_formalization_v1.1.tar.gz -C lean-project
 cd lean-project
 lake exe cache get
 lake build
```

Run `python verify_a41.py` from this directory with SymPy installed. All six checks passed independently during migration. The supplied Lean build log is an author-provided record; GitHub Actions provides a separate replay of the build and 29 named axiom checks. The original PDF, TeX, Python and tar.gz files were transferred byte-for-byte. The submitted README and log were Google Docs and are preserved as extracted plain text (line endings normalized).

AI-assisted research and manuscript preparation (Gemini); see original materials for attribution.

## Submitted README (v1.1)

Open Quantum Problem A41 (v1.1): Unconditional Quadratic Lower Bound on Permutation-Invariant Qubit Codes
Author: Ximing Wang (Ximing Wang@gmail.com)
Problem Page: https://openquantumproblems.com/p/A41 (Status: Improved, Horizon: Sharp)
Target Resolved: Official quadratic growth rate sub-target — proving $n_{\min}(d) \ge c,d^2$ for an explicit constant $c > 0$ (partial progress / Improved toward full A41).
Main Result
Every permutation-invariant (PI) qubit code ($K = 2$) of length $n$ and distance $d \ge 2$ satisfies:


* Global quadratic lower bound: $n_{\min}(d) \ge \frac{3}{8},d^2$ for all $d \ge 2$ (equivalently $d \le \sqrt{\frac{8}{3},n}$, unconditionally ruling out linear-distance families of single-qubit permutation-invariant codes, i.e., $d = O(\sqrt{n})$).
* Sharper bound for $d \ge 5$: $n_{\min}(d) \ge \lfloor 1.58,(\lfloor (d - 1)/2 \rfloor + 1)^2 \rfloor$ (asymptotically $n_{\min}(d) \ge 0.395,d^2$).


Status of remaining parts of A41: The conjectured exact formula $n_{\min}(d) = \lceil (3d^2 + 1)/4 \rceil$ and matching optimal code constructions remain open. For the finite-distance case $d = 5$, Yuxuan (Vincent) Zhang posted a public proof candidate dated 10 November 2026 ("Nineteen qubits are necessary and sufficient for symmetric quantum codes correcting two errors", https://yuxuanzhang1995.github.io/agentic-research/), pending external peer review.
Changes in v1.1 (Addressing Independent Review)
1. Exact bibliographic metadata & added references: Corrected titles for Bond et al. (arXiv:2603.10981), Kubischta–Teixeira (arXiv:2604.16023v2), and Giannisis Manes–Subramanian–Jiang (arXiv:2610.00561); added Ian Teixeira (arXiv:2605.15372, explicit Racah / ${}4F_3$ MacWilliams transform) and Yuxuan (Vincent) Zhang's 10 November 2026 note on $n{\min}(5) = 19$.
2. Precise distance-scaling phrasing: Replaced the overly broad "good qLDPC" phrasing with "ruling out linear-distance families of single-qubit permutation-invariant codes ($d = O(\sqrt{n})$)" (since $K = 2$ has rate $1/n$, not constant rate).
3. Lean 4 upgrade & explicit coverage boundary: Added A41PICodes.CharacterWeights unconditionally proving the Clebsch–Gordan weight identity (wWeight_eq_clebsch_gordan_sum), $\mathrm{SU}(2)$ character multiplication (su2Char_mul), and character-square nonnegativity (su2_character_square_nonneg). Explicitly documented in both the manuscript and this README that A41PICodes.MainTheorem is a conditional formalization taking SU2MacWilliamsFeasible, the quantum Singleton bound $2d - 1 \le n$, and CPTwirlingNonneg as theorem hypotheses (which #print axioms does not display).
Package Contents
* a41_pi_quadratic_lower_bound_v1.1.pdf / a41_pi_quadratic_lower_bound_v1.1.tex — Complete English manuscript (v1.1).
* a41_lean_formalization_v1.1.tar.gz — Complete Lean 4.33.1 / Mathlib v4.33.1 formalization package A41PICodes (6 modules: Basic, WeightsMoments, CharacterWeights, AsymptoticWindow, FinitePrefix, MainTheorem).
* a41_lean_build_and_axiom_audit_v1.1.log — Full lake build log (1958 jobs, 0 errors, 0 warnings, 0 sorry, 0 native_decide) and #print axioms audit across all 29 exported theorems (strictly [propext, Classical.choice, Quot.sound]).
* verify_a41.py — Independent 6-part exact rational Python/SymPy verification script (6/6 passed).
