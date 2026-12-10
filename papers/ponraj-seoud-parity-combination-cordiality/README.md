# Complete resolution of two parity-combination cordiality conjectures

**Ximing Wang**, with AI assistance — December 11, 2026.

This project resolves two open conjectures about parity-combination cordial (PCC) graph labelings.

## Main results

1. **Ponraj–Sathish Narayanan–Ramasamy (2015), Conjecture 2.1.** The complete graph is PCC exactly for orders (n\leq 3):
   \[
   K_n\text{ is PCC}\iff n\leq 3.
   \]
2. **Seoud–Aboshady (2020), Conjecture 2.8.** For (n\geq2), (n\notin\{3,7\}), the maximum number of edges in an (n)-vertex PCC graph is
   \[
   M(n)=1+2O(n),\qquad O(n)=\sum_{b=2}^{n}(2^{\operatorname{popcount}(b)}-2),
   \]
   and this maximum is attained by a connected PCC graph. The two exceptional orders have exact maxima (3) at (n=3) and (19) at (n=7).

The second result strengthens the original Conjecture 2.8: Seoud and Aboshady stated the formula as an upper bound; this paper proves the bound is sharp and gives connected extremizers.

## Proof outline

- Lucas's theorem modulo (2) identifies odd binomial coefficients: (inom ba) is odd exactly when (a) is a bitwise submask of (b). Hence the number of odd-labelled pairs among ({1,\ldots,n}) is exactly (O(n)).
- For every PCC graph, (e_f(1)\leq O(n)) and (e_f(0)\leq e_f(1)+1), so (|E(G)|\leq1+2O(n)).
- A Sierpiński-popcount sum estimate proves that there are enough even-labelled pairs to select (O(n)+1) of them.
- Taking all odd-labelled pairs and the first (O(n)+1) even-labelled pairs in lexicographic order gives a PCC graph in which vertex (0) is universal. This proves connected sharpness.
- The complete-graph case follows from the same parity count, with the (n=7) case handled separately by the exact (9)-even/(12)-odd split.

## Prior-art and first-publication assessment

Priority is recorded as **provisional first** for both the mathematical proofs and the core Lean formalizations.

- The 2015 paper explicitly states Conjecture 2.1. Gallian's 29th-edition survey (November 6, 2026, §7.6, p. 349) still lists the complete-graph statement as a conjecture.
- The 2017 follow-up studies additional graph families but does not settle the complete-graph conjecture.
- The 2020 Seoud–Aboshady paper states Conjecture 2.8 as an upper bound for (n\notin\{3,7\}).
- Targeted searches of the literature and public GitHub code, including the exact theorem identifiers and project name, found no earlier complete proof or equivalent Lean 4 formalization. This is a provisional priority assessment.

## Lean formalization

The supplied Lean 4.36.0 package is Init-only and includes the central statements:

- `ParityCombCordial.ponraj_conjecture_2_1`
- `ParityCombCordial.ponraj_kn_pcc_iff`
- `ParityCombCordial.seoud_aboshady_upper_bound`
- `ParityCombCordial.seoud_aboshady_sharpness`

The supplied README reports 12/12 build jobs passing, zero warnings, zero `sorry`, zero `native_decide`, and no custom axioms. The root module prints axiom dependencies for all four central theorems. The repository CI rebuilds the package and repeats the axiom audit.

**Formalization boundary:** the exact maximum claims for the exceptional orders (n=3) and (n=7) are proved in the manuscript but are not separate Lean theorems. The original Seoud–Aboshady conjecture excludes those orders, so this does not leave its stated domain unresolved. The (n=7) extremal construction is checked by the Python verifier.

## Independent Python verification

`verify_parity_combination_cordial.py` passes all four test suites:

1. Lucas parity and the (O(n)) formula for (1\leq n\leq200).
2. The Sierpiński bound through (m=5000) and the required binomial-pair inequality through (n=5000), excluding (n=7).
3. Exact (K_n) parity counts for (1\leq n\leq7).
4. Connected sharpness constructions for (2\leq n\leq100), with the exceptional (n=3,7) constructions checked separately.

## Reproduction

Run the Python checks:

```bash
python3 verify_parity_combination_cordial.py
```

Build the Lean package:

```bash
cd lean
unzip -q ParityCombCordial_Lean4.zip -d src
cd src
lean --version
lake build
lake env lean ParityCombCordial.lean
```

Compile the manuscript with pdfLaTeX from `paper/`. The CI workflow compiles the PDF, runs the Python verifier, builds Lean, audits theorem axioms, and publishes the v1.0.0 release after all checks pass.

## Sources

- [Ponraj, Sathish Narayanan & Ramasamy (2015), original paper](https://journals.yu.edu.jo/jjms/Issues/Vol8No42015PDF/3.pdf)
- [Ponraj, Rajpal Singh & Sathish Narayanan (2017), follow-up](https://pjm.ppu.edu/sites/default/files/papers/PJM_MAR_2017_25.pdf)
- [Seoud & Aboshady (2020), original Conjecture 2.8](https://doi.org/10.1186/s42787-020-00082-8)
- [Gallian, Dynamic Survey of Graph Labeling, 29th ed. (2026)](https://www.combinatorics.org/files/Surveys/ds6/ds6v29-2026.pdf)
- [Exact-name GitHub search: `ParityCombCordial`](https://github.com/search?q=ParityCombCordial&type=code)
