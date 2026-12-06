# Sharper Counterexamples to Caro–Tuza Conjecture 1

**Author:** Ximing Wang.

This project records three stronger counterexample families for the regular Turán number conjecture on odd cycles.

## Prior work and scope

The **general disproof is not new**. Caro and Tuza proposed Conjecture 1 in *Regular Turán numbers*, *Australasian Journal of Combinatorics* 78(1) (2020), 133–144 ([arXiv:1911.00109](https://arxiv.org/abs/1911.00109)). Cambie, de Joannis de Verclos, and Kang explicitly observed that the conjecture fails for small orders and gave counterexamples from disjoint unions of cliques in *Regular Turán numbers and some Gan–Loh–Sudakov-type problems*, *Journal of Graph Theory* 102(1) (2023), 67–85 ([DOI: 10.1002/jgt.22857](https://doi.org/10.1002/jgt.22857)).

Their criterion includes the choice of three disjoint copies of K_(g−2) for every odd g ≥ 7, since

`3(g−2) < (g−3)(g+2)/2`.

The contribution recorded here is the strengthening of those known examples:

1. **Lower-order family.** For every odd g ≥ 7, a (g−3)-regular C_g-free graph on n = 2g−3 vertices, with (g−3)n/2 edges. This lowers the order of the simple three-clique example from 3g−6 to 2g−3.
2. **Quadratic-width interval.** For every odd g ≥ 7 and every odd n satisfying 3g−8 ≤ n < (g+2)(g−3)/2, a (g−3)-regular C_g-free graph exceeds the conjectured edge bound.
3. **2-edge-connected family.** For every odd g ≥ 11, a 2-edge-connected (g−3)-regular C_g-free ring graph exceeds the same bound.

The new strengthened families have **provisional** mathematical priority. No claim is made that the general conjecture was first disproved here, or that the n = 2g−3 family is globally minimum-order among all possible counterexamples.

## Verification

- Lean project: pure Lean 4.36.0, zero Mathlib dependencies, five main theorems, 2,274 source lines.
- The supplied source bundle reports `lake clean && lake build` passing all 12 jobs. The repository CI independently rebuilds the Lean project and audits the five main theorems with `#print axioms`.
- `verify.py` is the independent, zero-dependency Python 3 verifier. Its supplied run completed successfully: 79 quadratic-window instances passed, with the stated additional exact graph checks for small parameters.
- The Lean statement formalizes the graph-level universal upper-bound claim and explicit witnesses. It does not separately define the extremal maximization operator rex(n,F); the witness theorems are sufficient to refute the claimed equality.

## Files

- `paper/manuscript.tex`: corrected manuscript with the prior Cambie–de Joannis de Verclos–Kang result cited and the new contribution scoped accurately. CI compiles the corresponding PDF and attaches it to the release.
- `submission-source.zip`: original supplied source bundle, retained unchanged for provenance. It contains the Lean project and the original submission snapshot; CI uses the corrected TeX in `paper/manuscript.tex` when building the release PDF.
- `verify.py`: independent Python verifier.
- `Audit.lean`: axiom audit for the five top-level Lean theorems.

The GitHub Actions workflow builds Lean, runs the Python verifier, compiles the corrected manuscript, and publishes release `caro-tuza-regular-turan-odd-cycles-v1.0.0` after successful verification.
