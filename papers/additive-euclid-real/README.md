# Real Dynamics, Measure-Theoretic Dichotomy, and Sequence Realizability in Hida's Additive Variant of Euclid

**Author:** Ximing Wang.

**Author:** Ximing Wang (`Ximing Wang@gmail.com`)

This directory contains the English manuscript and Lean 4 formalization for the real-dynamical and sequence-realizability questions in Section 4 of Takanori Hida, *An Additive Variant of the Game Euclid*, *INTEGERS* 26 (2026), #G5 ([PDF](https://math.colgate.edu/~integers/aag5/aag5.pdf), [DOI 10.5281/zenodo.24474166](https://doi.org/10.5281/zenodo.24474166)).

## Priority and scope

Provisional priority is limited to the paper's actual real-dynamics and sequence-realizability results, informally labeled Q1-Q6: an affine characterization of $E \setminus \mathbb{Q}^2$; Borel measurability and two-dimensional Lebesgue measure zero of $E$; density of $E \setminus \mathbb{Q}^2$ in $X_{\mathbb{R}}$; non-injectivity of the associated-sequence map $\Phi$; the fact that realizable weakly increasing sequences must be unbounded; uncountable fibers for selected strictly increasing, all-even, all-odd, and shifted-Fibonacci sequences; and the continued-fraction conservation law. No earlier public proof or Lean formalization of these statements was identified in a 2026-11-28/29 search of arXiv, OEIS, GitHub (including google-deepmind/formal-conjectures, issues and PRs), Palomar, Botnet, X, Zenodo, and related literature. This is not a certification of global priority.

The following are **not** claimed as first results and must be credited to Hida: Theorem 3 of the original paper (rational positions eventually terminate; the Lean lemma `rational_in_E` formalizes this known theorem), and the weak monotonicity of associated integer sequences.

This paper does **not** resolve all of the questions in Hida's Section 4. In particular, sharper bounds, distributions, and average asymptotics for shortest and longest play lengths on the finite board $X_n$, and the analogous questions for optimal play toward P-positions, are outside the scope of this work.

## Contents

- `additive_euclid_real.pdf` — Compiled manuscript (11 pages).
- `additive_euclid_real.tex` — Complete LaTeX source.
- `AdditiveEuclidReal.lean` — Lean 4 formalization (1,674 lines).
- `lean-toolchain` — `leanprover/lean4:v4.33.1`.
- `original/additive-euclid-real-lean.zip` — Original source archive bytes.
- [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/additive-euclid-real-v1.0.0)

## Main results verified

1. **Backward affine characterization** (`terminating_iff_backValid`): exact characterization of $E$ and $E \setminus \mathbb{Q}^2$ as a countable union of rational-slope affine segments with nonzero integer slopes.
2. **Measure zero** (`E_measurableSet_and_volume_zero`, `E_irrat_measurableSet_and_volume_zero`): both $E$ and $E \setminus \mathbb{Q}^2$ are Borel measurable with two-dimensional Lebesgue measure zero.
3. **Density** (`E_irrat_dense`): $E \setminus \mathbb{Q}^2$ is dense in $X_{\mathbb{R}}$.
4. **Unboundedness and unrealizability** (`nonterm_strict_decr_and_mono`, `nonterm_unbounded`, `nonterm_tendsto_zero`, `bounded_seq_not_realizable`, `strictly_increasing_not_realizable`): every non-terminating orbit has $x_k \downarrow 0$ and unbounded $a_k \to \infty$; no bounded sequence is realizable, and strictly increasing sequences beginning $(1, 2, c, c+1, \dots)$ are unrealizable for every $c \ge 12$.
5. **Continued-fraction conservation law** (`conservation_law`, `fiber_on_line`): $\theta_{k+1} x_k + \theta_k x_{k+1} = S_{k+1}$ for all $k \ge 0$, placing every fiber on $\alpha(\mathbf{a}) x_1 + x_2 = S_1(\mathbf{a})$.
6. **Contraction and algebraic-growth realizability, and non-injectivity** (`contraction_realizability`, `algebraic_growth_realizable`, `realizable_mul3`, `realizable_pow2_even`, `realizable_all_odd`, `realizable_shifted_fib`, `assocSeq_not_injective`): explicit uncountable open-interval fibers for $a_k = 3(k+1)$, $a_k = 2^{k+1}$ (all even), $a_k = 4(k+1)+1$ (all odd), and $a_k = F_{k+4}$ (shifted Fibonacci), proving that $\Phi$ is not injective.

## Reproducing the Lean 4 build

The collection's GitHub Actions workflow builds `AdditiveEuclidReal.lean` against Mathlib on Lean 4.33.1, using the same Formal Conjectures pin as the other papers, and audits the named theorems for standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). See [additive-euclid-real-lean.yml](https://github.com/vexpaer/justsomepaper/actions/workflows/additive-euclid-real-lean.yml).
