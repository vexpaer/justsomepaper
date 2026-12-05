# Lean scope audit

## Build and trust status

The supplied source README reports lake clean && lake build succeeding (10/10 jobs), with zero warnings, zero sorry, and no non-core axioms. The Lean source scan found no sorry, admit, custom axiom declarations, or native_decide. The audit environment has no lean or lake executable, so no local Lean compilation was performed. The repository CI added with this entry independently replays the build and checks #print axioms for the headline declarations.

## Formalized statements versus the paper's full scope

1. **Signed directions:** the mathematical paper handles every nonzero δ ∈ ℤ² by coordinate reflections and then assumes nonnegative coordinates. The Lean theorem rb_grid_fixed_delta_exact is stated for d₁,d₂ : ℕ with 0 < d₁+d₂; the reflection equivalence for arbitrary signed integer directions is not formalized.
2. **Parallel theorem:** rb_grid_parallel_delta_exact takes awVal : ℕ → ℕ and haw : ∀ L, 1 ≤ L → IsRainbowNumber (interval L) (AllAP L) (awVal L). It proves the grid additivity reduction conditional on this exact-one-dimensional-number interface. It does not define a global aw function or prove existence of the exact number for every interval length.
3. **Dichotomy and square disproof:** fallon_conjecture_2_dichotomy and fallon_conjecture_2_disproof_square inherit the same awVal/haw assumptions. The fixed-difference closed formula itself is unconditional for the nonnegative natural-coordinate directions covered by its statement.

These are coverage boundaries, not build failures. The mathematical paper supplies the signed-direction reduction and the finite-interval existence interpretation in prose. The repository README and release notes retain this distinction.

## Novelty boundary

The Lean development is a provisional first formalization of the new resolution of Conjecture 2, not the first formalization of the 2023 source paper. Google DeepMind's [formal-papers-2023 project for arXiv:2301.10349](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2301.10349) covers Sections 2–5 (the Schur-equation main theorem); its README does not claim Section 6's Conjecture 2.
