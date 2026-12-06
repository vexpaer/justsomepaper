# Deng–Hampton–Wang — all-even coorbital asymmetry for s ≥ 2

**Author:** Ximing Wang  
**Vexpaer & many AI**

## Result

For every even `N = 2k ≥ 4` and every real homogeneous exponent `s ≥ 2`, the manuscript proves the existence of ordered angles

`0 < θ₀ < ⋯ < θₖ₋₁ < π`,

whose Type-2 configuration `Θ = (θ₀, …, θₖ₋₁, −θₖ₋₁, …, −θ₀)` is reflection-symmetric and supports a strictly positive circulation/mass vector `μ` satisfying `Fₛ(Θ) μ = 0`. At least one reflected pair has unequal masses, and the stabilizer of the weighted configuration in `O(2)` is trivial.

For `s = 2` this is the logarithmic point-vortex interaction; for `s > 2` the pair force is `fₛ(φ) = sin(φ) ((2 sin(|φ|/2))⁻ˢ − 1)`.

## Proof architecture

1. Minimize the pair energy for a strictly positive reflection-symmetric mass vector on a collision-free ordered chamber. The lower bound and endpoint blow-up of the potential force a minimizer into the interior, where the gradient equations give a symmetric relative equilibrium.
2. Reflection symmetry and skew-symmetry of the interaction matrix give the block identity `A₋ = −A₊ᵀ`. Thus a symmetric kernel vector forces a nonzero antisymmetric kernel vector.
3. Perturb the symmetric positive mass vector along that antisymmetric kernel direction. A sufficiently small perturbation preserves positivity; separated mass bands force every weighted `O(2)` symmetry to be the identity.

## Prior work and priority

- **Deng, Hampton & Wang (2022):** [arXiv:2203.00163](https://arxiv.org/abs/2203.00163), [SIAM DOI 10.1137/22M1475053](https://doi.org/10.1137/22M1475053). They prove Newtonian examples for `N = 4, 6, 8` and discuss extensions to other homogeneous potentials. Their conjecture concerned larger even `N` in the Newtonian problem.
- **Chuang (2026-11-08):** [DOI 10.5281/zenodo.24051852](https://doi.org/10.5281/zenodo.24051852). This later work proves the Newtonian `s = 3` result for every even `N ≥ 4`. Therefore the `s = 3` slice is prior art and is not claimed as new here.

**Mathematical priority: 🟡 provisional first proof** of the uniform theorem for every even `N ≥ 4` and every real `s ≥ 2`. The cited works establish important subfamilies, but do not state this all-exponent theorem.

**Lean priority: 🟡 provisional first end-to-end formalization** of the integer-exponent family `s ∈ ℕ`, `s ≥ 2`. Chuang's paper reports Lean verification of the algebraic block decomposition, a concavity lemma and the `N = 10` sign inequality, while explicitly listing steps not formalized; no complete prior Lean proof of the full theorem was located in the code search.

## Lean and numerical verification

`original_delivery.zip` preserves the supplied package, including the pure Lean 4.36.0 project (7 Lean files, 7,257 lines, 306 theorems/lemmas). Its stated build report is `lake build` 16/16, zero `sorry`, and `#print axioms` limited to `[propext, Classical.choice, Quot.sound]`. The new GitHub Actions workflow replays the build and audits the three main theorems.

The Lean theorem is polymorphic over the package's custom `CompleteOrderedField` interface and formalizes integer `s ≥ 2`; it is not an explicit Mathlib `ℝ` instantiation and does not formalize arbitrary real exponents. The analytic manuscript proof covers real `s ≥ 2`.

`verify_coorbital_vortex.py` was run independently during this audit: all 5 verification suites passed. Its `s = 1.5` cases are numerical experiments, not a proof for `1 < s < 2`.

## Artifacts

- [Manuscript PDF](paper.pdf)
- [Original delivery ZIP (PDF, TeX, Lean source, and original README)](original_delivery.zip)
- [Independent Python verification](verify_coorbital_vortex.py)
- [Scope and priority audit](SCOPE_AUDIT.md)
- [Lean CI workflow](../../.github/workflows/deng-hampton-wang-coorbital-asymmetry-lean.yml)
- [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/deng-hampton-wang-coorbital-asymmetry-v1.0.0)

## Scope

The supplied TeX states a broader `s > 1` theorem, but its complete variational proof establishes `s ≥ 2`; the `1 < s < 2` discussion is an unproved boundary-gradient extension. This repository's mathematical claim is restricted to real `s ≥ 2`. The full scope corrections and bibliographic correction are recorded in [SCOPE_AUDIT.md](SCOPE_AUDIT.md).

AI-assisted research and formalization. Priority assessments are provisional and are not external peer review.