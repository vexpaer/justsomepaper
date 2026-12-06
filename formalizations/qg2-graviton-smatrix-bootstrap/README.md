# QG2 — graviton S-matrix bootstrap (scoped Lean-only formalization)

**Mathematical priority: ❌ not first. Lean priority: 🟡 provisional first equivalent Lean formalization of this exact QG2-specific package.**

## Official problem status and scope

The official [Open Quantum Problems QG2 entry](https://openquantumproblems.com/p/QG2) remains **Sharp · Open**. It asks for a proof of the lower bound alpha >= alpha_string approx 0.1389 over the full ten-dimensional, maximally supersymmetric, non-perturbative graviton S-matrix bootstrap admissible set, or a fully certified amplitude below that value.

This project is **not a solution or disproof of QG2**. The supplied manuscript itself classifies the work as **Improved (Structural & Machine-Checked Formalization)**. It does not formalize the full admissible S-matrix space, the complete crossing/analyticity/high-energy hypotheses, all higher-spin and inelastic channels, or the global alpha-bound/counterexample.

## Prior mathematics

The mathematical statements formalized here are established algebraic and analytic inequalities:

- The Mandelstam identities follow from s+t+u=0 and standard symmetric-polynomial algebra.
- Positivity, the support-gap bound and log-convexity of moments are standard consequences of a nonnegative finite discrete measure. The general finite-sum Cauchy–Schwarz inequality is already available in Mathlib as Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul.
- The partial-wave unitarity disk and elastic-boundary condition are standard consequences of partial-wave unitarity.
- The comparison 0.124+0.003<0.138949 is an exact integer comparison of a published numerical extrapolation interval, not a certified QG2 counterexample.

Relevant prior sources:

- Guerrieri, Penedones and Vieira, [Where is String Theory?](https://arxiv.org/abs/2102.02847), PRL 127 (2021).
- Guerrieri, Murali, Penedones and Vieira, [Where is M-theory in the space of scattering amplitudes?](https://arxiv.org/abs/2212.00151), JHEP 06 (2023).
- Caron-Huot, Mazáč, Rastelli and Simmons-Duffin, [Sharp Boundaries for the Swampland](https://arxiv.org/abs/2102.08951) (2021).

## Formalized scope

The standalone Lean 4.36.0 source uses Lean's core library only and contains 18 theorem declarations:

1. Three crossing-symmetric Mandelstam polynomial identities on s+t+u=0.
2. Positivity of finite discrete spectral moments, the support-gap upper bound, and the Hankel/log-convexity inequality M_(n+1)^2 <= M_n M_(n+2).
3. The scalar partial-wave unitarity-disk equivalence, elastic saturation equivalence, and elementary bounds implied by the disk.
4. Three concrete finite decide certificates.

The moment results apply to finite discrete nonnegative measures with nonnegative support; they are not a formalization of the full QG2 dispersion relation. The partial-wave result is a scalar algebraic disk statement, not a full multi-channel S-matrix construction. The three certificates check concrete examples only.

## Lean priority assessment

- **Mathematical priority: ❌ not first.** The mathematical identities and inequalities have prior proofs in the literature and standard mathematics.
- **Lean priority: 🟡 provisional first for this exact integrated QG2-specific package.** Targeted searches of the official OQP Lean-formulation catalogue, the complete vexpaer/justsomepaper tree, public GitHub exact theorem identifiers, and Lean/S-matrix search terms found no equivalent package. This is a scoped provisional assessment, not a claim of first-ever formalization of the underlying general inequalities.
- Mathlib's general finite-sum Cauchy–Schwarz theorem is prior Lean infrastructure; no priority is claimed for that result.

## Verification and audit

The supplied verification report states Lean 4.36.0 passes, with 0 sorry and 0 native_decide. The source contains 12 explicit axiom audits, including all three finite certificates. The accompanying Python verifier checks all four result families and passes.

The repository Lean source is 323 lines; the manuscript states 347 and the Gemini intake summary states 356. The final Lean 4.36.0 CI completed successfully (4 build jobs), and all four Python verification groups passed. The actual 12 axiom audits show that eight non-certificate theorems depend on [propext, Quot.sound], while eft_hankel_cauchy_schwarz additionally depends on Classical.choice. All three finite certificates have no axiom dependencies. There are no sorry, native_decide uses, or custom axiom declarations. This resolves the source-manuscript claim that Classical.choice is absent: it is used transitively by the Hankel theorem.

## Reproduction

~~~bash
cd lean
lake build
lake env lean QG2_Graviton_SMatrix_Bootstrap.lean
cd ..
python3 verify_QG2_smatrix_bootstrap.py
~~~

CI and automatic release: [workflow](../../.github/workflows/qg2-graviton-smatrix-bootstrap-lean.yml) · [successful run](https://github.com/vexpaer/justsomepaper/actions/runs/47703693014) · [v1.0.0 release](https://github.com/vexpaer/justsomepaper/releases/tag/qg2-graviton-smatrix-bootstrap-v1.0.0).

## Original source artifacts

- [Original Drive folder](https://drive.google.com/drive/folders/13ThYr69nnfxuv0QlRvQCqAInXG9IxTW_)
- [Original manuscript Google Doc](https://docs.google.com/document/d/1ol6UeZm3KVndUic1U2f048FjUlyzuSff2cL1IcxmZN4/edit)
- [Original Lean Google Doc](https://docs.google.com/document/d/14HXc3zbrWEEunkQELd0g7B5bz17b4Ya5ucamO2deTFM/edit)
- [Independent Python verifier](https://drive.google.com/file/d/1jW8m3SRSGXhOUMW2TPXuaK-qgKQqrjA0/view)
