# SO2 — Analytic infeasibility witnesses for two-bath Lindblad steady states

**Priority: provisional mathematical first and provisional scoped Lean first (2026-12-08).**

The submitted manuscript constructs an explicit two-entry population witness and a Frobenius residual bound for two boundary-local qubits. Under common positive bath spectral shape, positive bath temperatures and couplings, isotropic XXZ and `0 < |g| < omega0/2`, the microscopic four-cycle yields unequal singlet/triplet populations and an analytic no-go throughout that open parameter region. This meets the alternative explicit-witness target of [SO2](https://openquantumproblems.com/new-problems), subject to independent mathematical review; it is not an official accepted solution or a claim of classification for arbitrary systems.

## Scope and prior work

- [Sarma et al., arXiv:2602.01794v2](https://arxiv.org/html/2602.01794v2) establish the two-bath SDP and numerical no-go examples; [their code](https://github.com/lo568los/LimitationLindbladians) uses MATLAB/Python.
- [Tupkary et al., 2022](https://arxiv.org/abs/2105.12091) and [Tupkary et al., 2023](https://arxiv.org/abs/2301.02146) establish underlying limitations and the local thermalization SDP.
- Literature and GitHub searches did not identify the same explicit certificates or a prior matching Lean artifact. This is provisional, not a proof of global priority.
- The all-N extension is subject to the manuscript's nondegeneracy and reflection/eigenbasis hypotheses; the unrestricted degeneracy cases are not certified. The spectral shapes in the two-bath non-equilibrium proof must be proportional, as specified in Section 4.
- The manuscript's abstract uses inconsistent theorem numbering; body Sections 2–5 identify the intended statements.

## Artifacts and verification

- [Original manuscript](SO2_Lindblad_Witnesses_Manuscript.md)
- [Lean source](SO2_Lindblad_Witnesses.lean)
- [Numerical replay script](verify_SO2_lindblad_witnesses.py)

The source manuscript reports Lean 4.36.0, twelve main algebraic results, zero sorry and no custom axioms, and four Python verification suites passing. This build report is accepted; the repository CI independently replays the supplied source. Lean proves ordered-field algebraic residual identities, witness bounds/existence, four-cycle inequality and a weighted-average inequality. It does not encode the full complex matrix GKSL/Redfield derivations, the U(1) selection rule, LP strong duality, or spectral derivation. The physical model bridges remain mathematical arguments in the manuscript, not end-to-end Lean verification.

```sh
lean +leanprover/lean4:v4.36.0 SO2_Lindblad_Witnesses.lean
```

Original files preserved. Research and formalization prepared with AI assistance.
