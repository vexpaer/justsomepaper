# Scope and priority audit

**Audit date:** 2026-12-07  
**Source folder:** `Round26_Vortex_Coorbital_Asymmetry`

## 1. Exact theorem counted

The result counted here is: for every even `N = 2k ≥ 4` and every **real** homogeneous exponent `s ≥ 2`, there exists a Type-2 reflection-symmetric coorbital configuration with strictly positive, reflection-asymmetric masses/circulations satisfying the equilibrium equations and having trivial weighted `O(2)` stabilizer.

The proof architecture is a collision-avoiding variational minimization, the reflection/skew block identity `A₋ = −A₊ᵀ`, and a small antisymmetric kernel perturbation preserving positivity while destroying every nonidentity weighted symmetry.

## 2. Scope corrections to the supplied manuscript

1. The supplied TeX states the main theorem for `s > 1`, but the complete proof in its main proof section is explicitly for `s ≥ 2`. For `1 < s < 2`, the potential is finite at collision; the supplied remark gives an inward-gradient argument and a numerical `s = 1.5` check, not a complete proof. This audit therefore excludes `1 < s < 2` from the theorem and priority claim.
2. The Lean theorem `homogeneous_coorbital_asymmetry` quantifies over natural-number exponents `s ≥ 2`. The analytic manuscript argument covers all real `s ≥ 2`; the real-exponent family is not fully formalized in Lean.
3. The Lean project is polymorphic over its own `CompleteOrderedField` structure. It contains no concrete Mathlib `ℝ` instance. The theorem is proved uniformly for every structure satisfying that interface; the intended real-number interpretation is mathematical, not a separate Lean instantiation.
4. The original TeX and README cite Deng–Hampton–Wang as pages 2259–2277. The correct journal pagination is **2080–2095**, *SIAM Journal on Applied Dynamical Systems* 21(3) (2022), DOI `10.1137/22M1475053`.
5. The original manuscript describes the result as resolving the open Deng–Hampton–Wang conjecture in all homogeneous potentials. The 2022 paper's stated open direction was larger even `N` for the Newtonian problem; its abstract separately notes generalization to other homogeneous potentials. Chuang's 2026 paper has since settled the Newtonian all-even case.

Original `paper.pdf`, TeX, and Lean source are preserved unchanged inside `original_delivery.zip`; this audit note controls the scope claimed by this repository entry.

## 3. Prior-art findings

- **Deng, Yiyang; Hampton, Marshall; Wang, Zhiqiang (2022),** “Symmetry and Asymmetry in the 1+N Coorbital Problem,” *SIAM J. Appl. Dyn. Syst.* 21(3), 2080–2095. [arXiv:2203.00163](https://arxiv.org/abs/2203.00163) · [DOI](https://doi.org/10.1137/22M1475053). The paper proves Newtonian cases `N = 4, 6, 8`; it also discusses other homogeneous potentials.
- **William Huanshan Chuang (2026-11-08),** “Symmetric relative equilibria with asymmetric positive masses in the Newtonian 1+N coorbital problem, for N = 10 and every even N ≥ 4.” [DOI 10.5281/zenodo.24051852](https://doi.org/10.5281/zenodo.24051852). It proves the Newtonian `s = 3` result for every even `N ≥ 4`. Its abstract states that Lean verifies the algebraic block decomposition, a concavity lemma and the `N = 10` sign inequality; it also says the paper identifies steps that are not formalized.
- GitHub code searches for `homogeneous_coorbital_asymmetry`, `type2_symmetry_breaking_trivial_O2`, the Chuang title and coorbital source terms found no matching complete prior Lean repository. Chuang's own description confirms that its Lean coverage is partial.

## 4. Separate priority decisions

- **Proof:** 🟡 Provisional first proof of the full uniform theorem for all even `N ≥ 4` and all real `s ≥ 2`. The Newtonian `s = 3` subcase is prior art; the novelty claim is the all-exponent theorem.
- **Lean:** 🟡 Provisional first end-to-end formalization of the integer-exponent family `s ∈ ℕ`, `s ≥ 2`. The Chuang formalization covers selected components, not the full theorem.
- **Repository placement:** `papers/`, because the mathematical proof is provisionally first. No duplicate entry is placed in `formalizations/`.

## 5. Verification evidence

- Supplied Lean report: Lean 4.36.0; 7 Lean files; 7,257 lines; 306 theorems/lemmas; `lake build` 16/16; zero `sorry`; reported axiom set `[propext, Classical.choice, Quot.sound]`. This report is accepted as supplied; no local Lean rebuild was performed for this audit. The repository CI now runs `lake build` and checks the main theorem axiom output.
- Independent Python run on 2026-12-07: all 5 verification suites passed. The numerical `s = 1.5` cases are not treated as proof of the `1 < s < 2` range.
- Repository search: no existing coorbital project entry was present in `vexpaer/justsomepaper` before this commit.