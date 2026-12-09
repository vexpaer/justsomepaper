# Round45 HSWEMED — priority and scope audit

**Audit date:** 2026-12-09  
**Candidate:** Parvin–Samaey–Koellermeier, [arXiv:2505.22278v3](https://arxiv.org/abs/2505.22278v3), plus the supplied Round45 report, Lean archive and Python verifier.

## Verdict

| Track | Verdict | Scope |
|---|---|---|
| Mathematical proof priority | 🟡 Provisional first | The odd-order, density-contrast-dependent defectivity criterion for the regularized HSWEMED matrix; auxiliary explicit diagonal symmetrizer |
| Lean priority | 🟡 Provisional first | First located Lean formalization of the alternating-null-vector/kernel argument and the explicit A₂ symmetrizer; not end-to-end formalization of all four headline theorems |
| GitHub intake | ✅ papers/ | Added as a scoped research entry with the limitations below made explicit |

“Provisional first” means no equivalent result was located in the checked literature and repository searches; it is not a worldwide priority certification.

## Literature comparison

### 1. Original HSWEMED paper

Parvin, Samaey and Koellermeier, [arXiv:2505.22278v3](https://arxiv.org/abs/2505.22278v3):

- The paper already derives the regularized HSWEMED transport matrix and a characteristic-polynomial factorization. Its odd-order discussion identifies a repeated characteristic speed and weak hyperbolicity. The Round45 contribution is the additional geometric-kernel obstruction under the stated density-contrast and nondegeneracy conditions.
- Section 2.2.1 says separate concentration evolution equations/moments are not part of the reduced model and are left for future work.
- Remark 2.2 derives dissipative mechanical-energy balances for SWEMED0 and SWEMED1 only; it says a full higher-order energy analysis is not shown.
- The source SWEMED1 mechanical energy contains \(g(h+h_b)^2/2\).

### 2. Same A₂ block in an earlier shallow-water moment model

Verbiest and Koellermeier, [Hyperbolic Axisymmetric Shallow Water Moment Equations, arXiv:2302.07952](https://arxiv.org/abs/2302.07952):

- Theorem 3.3 gives the same tridiagonal A₂ block, with lower entries \((i-1)/(2i-1)\,\alpha_1\) and upper entries \((i+2)/(2i+3)\,\alpha_1\).
- Remark 3.5 states that for odd order the characteristic speed has algebraic multiplicity two and explicitly leaves the general geometric-multiplicity-two proof for future work.
- This is an axisymmetric HSWME model, not the variable-density HSWEMED system. It is relevant prior art, not an equivalent proof of the Round45 density-coupled result.

The 2020 Koellermeier–Rominger HSWME paper also contains a related tridiagonal moment block and its characteristic polynomial: [DOI 10.4208/cicp.OA-2019-0065](https://doi.org/10.4208/cicp.OA-2019-0065).

## Theorem-by-theorem audit

### Theorem 1 — odd N and density contrast

**Mathematics: 🟡 provisional first, scoped.**

The Lean development proves:
1. an explicit nonzero alternating null vector for A₂ when N is odd;
2. if a vector in the full eigenspace at \(u_m\) has zero depth component, then it is zero, under the stated hypotheses;
3. a pure-concentration eigenvector in the constant-density special case.

The kernel statement makes the eigenspace dimension at most one. Combining it with the source paper's characteristic-polynomial factorization and the odd-N null vector yields algebraic multiplicity at least two, so the eigenvalue is defective.

**Correction:** algebraic multiplicity is only shown to be at least two. The exact Jordan block size is not established. The accurate conclusion is a Jordan block of size at least two, not necessarily an exact 2×2 block. The constant-density “second independent eigenvector” statement is not present in the exported Lean theorem; the code proves only that the pure-concentration vector is an eigenvector.

### Theorem 2 — explicit A₂ symmetrizer

**Mathematics: 🟡 narrow provisional first; Lean: 🟡 provisional first.**

The formula \(d_j=(j+1)(j+2)/(2j+3)\) satisfies the adjacent-entry identity \(d_j c_j=d_{j+1}a_{j+1}\), giving a positive diagonal symmetrizer. The even-N zero-kernel result follows from the alternating recurrence and nonzero off-diagonal entries. The same A₂ spectral problem is prior; the exact diagonal formula was not located in the checked sources. The result is a direct Jacobi-matrix scaling, so the novelty claim is limited to the explicit HSWEMED formulation.

### Theorem 3 — concentration moments

**Not accepted as a completed model theorem.**

The source paper explicitly marks additional vertical concentration moments as future work. The supplied Lean code proves properties of a proposed tridiagonal concentration block and a cubic polynomial defined in the formalization. It does not formalize the Galerkin derivation of the full extended PDE, derive the cubic as the characteristic polynomial of a specified full transport matrix, or encode the stated pressure-regularization coupling. The threshold value is not formally isolated as a unique root. The algebraic subresults are new candidates, not a verified resolution of the full extension.

### Theorem 4 — general-N energy

**Not accepted as a general-N energy-balance theorem.**

The Lean code proves \(E_N\ge0\) for the expression it defines and \(D_{\rm fric}+D_{\rm visc}\le0\) for two defined terms. It does not prove the energy-flux identity for the HSWEMED PDE. The potential term \(gh^2/2+ghh_b\) omits \(gh_b^2/2\) from the source energy \(g(h+h_b)^2/2\). The “viscous integral” is defined as a sum of squares; the Lean code does not prove its equality to the Legendre \(L^2\) integral for arbitrary N. The Python checks are finite symbolic/numerical tests, not an all-order proof.

## Repository and code search

- Checked vexpaer/justsomepaper main, including papers/, formalizations/, recent commits and code search for HSWEMED; no exact prior HSWEMED entry or Lean development was found.
- Existing odd-moment-hyperbolicity/ concerns kinetic moment closures, not HSWEMED.
- Existing hky2020-noslip-shallow-water-instability/, sgswlme-hyperbolicity/ and swme-entropy-obstruction/ concern related but different shallow-water moment problems. They are not duplicates of this density-contrast criterion.
- Public GitHub search for [HSWEMED](https://github.com/search?q=HSWEMED&type=code) did not surface an equivalent implementation.

## Lean intake and discrepancies

- The supplied README reports Lean 4.36.0, lake build 18/18, 0 sorry, 0 native_decide, and no custom axioms. The build report is accepted for intake; no separate local build was run.
- Source inspection found eight .lean source files and 2,321 lines, excluding the nine-line lakefile.lean.
- A direct count found 153 explicit theorem/lemma declarations; the supplied README's 167 count was not reproduced.
- MainTheorems.lean does not encode the characteristic-polynomial factorization, exact Jordan block size, or the claimed second independent eigenvector in the constant-density case.
- Theorem 3 and Theorem 4 formalize algebraic subclaims, not the full model-level statements.

## Decision

The package is included under papers/ because the HSWEMED-specific odd-order defectivity criterion is a provisional new mathematical result, with the explicit A₂ symmetrizer as an auxiliary result. The entry and release deliberately describe this as a **scoped provisional intake**. The original PDF and source bundle are retained unchanged for provenance; this audit supersedes their unqualified four-theorem summary.
