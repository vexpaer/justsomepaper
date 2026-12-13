# Formalization coverage audit — MO 518328

## Verdict

**Partial Lean formalization; not end-to-end Lean verification of the four mathematical conclusions.**

The supplied README says that all four theorems are formalized. Inspection of the actual Lean theorem statements does not support that blanket claim. The package is still substantial: seven Lean files, 1,559 lines, `Init`-only imports, no `sorry`, `admit`, `axiom`, or `native_decide` tokens found in the source. The supplied report says Lean 4.36.0 `lake build` passed 16/16. Per the audit instruction, that build report is accepted without a second local Lean compilation; the issue here is theorem coverage, not build success.

## What Lean does formalize

- Q1: exact integer principal-minor and Hurwitz-sign certificates for the two rational witnesses, including the specified diagonal scaling counterexample.
- Weighted LDS: abstract positive-diagonal scaling lemmas and the 2×2 sharpness witness.
- The $Y=I_2$ subfamily: positivity of the explicitly defined 38-monomial right-hand-side expression under the stated inequalities.
- $B_{sep}$: the P-matrix certificate, the unscaled scalar inequality $\Delta_3(B_{sep})>0$, and the rank-two PSD dual proof that $B_{sep}$ is not LDS.

The master theorem `MO518328.mo518328_master_resolution` bundles these algebraic statements.

## What remains outside Lean

1. **Spectral bridge:** no formalized quartic Routh–Hurwitz theorem is provided to convert the signs of the coefficients and $\Delta_3$ into positive stability.
2. **$I_2$ identity:** `delta3_I2_rhs_pos` proves positivity of a manually defined expression, but there is no Lean theorem equating that expression with the actual $\Delta_3(DB_{I_2})$. The supplied SymPy verifier checks this polynomial identity exactly.
3. **$B_{sep}$ all-diagonal scaling:** `B_sep_int_hurwitzDelta3_pos` proves only the scalar, unscaled inequality. The Lean master theorem does not prove positivity of $\Delta_3(DB_{sep})$ for every positive diagonal $D$. The supplied SymPy verifier independently expands that polynomial and checks all 38 coefficients are strictly positive.

Consequently, the main D-stability results are established in the mathematical manuscript by exact algebra and the classical Routh–Hurwitz criterion, with exact-rational SymPy replay, but are not end-to-end Lean-verified.

## Reproducibility

Run `python3 verify_mo518328.py` for the exact rational checks. To replay the supplied Lean build, unpack `original_submission_bundle.zip`, then run `lake build` from its root.
