# MO 434128 — Derived Subgroups of 2-Adic Principal Congruence Subgroups

Version: v1.0.0  
Author: Ximing Wang

## Results

- Complete all-level classification of Gamma_r' for SL_2(Z_2), with separate formulas for r=1 and r>=2.
- Exact subgroup indices and abelianization invariant factors.
- Constructive LDU, commutator, and 2-adic lifting proof.

## Verification

- Lean 4.36.0, Init only: end-to-end subgroup-characterization equivalences for r=1, r>=2, and the unified statement.
- Python: finite quotient, commutator, LDU/Hensel, abelianization torsion-profile, and r=1 generator-relation checks.
- CI compiles the corrected TeX source to mo434128.pdf.

## Formalization scope

The subgroup equalities are formalized in Lean. The subgroup-index and abelianization computations are manuscript-level proofs with independent finite checks; they are not claimed as Lean theorems.

## Release assets

- mo434128.pdf
- mo434128_derived_2adic_sl2.tex
- MO434128Lean.zip
- verify_mo434128.py
- README.md
- SCOPE_AUDIT.md
