# MO 514150 — Priority and Prior-Work Audit

Audit date: 2026-12-06

## Mathematics

**Status: 🟡 provisional first.**

The priority claim is restricted to the manuscript's conceptual package:
- the projective-to-injective two-term complex C_X=(P→I);
- the obstruction short exact sequence relating Ext¹_A(X,X), Hom_Kb(C_X,C_X[1]), and projective-factorization maps;
- the resulting homotopy-rigidity criterion, projective/injective factorization equivalence, self-duality and open-orbit interpretation;
- the stated kA3 and kAn/J² examples.

**Not claimed as new:** the top/socle uniqueness assertion and the 2n summand bound are already stated in MathOverflow 514150. The manuscript gives a rank-theoretic explanation of the bound. The projective/injective factorization equivalence is also part of the problem's starting setup.

### Prior work checked

- K. Bongartz and S. O. Smalø, [Modules determined by their tops and socles (1986)](https://doi.org/10.1090/S0002-9939-1986-0813804-0). The stated result is for modules in preprojective components of Auslander–Reiten quivers.
- Ø. Bakke and S. O. Smalø, [Modules with the same socles and tops as a directing module are isomorphic (1987)](https://doi.org/10.1080/00927878708823409). The hypothesis is a directing reference module.
- R. Bautista and E. Pérez, [On modules and complexes without self-extensions (2006)](https://doi.org/10.1080/00927870600640250), prove that rigid modules are determined by their top and first syzygy; S. O. Smalø, [Modules determined by their tops and first syzygies (2007)](https://doi.org/10.1080/00927870601142165), gives an elementary proof. This is closely related homological background but uses ΩX rather than soc X and does not state the i-rigid criterion.
- Adachi–Iyama–Reiten's τ-tilting/open-orbit framework is related background, but concerns projective presentation spaces and a different rigidity condition.

These results do not state the same general i-rigid criterion. Exact-title and exact-phrase searches did not locate an equivalent published result.

### Priority evidence

- [MathOverflow 514150](https://mathoverflow.net/questions/514150/modules-determined-by-their-top-and-socle): the checked page had no posted answers.
- [GitHub code search: MO514150](https://github.com/search?q=%22MO514150%22&type=code).
- [GitHub code search: iRigid_iff_homotopyRigid](https://github.com/search?q=%22iRigid_iff_homotopyRigid%22&type=code).
- [GitHub code search: ses_exact_middle_and_psi_injective](https://github.com/search?q=%22ses_exact_middle_and_psi_injective%22&type=code).

No equivalent public implementation or paper was identified in these targeted searches. This is a provisional priority assessment, not a certification of worldwide firstness or peer review.

## Lean formalization

**Status: 🟡 provisional first, restricted to the encoded scope.**

The supplied source has 930 lines and 32 theorem declarations, no Mathlib imports, and no sorry placeholders. The user reports Gemini's Lean 4.36.0 build passed; intake accepted that report without a second local compilation.

Scope limits:
- HomologicalEquivalence.lean: abstract preadditive-category lifting/factorization and null-homotopy criteria under supplied presentation hypotheses.
- RankBound.lean: conditional uniqueness-to-2n integer-linear-algebra implication.
- Separations.lean: arithmetic and combinatorial encodings of the examples.

It does not formalize the concrete category mod(A), Ext as a vector-space object, the full obstruction sequence as a sequence of vector spaces, the actual module categories behind the hand-specified encodings, or the algebraic-group/orbit/tangent geometry. Thus the Lean claim is limited to these abstract and encoded statements; it is not an end-to-end formalization of the manuscript.

## Repository placement

The mathematical proof is the primary first result, so the entry belongs in papers/mo514150-irigid-modules/. The partial Lean package is included there and receives its own scoped Lean-priority note. No separate formalizations/ entry is created.
