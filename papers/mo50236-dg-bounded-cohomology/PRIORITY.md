# Priority assessment — MO 50236

**Assessment date:** 2026-12-12  
**Mathematical priority:** 🟡 provisional first, scoped  
**Lean priority:** 🟡 provisional first for the core degree-one truncation theorem

## Mathematical result under review

The claimed new result is only the mixed-sign truncation theorem: A^i=0 for i≥2, d_A(A^0)=0, and A^1 A^1=0 imply that for a bounded-above DG-module M with H^{<a}(M)=0, the explicit K_p (for any p<a) is an acyclic DG-submodule and M/K_p is a bounded representative.

The manuscript no longer claims a general classification for MO 50236, a regularity characterization, a general nonnegative-DG-algebra theorem, or a degree-two obstruction theorem.

## Literature checked

1. Yekutieli, *Duality and Tilting for Commutative DG Rings*, arXiv:1312.6411v4 (2016), §1.4. It explicitly gives smart truncations for nonpositive DG-rings. This rules out novelty for the nonpositive truncation statement.
2. Mao–Wu, *Homological Invariants for Connected DG Algebras*, Communications in Algebra 36 (2008), 3050–3072, DOI https://doi.org/10.1080/00927870802110870, §1.6. It treats truncation constructions for cochain DG-algebras when A^0 is semisimple. This rules out novelty for that one-sided semisimple case.
3. Positselski, *Comodule-Contramodule Correspondence*, discussion of classical bounded DG-module settings, distinguishes nonpositive DG-rings and connected simply-connected nonnegative DG-rings from more general mixed-sign situations.
4. The MathOverflow 50236 question page inspected on 2026-12-12 has no posted answer.
5. Targeted searches for mixed-sign DG-module truncation with A^{≥2}=0, A^1 A^1=0, and for the explicit K_p formula did not locate the same theorem.

This supports only a provisional priority claim. It is not an exhaustive review of all books, theses, preprints, or non-indexed literature.

## Lean/code priority

- No corresponding path existed in vexpaer/justsomepaper at the checked main commit.
- Targeted GitHub code searches for MO50236 and degOneKp did not locate a matching formalization.
- The supplied Lean package reports a successful Lean 4.36.0 build. Per the user's instruction, that report is accepted; repository CI independently replays it.
- The core K_p construction and acyclicity are formalized. The generic quotient cohomology lemma is included in the package.
- The Lean algebra interface is abstract and does not encode all conventional DG-algebra axioms; see SCOPE_AUDIT.md.

## Conclusion

- Proof first: 🟡 provisional, limited to the mixed-sign degree-one square-zero theorem.
- Lean first: 🟡 provisional, limited to the core theorem under the abstract Lean interface.
