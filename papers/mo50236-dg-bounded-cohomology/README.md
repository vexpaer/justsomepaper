# MO 50236 — A truncation theorem for mixed-sign DG-modules

**Mathematical priority:** 🟡 provisional first, scoped to the mixed-sign degree-one square-zero case.  
**Lean priority:** 🟡 provisional first for the core truncation theorem.  
**Status:** partial answer to [MathOverflow 50236](https://mathoverflow.net/questions/50236/for-which-dg-algebras-is-a-dg-module-with-bounded-cohomology-quasi-isomorphic-to).

## Main result

Let A be a cohomologically graded DG-algebra with A^i=0 for i≥2, d_A(A^0)=0, and A^1 A^1=0. If M is bounded above as a complex and H^n(M)=0 for n<a, then for every p<a the explicit graded subgroup

~~~text
K_p^n = M^n                         (n < p)
K_p^p = B^p(M) + A^1 M^(p-1)
K_p^(p+1) = A^1 B^p(M)
K_p^n = 0                           (n > p+1)
~~~

is an acyclic DG-submodule. Hence M/K_p is supported in [p,b] and the quotient map is a quasi-isomorphism.

This is a scoped result, not a full solution of the general MathOverflow question.

## Verified follow-up (2026-12-22)

[Canonical degree-one truncation supplement](../../research/mo50236-degree-one-truncation/): the only algebra hypothesis is now A^i=0 for i>1. No assumption on d_A(A^0) or strict boundedness of M is required: bounded cohomology in [a,b] suffices for a bounded DG representative in [a−1,b+1] through an explicit upper-submodule/lower-quotient zigzag. The three new Lean modules verify the canonical kernels, upper submodules, actual quotient action, boundedness and both cohomology maps (Lean 4.36.0; 15 audited declarations; propext and Quot.sound only). As before, the formalization uses the degreewise interface, and does not assert freeness or a proof of the unrestricted MO statement. The original release below remains its original scope.

## Prior-art boundary

- Nonpositive smart truncation is standard; see Yekutieli, *Duality and Tilting for Commutative DG Rings* (arXiv:1312.6411v4), §1.4.
- Nonnegative truncation over a semisimple degree-zero part is treated by Mao–Wu, *Homological Invariants for Connected DG Algebras* (2008), §1.6.
- Targeted searches did not locate the same mixed-sign K_p construction. Priority is therefore provisional, not definitive.
- The supplied draft cited arXiv:2108.00984 for DG-module truncation. That identifier is actually Lin–Miller Eismeier, *Monopoles, twisted integral homology, and Hirsch algebras*; the incorrect citation has been removed from the corrected manuscript.

## Corrections to the supplied draft

The publication version retains the degree-one square-zero theorem and removes claims that were not established:

1. The nonpositive smart-truncation result is prior art.
2. The proposed converse in Q2 treated the residue field as a DG-module concentrated in degree zero without requiring the image of d_A(A^-1) to act trivially; the argument is invalid in general.
3. The nonnegative regular-ring application did not establish projectivity of ker d^{b+1}, so the required splitting was not proved.
4. The degree-two witness did not establish minimality of the support interval or a general truncation obstruction. Its Lean code also did not prove H^0(N) ≅ Z and 2[u] ≠ 0 as complete theorems.

## Lean verification scope

The supplied Lean 4.36.0 report states lake build 16/16, zero sorry, zero warnings, and axioms propext and Quot.sound. The repository CI rebuilds the supplied archive.

- DegOneExt.lean formalizes the K_p construction, DG-submodule closure, acyclicity and bounded quotient.
- Basic.lean contains a general quotient_cohomology_iso lemma; together with degOneKp_acyclic, it yields the cohomology isomorphism of the quotient map.
- NonPositive.lean and NonNegative.lean formalize supplementary one-sided truncation results; the latter is conditional on the stated split complement.
- MixedWitness.lean formalizes boundedness, acyclicity away from degree zero, and nontriviality of one generator for the degree-two example. It does not formalize the full H^0 ≅ Z calculation or nonvanishing of 2[u].

**Formalization boundary:** the Lean DGAlg structure is an abstract interface. It does not include explicit fields for associativity and unit compatibility of multiplication or the derivation law for d_A. The DGMod interface includes an associative unital action and a differential-action rule with an existential sign. Every conventional DG-algebra/module satisfying the manuscript's hypotheses supplies such data, but the formalization does not prove that instantiation bridge. The general theorem is stated and proved in the manuscript with the usual DG-algebra axioms.

The Python script contains four exact-arithmetic finite-model checks. Check 3 is the direct finite example for the new theorem; the others are supplementary examples. These checks are sanity tests, not proofs of the general theorem.

## Files and reproduction

- paper/mo50236_dg_bounded_cohomology.tex — corrected standalone manuscript.
- lean/MO50236Lean.zip — supplied Lean 4.36.0 source archive.
- verify_mo50236.py — exact-arithmetic example checks.
- PRIORITY.md — literature and code-priority assessment.
- SCOPE_AUDIT.md — correction log and formalization boundaries.
- RELEASE_NOTES.md — release scope.

~~~bash
unzip -q lean/MO50236Lean.zip -d /tmp/mo50236
cd /tmp/mo50236/MO50236Lean
lake build
lake env lean MO50236Lean/Main.lean
python3 ../../verify_mo50236.py
~~~

CI compiles the manuscript PDF and attaches it to the GitHub release.
