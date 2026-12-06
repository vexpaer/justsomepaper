# MO 514150 — i-Rigid Modules as Open Orbits

**Author:** Ximing Wang.

**Mathematics priority:** 🟡 Provisional first conceptual resolution of the i-rigid homotopy/open-orbit characterization and universal obstruction sequence.  
**Lean priority:** 🟡 Provisional first encoding of the limited abstract/combinatorial scope below.  
**Classification:** papers/ — the mathematical manuscript is the primary result; the accompanying Lean source is partial.  
**MathOverflow:** [Question 514150](https://mathoverflow.net/questions/514150/modules-determined-by-their-top-and-socle) — no posted answer was present in the 2026-12-06 audit snapshot.

## Main result

Let A be a finite-dimensional algebra over a field k, and let 0 → ΩX → P → X → 0 and 0 → X → I → Ω⁻X → 0 be minimal projective and injective presentations. Put fX = jπ : P → I and C_X = (P → I).

The manuscript proves the obstruction sequence
0 → Ext¹_A(X,X) → Hom_Kb(C_X,C_X[1]) → Hom_A^proj(ΩX,Ω⁻X) → 0,
where Hom_Kb(C_X,C_X[1]) is Hom_A(P,I) modulo fX End_A(P) + End_A(I) fX.

Consequently, i-rigidity is equivalent to rigidity of this projective-to-injective two-term complex. The tangent map of the Aut(P)×Aut(I)-action at fX is surjective exactly when the module is i-rigid; this implies an open orbit. The converse from open orbit to infinitesimal rigidity requires a separable orbit map (for example, in characteristic zero). The manuscript also proves the projective/injective factorization equivalence and duality under k-linear duality.

## Examples and rank explanation

- For the linearly oriented kA3, S0⊕S2 is rigid but not i-rigid, while S1 is neither projective nor injective but is i-rigid.
- For kAn/J², n≥3, the manuscript constructs a basic i-rigid family with (n−1)+ceil(n/2)=floor((3n−1)/2)>n summands and proves the factorization-vanishing statement.
- The 2n upper bound and top/socle uniqueness are already stated in the MathOverflow question. The manuscript gives a rank-theoretic explanation; it does not claim the numerical bound as a new result.

## Prior work

- Bongartz–Smalø (1986), [Modules determined by their tops and socles](https://doi.org/10.1090/S0002-9939-1986-0813804-0): the stated result concerns modules in preprojective components.
- Bakke–Smalø (1987), [Modules with the same socles and tops as a directing module are isomorphic](https://doi.org/10.1080/00927878708823409): the hypothesis is that the reference module is directing.
- Bautista–Pérez (2006), [On modules and complexes without self-extensions](https://doi.org/10.1080/00927870600640250), prove that rigid modules are determined by their top and first syzygy; Smalø (2007), [Modules determined by their tops and first syzygies](https://doi.org/10.1080/00927870601142165), gives an elementary proof. This uses ΩX rather than soc X and does not state the i-rigid condition. The audit did not find an equivalent general i-rigid homotopy/open-orbit result; priority remains provisional.

## Formalization scope

The Lean package is partial:

1. HomologicalEquivalence.lean proves lifting, factorization and null-homotopy criteria in a user-defined preadditive category with supplied projective/injective presentation data. It does not construct the concrete category mod(A), an Ext vector-space object, or the full short exact sequence as a vector-space sequence.
2. RankBound.lean proves the integer-linear-algebra implication from a supplied uniqueness hypothesis to m≤2n; it does not derive module-theoretic uniqueness from i-rigidity.
3. Separations.lean encodes the A3 calculation arithmetically and the radical-square-zero examples using hand-specified combinatorial predicates. It does not construct the actual module categories or prove the encoding faithful.
4. Algebraic groups, orbit maps, tangent spaces and Zariski-open geometry are not formalized.

The supplied Gemini report says the Lean 4.36.0 build passed; that report is accepted without a second local compilation. The source has no sorry placeholders. The Python verifier was run locally on 2026-12-06 and all five suites passed; these are finite consistency checks, not proofs of the general theorems. Repository CI independently rebuilds the Lean package, runs the verifier and builds the manuscript.

## Files

- [Manuscript PDF (release asset)](https://github.com/vexpaer/justsomepaper/releases/download/mo514150-irigid-modules-v1.0.1/paper.pdf)
- [Revised TeX source](paper.tex)
- [Lean source ZIP](MO514150_Lean_Source.zip)
- [Python verifier](verify_mo514150.py)
- [Lean axiom audit](Audit.lean)
- [Release notes](RELEASE_NOTES.md)

Original Drive source folder: [41_MO514150_iRigid_Modules_Top_Socle](https://drive.google.com/drive/folders/1QvXkk7JBQgpm4p3bMYRz59YjFSpKD0SG). The Drive TeX file is retained as the original submitted source; the revised TeX is maintained here.
