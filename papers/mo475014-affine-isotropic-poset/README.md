# MO 475014 — Affine isotropic subspace poset

**Disposition (2026-12-12):** mathematical priority 🟡 provisional first scoped result; Lean priority 🟡 provisional first partial formalization; O.W.L. rating Pending.

## Scope

The supplied manuscript studies nonempty affine totally isotropic subspaces of a nondegenerate quadratic space over F₂. The provisional mathematical contribution recorded here is scoped to the proposed nerve equivalence with the affine polar graph clique complex, the recursive-atom-ordering proof candidate for a wedge-of-spheres homotopy type, the top-degree translation-invariant subspace, and the fixed-point dichotomy for translations.

The MathOverflow question was unanswered when checked. Targeted literature and code searches found no earlier source for this exact affine-poset homotopy statement or the stated top-degree invariant calculation. Priority is provisional, not a claim of exhaustive worldwide priority.

## Important scope limits

The manuscript's title and abstract describe a complete resolution of the module-structure question. The supplied artifacts do not establish that full claim.

- The cyclic-subgroup restriction theorem in Section 3.2 is stated without a proof. Python computes ranks of u − I only in the two n = 2 quadratic types; it does not verify the general-n formulas.
- The n = 2 Loewy-layer and endomorphism-ring claims in Section 3.3 are not computed by the supplied Python script and have no corresponding Lean declarations.
- Characteristic-zero trace identities are checked as arithmetic sums in small dimensions, but the code does not formalize the Lefschetz character argument.
- The full F₂[V]-module is not classified by the supplied results.
- The general RAO induction and shellability/homotopy theorem are not formalized in Lean. Their proof remains a provisional manuscript-level argument requiring independent mathematical review.

The original manuscript PDF and TeX are preserved verbatim under paper/; this README and SCOPE_REVIEW.md state the audited scope.

## Prior work

- [MathOverflow 475014](https://mathoverflow.net/questions/475014): no answer was present when checked on 2026-12-12.
- [SageMath: AffineOrthogonalPolarGraph](https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/classical_geometries.html): affine polar graphs are established objects.
- [Zhou–Wu, arXiv:2609.26240](https://arxiv.org/abs/2609.26240): studies orthogonal graphs, affine polar graph structure, cliques, cores, and automorphisms; the located source does not give the affine-poset homotopy or top-homology invariant results recorded here.
- Targeted GitHub searches for MO475014Lean and affine polar poset homology found no matching public implementation.

## Lean audit

The Drive README reports Lean 4.36.0, lake build 12/12, zero sorry, zero warnings, and no native_decide. That supplied build report is accepted; repository CI replays the build.

- Basic.lean: Boolean-vector addition, quadratic-form/polar-form identities, and selected hyperbolic-pair algebra; no nondegeneracy theorem for the concrete forms.
- Poset.lean: abstract affine-isotropic-subspace structure, translation action, stabilizer criterion, and anisotropic no-fixed-point lemma.
- Shellability.lean: helper lemmas and finite connectivity computations. rao_plus2_valid proves checkPrefixConnected, not the general RAO definition or induction.
- Homology.lean: arithmetic definitions for sphere counts and candidate cyclic ranks, parity of orbit multiplicity, and finite arithmetic identities. No simplicial chains, homology, group modules, socles, or Loewy filtrations are defined.
- sphereCount_odd proves parity of an integer expression; it does not connect that expression to the geometric order-complex Euler characteristic inside Lean.

No local Lean recompilation was performed for this intake. CI builds the supplied archive and audits forbidden placeholders.

## Python verification

The supplied script passed 5/5 suites.

- Test 1: finite poset counts and sphere-count arithmetic.
- Test 2: exact F₂ Betti numbers for (n, ε) = (2,+), (2,−), and (3,−).
- Test 3: finite prefix-neighbour connectivity checks; not a proof of the general RAO theorem.
- Test 4: fixed-point checks and exact rank(u − I) computations for n = 2, both quadratic types.
- Test 5: arithmetic Lefschetz-sum identities for n = 2, 3, 4; it does not calculate Loewy layers or endomorphism rings.

The script's broader test labels are not used as evidence beyond the assertions actually executed.

## Files

- Original manuscript: paper/source.tex and paper/original.pdf
- Lean archive: MO475014Lean.zip
- Python verifier: verify_mo475014.py
- Original Drive folder: https://drive.google.com/drive/folders/11I4kAs0fYEmW8Lmh-22c6WTnXP-THDtY
- Original Drive README: https://docs.google.com/document/d/10a2RWINZchQG7zsDC7ol1a7PzFSRUwmj-wTYWfZEJNI/edit

Unzip MO475014Lean.zip, enter MO475014Lean, and run lake build. Run python3 verify_mo475014.py from the project directory. Repository CI also compiles the manuscript and creates a release after main-branch verification succeeds.
