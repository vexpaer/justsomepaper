# Scope audit — MO 370016

## Exact target

The original question fixes a morphism of distinguished triangles
C → A[0] → B[0] → C[1] → C' → A'[0] → B'[0] → C'[1]
with vertical maps h, f, g, h[1], asks whether injectivity of f and g forces cone(h) to be quasi-isomorphic to [coker(f) → coker(g)], and leaves h arbitrary subject to triangle compatibility.

The manuscript separates this from the canonical functorial chain map h₀=(f,g). The canonical case is true. The arbitrary-h statement is false.

## Public prior-art checks

- [MathOverflow 370016](https://mathoverflow.net/questions/370016/cone-of-a-morphism-of-complexes-that-are-concentrated-in-degree-0-and-1): no posted answer in the checked snapshot. The comments identify the arbitrary choice of h as the unresolved issue and speculate that changing it may change the cone.
- [Math.SE 2513848](https://math.stackexchange.com/questions/2513848/cones-of-a-morphism-of-distinguished-triangles/2515484): earlier examples about non-functorial cone completions and failures of a naïve third row. These do not settle the special two-term/injective-map question.
- [OMA statement](https://github.com/lefttosolve2/open-math-agents/blob/6c868106179bd61705ef1bdeb23e9090e268a4a0/statements/mo-370016.lean): formalizes twoTermHom hcomm, the canonical chain map determined by f and g. It does not quantify over arbitrary h.
- [OMA proof](https://github.com/lefttosolve2/open-math-agents/blob/6c868106179bd61705ef1bdeb23e9090e268a4a0/proofs/mo-370016.lean): proves that canonical-map target and supplies a counterexample when injectivity is dropped. It is not a prior formalization of the present counterexample, where f and g remain injective and h is perturbed.

## Mathematics: proved in the manuscript

- The functorial cone theorem for h₀.
- The exact quotient description of Δ(u,u') and its canonical injection into the indicated Ext¹ kernel; the isomorphism condition when B is projective (or the stated weaker lifting condition).
- The sufficient uniqueness criteria.
- The explicit Z family for every n≥2 and the local-Artinian example over F₂[x]/(x²).

The novelty claim is scoped to the arbitrary-triangle-morphism obstruction and these explicit counterexamples. Standard mapping-cone and long-exact-sequence arguments are credited as background.

## Lean: actually formalized

- Custom additive-group, quotient, two-term-complex, and cone-homology definitions.
- Canonical cone-to-quotient homology comparisons in degrees 0 and 1, plus an H⁻¹ vanishing lemma.
- Chain-level perturbation data βu=0, an explicit witness s with u's=β, liftability criteria, and invariance under perturbations that lift through a map vanishing on im(u).
- The integer counterexample family and its torsion/torsion-free homology distinction.
- The local-Artinian example's F₂-vector-space invariants and the nontriviality of the nilpotent x-action.

## Lean: not formalized

- The derived category D(R) and its distinguished triangles.
- The general theorem identifying all compatible h with h₀+Δ(u,u').
- The exact quotient formula for Δ(u,u') and its Ext¹ embedding.
- The interpretation of the chain-level homotopy witness as a morphism of distinguished triangles in the ambient derived category.
- A full R-module category model for the local-Artinian example.

The supplied Lean package reports a 14/14 build with no sorry; repository CI rebuilds the project. Its original root/module header comments overstate the formalization scope; patch_lean_scope.py corrects those comments before CI builds and before the corrected source archive is attached to the release. The patch changes comments only. The build status and mathematical coverage are distinct.

## Python checks

The Python script has five sanity-check suites. It checks representative integer parameters 2≤n≤15, selected finite-field cases, 50 random finite-dimensional cone comparisons, representative obstruction-quotient counts, and the n=4 extension-class examples. These computations are not a proof of the all-n theorem or the general Ext¹ classification.
