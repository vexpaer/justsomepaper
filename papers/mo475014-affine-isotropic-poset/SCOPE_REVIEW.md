# Scope review — MO 475014

Audit date: 2026-12-12.

| Manuscript claim | Supplied evidence | Audit status |
| --- | --- | --- |
| Nerve equivalence with affine polar graph clique complex | Vertex-star cover; intersections have an affine hull as a minimum | Plausible manuscript-level proof |
| General RAO for affine poset | Induction on polar rank with hyperbolic-pair reduction | Provisional proof candidate; not Lean-formalized; recursive initial-segment conditions need independent review |
| Wedge-of-spheres homotopy type | Claimed RAO plus standard shellability implication | Provisional mathematical priority; not formally verified |
| Sphere-count formula and oddness | Direction-flag chain count; Python arithmetic checks | Formula checked computationally in stated cases; Lean proves parity only for its arithmetic definition |
| Exact V-fixed subspace / socle | Orbit-sum argument identifies top-boundary kernel with building top cycles | Plausible manuscript-level argument; not Lean-formalized |
| Fixed-point dichotomy | Translation stabilizer criterion in Lean; finite checks for n = 2 | Anisotropic implication formalized abstractly; finite checks cover both types for n = 2 |
| General cyclic-subgroup restrictions | Theorem stated in Section 3.2 without proof | Not accepted as established; Python verifies only n = 2 |
| n = 2 Loewy layers and endomorphism rings | Numerical claims in Section 3.3 | Not reproduced by supplied code; unverified |
| Characteristic-zero character | Formula in manuscript; arithmetic sum checked for n = 2, 3, 4 | Arithmetic check only; character-theoretic derivation not formalized |

## Lean coverage

The archive has five Lean source files and a Lake configuration, but no actual simplicial chain complex or homology construction.

- sphereCount_odd proves parity of the defined sphereCount integer expression; it does not prove the geometric sphere-count formula.
- anisoRank and isoRank define candidate rank formulas. The n = 2 equalities are arithmetic reductions, not proofs about homology modules.
- lefschetzTraceSum is an arithmetic expression; its zero identities do not prove a Lefschetz trace formula.
- face0_orbit_mult_even proves a power-of-two parity lemma; no orbit-sum chain map is defined.
- rao_plus2_valid checks a finite connectivity predicate, not the full RAO condition.

The supplied README reports lake build 12/12, 0 sorry, 0 warnings, and 0 native_decide. This is accepted as the submitted build report; repository CI replays it.

## Python coverage

All five suites passed. They check arithmetic counts, Betti numbers in three small cases, finite prefix-connectivity, n = 2 fixed-point/rank computations, and arithmetic Lefschetz-sum identities. Tests 3 and 5 have broader labels than their actual assertions. The script does not compute Loewy layers or endomorphism-ring dimensions.

## Disposition

Mathematical priority is 🟡 provisional for the homotopy-type and top-degree invariant results. Lean priority is 🟡 provisional only for selected auxiliary formalization. General shellability, actual homology, cyclic restriction theorem, and complete modular structure are not claimed as Lean-verified or fully established by this entry.
