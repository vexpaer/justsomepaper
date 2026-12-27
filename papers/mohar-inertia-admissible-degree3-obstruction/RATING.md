# O.W.L. assessment — December 25, 2026

**Provisional P / 51** (policy [v1.3](../../RATING_POLICY.md)).

- difficulty: 13
- originality: 13
- importance: 10
- reach: 8
- history attention: 4
- method innovation: 3

Gemini2 G2-01 original symmetrized LP is prior (Eriksson); independent full-support Boolean ring coefficient and exact layer-integrality budget exclude q≥10 for admissible polynomials with negative degree ≤3, a strengthening beyond prior continuous exclusion q≥13. Three exact human integer cases and 23,958 checks plus 100 Boolean transforms. Not an improvement of exponent 8/3 or general graph Problem 4.1. No Lean; priority provisional.

[Priority](PRIORITY.md) · [Proof](paper.pdf). No external acceptance or Lean claim.


## December 25 R2 reassessment

**Provisional P/55** (14 difficulty,14 originality,10 importance,9 reach,4 history attention,4 methodology). Gemini2 R2 original symmetry-restricted floating MILP remains HOLD; independently derived exact negative-degree-four bound q≤16. Five-node Lagrange certificate at q=17 bounds top integer coefficient and residual budget; full-support Boolean identity forces complementary high-degree support pair (7,10) or (8,9); 12 remaining high-layer profiles and 29,592 exact integer layer vectors have zero survivors. Restriction excludes every q≥17. Prior Eriksson continuous relaxation and earlier q≤9 credited. No improved graph exponent or general polynomial-bound proof, no Lean. Difficulty, originality, reach and methodology +1 for the degree-four exact budget and reusable integer layer exclusion beyond the previous degree-three scope; no double-credit for the continuous bound or original graph importance.


## December 25 R4 reassessment

**Provisional P/62** (16 difficulty, 17 originality, 10 importance, 10 reach, 5 history attention, 4 methodology). For admissible Boolean polynomials with negative degree bound s, q≤s² for 5≤s≤14; q≤s²−1 for 15≤s≤19; q≤s²−2 for 20≤s≤23; q≤573 for s=24. Exact punctured Boolean identity and Lagrange budgets, 20 certificates and 1,466 checks. Finite range only; prior continuous relaxation credited; no general graph inertia exponent or Lean claim. Provisional P/62; independent proof and exact replay.


## December 25 reassessment

**Provisional A/68** (difficulty 18, originality 18, importance 10, reach 12, history_attention 5, method_innovation 5). For all sufficiently large integer negative-degree bounds s, admissible Boolean polynomials satisfy q<ceil(12s²/π²), asymptotic coefficient 1.216 versus prior continuous bound 25/9≈2.778. Rounded Chebyshev–Lobatto interpolation weights converge in ℓ¹, residual monotonicity and Boolean full-support degree identity exclude q; continuous symmetric relaxation is still feasible with top coefficient >1 at the same scale. No effective s threshold, general graph inertia bound, new graph exponent or Lean claim. Exact rational margin checks and independent mathematical proof audit pass.


## December 25–26 reassessment

**Provisional A/70** (difficulty 19, originality 19, importance 10, reach 12, history_attention 5, method_innovation 5). Incoming R5 held (q≤47 for s=6 weaker than q≤36; finite use of earlier asymptotics not justified). Independent strengthened theorem excludes q≥ceil(148s²/(15π²)) for all sufficiently large s, coefficient 0.999702345<1 vs earlier 12/π²≈1.215854, a 17.8% improvement. Rounded Chebyshev interpolation with forced first distance, punctured Boolean identity and rigorous limiting interval bounds; 1,281,600 arithmetic factor updates and 320 strict inequalities independently replayed. Proof is specific to admissible Boolean polynomial NEPS construction, not general inertia Problem 4.1; no effective s threshold or Lean. Difficulty and originality +1 each for genuinely new subunit reduction (A/70).

December 26 supplementary exact rectangular inertia (Gemini2 R6 + independent extension): nonsingular all order vectors, explicit sign partition and sharp 7/3 anisotropy exponent obstruction. 331,136 exact eigenvalue and 1,280 symbolic checks passed. Prior EKPS polynomial and exponent credited; no new general bound or admissibility breakthrough. **A/70 retained**, no Lean. [Source](rectangular-p7-inertia/paper.tex).

## December 26 — Certified finite symmetry exclusions

[PDF](certified-symmetry-exclusions/paper.pdf) · [TeX](certified-symmetry-exclusions/paper.tex) · [Priority](certified-symmetry-exclusions/PRIORITY.md) · [Verification](certified-symmetry-exclusions/). Gemini2 R8 scope repaired: floating MILP statuses and unintended zero-input pin replaced by exact integer Möbius systems. Twenty specified block-symmetry classes excluded, 19 unpinned: (8,3) four, (9,3) five, (10,4) seven, (12,5) four. Explicit cube-submask independent checker validates 1,489,197 branch nodes, 1,489,217 contradiction leaves and 16,891,125 implications. Nine other classes held. Primary EKPS reported exponent 8/3; this excludes restricted classes, not a new exponent or full graph-inertia theorem. A/70 retained; no Lean.

## Three-block obstructions (R9) — December 27, 2026

Twenty-six exact UNSAT classes, 20 beyond R8; deleting variables at one extends ≤3 blocks to s=3,q≤8 and s=4,q≤10. 90,891 nodes and 999,976 implications; no exponent improvement. A/70 retained. [Evidence](three-block-obstructions/). No Lean; no O admission or general conjecture resolution.

## December 27 — sharp symmetric obstruction (R11+)

**Provisional E/76** (19 difficulty, 21 originality, 12 importance, 14 reach, 5 history, 5 methodology). The independently reconstructed endpoint-sign variation separator closes the entire fully symmetric Boolean admissible-polynomial subclass: q/s≤2, sharp universally. Unbounded q and s, no finite enumeration hypothesis; 65,256 exact admissible-vector checks. Originality and reach rise for the all-parameter completion, importance for excluding the entire symmetric route beyond the published 8/3 witness. General nonsymmetric/graph problem remains open; no O or Lean. [Proof](sharp-universal-symmetric-obstruction/paper.pdf) · [Scope and evidence](sharp-universal-symmetric-obstruction/).


## December 27 — asymmetric parity deficit

Weighted local parity-deficit inequality for every (s+2)-face, top coefficient bound floor(s(2^s−1)/(s+1)), stronger asymmetric sensitivity. All 62 admissible q4,s2 tables in 8 orbits; q5 exclusion credited to Eriksson. 32,768 exhaustive truth tables, 1,488 permutation applications, 298 glue partials. E/76 retained; no graph exponent or Lean. [Proof](asymmetric-parity-deficit/paper.tex) · [Evidence](asymmetric-parity-deficit/).
