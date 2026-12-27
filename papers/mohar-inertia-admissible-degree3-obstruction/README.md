# Negative-degree-three admissible Boolean polynomial obstruction

Ximing Wang, South China University of Technology. December 25, 2026.

For Elphick–Kumar–Pragada–Spier's admissible Boolean polynomials, if all negative coefficients have degree at most three, then there are at most nine variables. The proof uses an exact layer-sum identity, integer nonnegative coefficient masses, the coefficient of the full monomial in a Boolean square identity, and three elementary cases. Restriction by setting variables to one excludes all larger dimensions. This is a scoped obstruction only: cases q=8,9 are open here, and the full polynomial-growth question for graph inertia is not resolved.

- [Paper (PDF)](paper.pdf) · [TeX](paper.tex)
- [Exact verifier](verify.py) · [Priority audit](PRIORITY.md)
- Verification: complete written mathematical proof and independent integer-only replay; Lean not yet formalized.
- No separate release or Zenodo record.

Prior work: arXiv:2609.06319v1, Section 4 (September 2026), reports a (32,12)-admissible witness giving exponent 8/3; Eriksson, AIRR v1 ARR-2026-28S3JEY7CG9T0TQX (Dec 9), already establishes the full continuous symmetrized LP dual law. The novelty under review is the additional Boolean integrality exclusion at q=10, not the LP law or a new inertia exponent.

## Negative-degree-four obstruction

[PDF](degree4-obstruction/paper.pdf) · [TeX](degree4-obstruction/paper.tex) · [exact verifier](degree4-obstruction/verify_degree4.py) · [priority](degree4-obstruction/PRIORITY.md). Gemini2 R2 original symmetry-restricted floating MILP remains HOLD; independently derived exact negative-degree-four bound q≤16. Five-node Lagrange certificate at q=17 bounds top integer coefficient and residual budget; full-support Boolean identity forces complementary high-degree support pair (7,10) or (8,9); 12 remaining high-layer profiles and 29,592 exact integer layer vectors have zero survivors. Restriction excludes every q≥17. Prior Eriksson continuous relaxation and earlier q≤9 credited. No improved graph exponent or general polynomial-bound proof, no Lean.


## Degree-five through degree-24 bounds

For admissible Boolean polynomials with negative degree bound s, q≤s² for 5≤s≤14; q≤s²−1 for 15≤s≤19; q≤s²−2 for 20≤s≤23; q≤573 for s=24. Exact punctured Boolean identity and Lagrange budgets, 20 certificates and 1,466 checks. Finite range only; prior continuous relaxation credited; no general graph inertia exponent or Lean claim.

[PDF](degree5-through-24-obstruction/paper.pdf) · [TeX](degree5-through-24-obstruction/paper.tex) · [Verifier](degree5-through-24-obstruction/verify.py) · [Audit](degree5-through-24-obstruction/PRIORITY.md)


## Asymptotic Boolean obstruction

For all sufficiently large integer negative-degree bounds s, admissible Boolean polynomials satisfy q<ceil(12s²/π²), asymptotic coefficient 1.216 versus prior continuous bound 25/9≈2.778. Rounded Chebyshev–Lobatto interpolation weights converge in ℓ¹, residual monotonicity and Boolean full-support degree identity exclude q; continuous symmetric relaxation is still feasible with top coefficient >1 at the same scale. No effective s threshold, general graph inertia bound, new graph exponent or Lean claim. Exact rational margin checks and independent mathematical proof audit pass.

[PDF](asymptotic-boolean-obstruction/paper.pdf) · [TeX](asymptotic-boolean-obstruction/paper.tex) · [Verification files](asymptotic-boolean-obstruction/)


## Subunit asymptotic Boolean obstruction

Incoming R5 held (q≤47 for s=6 weaker than q≤36; finite use of earlier asymptotics not justified). Independent strengthened theorem excludes q≥ceil(148s²/(15π²)) for all sufficiently large s, coefficient 0.999702345<1 vs earlier 12/π²≈1.215854, a 17.8% improvement. Rounded Chebyshev interpolation with forced first distance, punctured Boolean identity and rigorous limiting interval bounds; 1,281,600 arithmetic factor updates and 320 strict inequalities independently replayed. Proof is specific to admissible Boolean polynomial NEPS construction, not general inertia Problem 4.1; no effective s threshold or Lean. Difficulty and originality +1 each for genuinely new subunit reduction (A/70).

[PDF](subunit-asymptotic-boolean-obstruction/paper.pdf) · [TeX](subunit-asymptotic-boolean-obstruction/paper.tex) · [Verification](subunit-asymptotic-boolean-obstruction/)

## Exact rectangular P7 inertia and anisotropic exponent obstruction

[PDF](rectangular-p7-inertia/paper.pdf) · [TeX](rectangular-p7-inertia/paper.tex) · [Verifier](rectangular-p7-inertia/verify.js). Gemini2 R6 independently extended to every vector of seven orders mᵢ≥2: no zero eigenvalues, exact 118 fixed-sign plus ten explicit variable eigenspace formulas. All rectangular anisotropies satisfy n⁺≤384(n⁻/7)^(7/3), ruling out an exponent above 7/3 by varying only these orders. 331,136 exact eigenvalue and 1,280 symbolic exception checks. Prior P7 construction, general NEPS calculation and exponent credited; pure weaker R6 LP not counted. Problem 4.1/general graph inertia remains open, no Lean; A/70 retained.

## December 26 — Certified finite symmetry exclusions

[PDF](certified-symmetry-exclusions/paper.pdf) · [TeX](certified-symmetry-exclusions/paper.tex) · [Priority](certified-symmetry-exclusions/PRIORITY.md) · [Verification](certified-symmetry-exclusions/). Gemini2 R8 scope repaired: floating MILP statuses and unintended zero-input pin replaced by exact integer Möbius systems. Twenty specified block-symmetry classes excluded, 19 unpinned: (8,3) four, (9,3) five, (10,4) seven, (12,5) four. Explicit cube-submask independent checker validates 1,489,197 branch nodes, 1,489,217 contradiction leaves and 16,891,125 implications. Nine other classes held. Primary EKPS reported exponent 8/3; this excludes restricted classes, not a new exponent or full graph-inertia theorem. A/70 retained; no Lean.

## Three-block obstructions (R9) — December 27, 2026

[Manuscript](three-block-obstructions/paper.pdf) · [TeX](three-block-obstructions/paper.tex) · [Scope and priority](three-block-obstructions/PRIORITY.md) · [Verification](three-block-obstructions/).

Twenty-six exact UNSAT classes, 20 beyond R8; deleting variables at one extends ≤3 blocks to s=3,q≤8 and s=4,q≤10. 90,891 nodes and 999,976 implications; no exponent improvement. A/70 retained. No Lean verification or general-conjecture claim.


## Exact four-block obstructions (R10) — December 27, 2026

[PDF](four-block-obstructions/paper.pdf) · [TeX](four-block-obstructions/paper.tex) · [Scope and verification](four-block-obstructions/). A/70 retained. 22 additional exact finite UNSAT classes, 15 four-block and 7 previous unresolved classes; 274,340 exact search nodes plus 1,070 independently reconstructed rows. Eight further LIMIT cases not certified. No exponent or general problem resolution; no Lean.

## Sharp universal symmetric obstruction (R11+) — December 27, 2026

[PDF](sharp-universal-symmetric-obstruction/paper.pdf) · [TeX](sharp-universal-symmetric-obstruction/paper.tex) · [Scope and verification](sharp-universal-symmetric-obstruction/). All symmetric Boolean (q,s)-admissible polynomials satisfy s≥ceil(q/2), hence q/s≤2, sharp universally. Endpoint-sign variation and falling-factorial separator; 65,256 exact admissible vectors verified. Completely closes the fully symmetric Boolean subclass, not general graph inertia. E/76 provisional; no Lean.


## asymmetric parity deficit — December 27, 2026

[PDF](asymmetric-parity-deficit/paper.pdf) · [TeX](asymmetric-parity-deficit/paper.tex) · [Verification and scope](asymmetric-parity-deficit/). Weighted local parity-deficit inequality for every (s+2)-face, top coefficient bound floor(s(2^s−1)/(s+1)), stronger asymmetric sensitivity. All 62 admissible q4,s2 tables in 8 orbits; q5 exclusion credited to Eriksson. 32,768 exhaustive truth tables, 1,488 permutation applications, 298 glue partials. E/76 retained; no graph exponent or Lean.
