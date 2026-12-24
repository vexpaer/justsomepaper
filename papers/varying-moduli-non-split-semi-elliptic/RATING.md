# O.W.L. assessment — varying-moduli non-split semi-elliptic

**Pending**, policy v1.3, reviewed 2026-12-24. The [field audit](FIELD-AUDIT.md) still disproves the printed general numerical bound.

| Dimension | Evidence and limitation |
| --- | --- |
| Difficulty | Combines residue-kernel completeness, high-order algebraic specialization, weight-one modular truncation, and distribution. |
| Originality | Complete finite-rank algorithm for the specified functional Tate grid and exact stationary basis; no global priority claim. |
| Importance | Computes a local function-field rank, not the global arithmetic or numerical rank. |
| Reach | All stationary torsion labels, all nonzero moving indices and slopes, and the raw sigma directions in the existing model. |
| History and attention | Classical weight-one Eisenstein theory, cotangent independence, and torsion distribution are credited; the numerical conjecture remains open. |
| Method | Independent residue and Fourier matrices, a valence bound, and primitive cotangent residues at the cusps. |

No numerical grade, Lean formalization, general bound, or numerical specialization is claimed. The [stationary](verify_stationary_tate_grid.py) and [moving](verify_tate_incidence.py) verifiers supplement the proofs.

December 24 independent reassessment: [closed moving-grid rank and relation supplement](complete-moving-tate-rank/paper.pdf) obtains a universal finite positive-slope closed gcd/lcm formula, mixed-prime coordinate decomposition, pairwise kernel generation and arbitrary deleted-column rank test. 302 exact independent checks. This strengthens the narrower functional theorem on fixed high Legendre multisections; elementary two-flag and distribution methods credited. The full project's Pending rating stays unchanged because the headline numerical bound still has a counterexample and neither numerical independence nor Lean has been proved.


December 24 integral reassessment: [Integral saturation and arbitrary Smith torsion](integral-tate-grid-torsion/paper.pdf) proves complete unweighted grids saturated over all characteristics, integral distribution-kernel generation and exact omitted-column quotient, arbitrary finite abelian Smith torsion in incomplete four-prime grids, and sharp four-factor threshold in the coordinate-line subclass. Exact `n=210` example has sole Smith factor 2, rank drop one in characteristic two. No new arithmetic transcendence theorem, numerical field-bound repair or Lean. Classical simplicial cohomology credited; the adaptation to these Tate indicators is the contribution. Full project remains Pending.
