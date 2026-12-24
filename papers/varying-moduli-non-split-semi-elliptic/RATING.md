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

No numerical grade, Lean formalization or general bound is claimed. The new numerical specialization below is restricted to one explicit multisection. The [stationary](verify_stationary_tate_grid.py) and [moving](verify_tate_incidence.py) verifiers supplement the proofs.

December 24 independent reassessment: [closed moving-grid rank and relation supplement](complete-moving-tate-rank/paper.pdf) obtains a universal finite positive-slope closed gcd/lcm formula, mixed-prime coordinate decomposition, pairwise kernel generation and arbitrary deleted-column rank test. 302 exact independent checks. This strengthens the narrower functional theorem on fixed high Legendre multisections; elementary two-flag and distribution methods credited. The full project's Pending rating stays unchanged because the headline numerical bound still has a counterexample and the full numerical inequality and Lean remain unresolved.


December 24 integral reassessment: [Integral saturation and arbitrary Smith torsion](integral-tate-grid-torsion/paper.pdf) proves complete unweighted grids saturated over all characteristics, integral distribution-kernel generation and exact omitted-column quotient, arbitrary finite abelian Smith torsion in incomplete four-prime grids, and sharp four-factor threshold in the coordinate-line subclass. Exact `n=210` example has sole Smith factor 2, rank drop one in characteristic two. No new arithmetic transcendence theorem, numerical field-bound repair or Lean. Classical simplicial cohomology credited; the adaptation to these Tate indicators is the contribution. Full project remains Pending.

December 24 numerical reassessment: [Generic numerical specialization](numerical-serre-specialization/paper.pdf). For one explicit real Legendre multisection, the exact functional Serre rank specializes simultaneously to every finite selection outside a countable exceptional set. Each open subinterval contains a computable Liouville parameter with these numerical ranks and transcendental j. This depends on the pinned earlier functional rank theorem plus standard countable analytic zero avoidance; it neither solves the general numerical inequality nor treats an arbitrary prescribed modulus. Auxiliary exact verifier passes. No Lean. Full project remains Pending.

December 24 effective-grid reassessment: [Uniform sufficient height and simultaneous numerical specialization](effective-full-grid-specialization/paper.pdf). Effective cutoff for all finite full Tate grids with |m|≤M at level n: compute pole-union P(n,M) by Jordan totients, bound the leading Taylor degree by 2P+1, and use weight-wise modular valence plus terminating exact cyclotomic low-degree rank checks. This gives a uniform sufficient Legendre exponent s0(n,M). A single computable Liouville parameter with computable Liouville j preserves the entire algebraic relation structure of the countably generated field of all enumerated grid functions and comparison factors; thus all individually certified ranks persist simultaneously. Exact ranks for n=3…8 and 24 direct torsion pole-union/cutoff checks pass. No prescribed modulus, general Schanuel resolution, global priority or Lean claim. The prior rank theorem is explicitly an input, classical pole/valence and generic specialization methods credited. Pending unchanged because the full numerical inequality still has its counterexample.
