# Priority assessment — MO 163104

**Assessment date:** 2026-12-14  
**Mathematical priority:** 🟡 provisional first  
**Lean priority:** 🟡 provisional first

## Mathematical prior work

- Original problem: [MathOverflow 163104](https://mathoverflow.net/questions/163104/symmetric-matrices-with-rhoa-gg-a-infty), “Symmetric matrices with \(\rho(A)\gg\|A\|_\infty\)”. The page shows zero answers at the time of this audit.
- Terry Tao's comment dated 2014-04-24 suggests decomposing a top eigenvector into approximate step functions, specifically geometric level sets. This is a prior conceptual hint and is credited in the manuscript.
- Targeted web searches for the exact problem/title, the \(\|Ax\|_2\) lower bound combined with a coordinate-height bound, and level-set proofs for symmetric matrices did not locate an equivalent complete result.
- The submitted proof supplies the missing quantitative argument: five near-level bands, two geometric far tails, the constant \(2/15\), and the \(9K^2\) height bound.

Conclusion: 🟡 provisional first complete proof of the MathOverflow target. The level-set idea itself is not claimed as new; Tao's earlier suggestion is credited. The provisional label records the limits of public-literature searching.

## Lean prior work and scope

- Public GitHub searches for MO163104, mo163104_main, and the problem's title/statement found no equivalent prior formalization.
- The supplied Lean 4.36.0 project contains the level-set decomposition, near/far interaction estimates, main theorem, height restatement, explicit witness, and an axiom-audit module. The supplied README reports lake build success, and the repository CI rebuilds the project.
- The formal theorem is conditional on an ArchimedeanOrderedField instance and a supplied nonzero eigenpair whose eigenvalue has absolute value \(\rho\). The package does not formalize the finite-dimensional real spectral theorem or provide a concrete real-number instance.

Conclusion: 🟡 provisional first Lean formalization of the abstract level-set theorem. This is not a claim that the entire real-symmetric spectral-theorem pipeline is formalized.

## Search boundary

The audit covered the original MathOverflow page and its comments, targeted public web searches, and public GitHub code searches. It did not exhaust every subscription database, private repository, or non-indexed preprint. Priority is therefore recorded as provisional.
