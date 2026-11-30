Erdős Problem #1110 — Congruence Obstructions, Antichain Entropy Bounds, and Lean 4 Formalization
Problem & Open Status Verification
* Source: Erdős Problem #1110
* Status: Confirmed OPEN (0 proof claims) via teorth/erdosproblems data/problems.yaml, Erdős Problem a Day (#1110), and Google DeepMind Formal Conjectures (1110.lean).
* Statement: Let $p > q \ge 2$ be coprime integers with ${p, q} \neq {2, 3}$. Call $n$ representable if it is the sum of a finite divisibility antichain of integers of the form $p^k q^\ell$. (1) What can be said about the density of non-representable integers? (2) Are there infinitely many pairwise coprime non-representable integers?
Main Results
We completely resolve both questions for every coprime pair $p > q \ge 2$ with ${p, q} \neq {2, 3}$ except the three residual pairs $(p, q) \in {(5, 2), (9, 2), (5, 3)}$:


1. Sub-Unit Entropy Regimes (Density 1 & Almost All Primes Non-Representable):
   * $q \ge 4, p \ge 5$ (via $t = 1/2$, exponent $\le 0.93068 < 1$)
   * $q = 3, p \ge 7$ (via $t = 1/3$, exponent $\le 0.93365 < 1$)
   * $q = 2, p \ge 11$ (via $t = 2/9$, exponent $\le 0.98982 < 1$)
2. Congruence-Obstructed Pairs $(4, 3)$ and $(7, 2)$:
   * Positive lower density ($\ge 1/3$ for $(4, 3)$; $\ge 3/7$ for $(7, 2)$) and explicit elementary Euclid-type strictly increasing pairwise coprime sequences of non-representable integers ($a_0 = M - 1$, $a_{m+1} = M \prod_{i=0}^m a_i - 1$ for $M = 3, 7$).
Files in This Folder
* Erdos1110_Paper.tex: Complete LaTeX research paper with full proofs, numerical bounds, and bibliography.
* Erdos1110.lean: Companion Lean 4 / Mathlib formalization of the definitions, congruence obstructions, explicit Euclid sequences for $(4,3)$ and $(7,2)$, down-set boundary encoding, binomial entropy inequality, and exhaustive pair classification. (Note: Local lake build could not be executed in this session due to a sandbox shell outage.)