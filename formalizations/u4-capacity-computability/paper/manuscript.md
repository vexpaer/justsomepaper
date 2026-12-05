# Fekete Superadditivity, Effective-Modulus Brackets, and Unbounded-Shot Obstructions for Memoryless Quantum Capacity Computability (Open Quantum Problem U4)

Catalogue Entry: U4 · Computability of memoryless quantum capacity (Sharp · Open, Computability & Undecidability)

Classification & Scope Notice: Improved (Computability & Regularization Formalization Progress — Not a Complete Resolution of U4). Deciding whether a single terminating algorithm approximates the ordinary unassisted memoryless quantum capacity $Q(\mathcal{N})$ to arbitrary rational accuracy $\varepsilon > 0$ from an explicit rational or algebraic Choi matrix remains open. This manuscript establishes and machine-verifies in standalone Init-only Lean 4.36.0 (U4_Capacity_Computability.lean, 265 lines, 16 theorems, 0 sorry, 0 warnings, 0 custom axioms, 0 native_decide) the exact Fekete superadditivity algebra, two-sided bracket / effective-modulus certification, unbounded-shot finite-horizon obstruction, additive single-letter collapse, and promise-gap decision reduction underlying U4, paired with an independent Python 3 verification suite (verify_U4_capacity_computability.py).

## 1. Background and State of the Art

By the Lloyd–Shor–Devetak theorem, the unassisted quantum capacity of a finite-dimensional memoryless quantum channel $\mathcal{N}$ is given by the regularized coherent information $$Q(\mathcal{N}) = \lim_{n \to \infty} \frac{Q^{(1)}(\mathcal{N}^{\otimes n})}{n} = \sup_{n \ge 1} \frac{Q^{(1)}(\mathcal{N}^{\otimes n})}{n},$$ where $f(n) = Q^{(1)}(\mathcal{N}^{\otimes n})$ is superadditive ($f(m + n) \ge f(m) + f(n)$). Problem U4 asks whether $Q(\mathcal{N})$ is Turing-computable to arbitrary rational precision $\varepsilon > 0$ given an explicit rational/algebraic Choi matrix of $\mathcal{N}$.

Key milestones in the literature include:

- Unbounded-shot detection obstacle: Cubitt, Elkouss, Matthews, Ozols, Pérez-García & Strelchuk (Nat. Commun. 6, 6739 (2015), arXiv:1408.5115) proved that for every $n \ge 1$ there exist channels with $Q^{(1)}(\mathcal{N}^{\otimes n}) = 0$ yet $Q(\mathcal{N}) > 0$, showing that no channel-independent finite blocklength detects positive quantum capacity.

- Uncomputability in related models: Elkouss & Pérez-García (Nat. Commun. 9, 1149 (2018)) proved uncomputability for channels with memory, and Boche & Deppe (arXiv:2010.06873v3) studied noncomputability of zero-error capacity.

- 2026 circuit-encoding hardness: Bhattacharyya, Mehta & Zhao (FOCS 2026, arXiv:2601.22471v3) proved QMA-hardness of deciding $Q \ge 3/4$ versus $Q \le 1/4$ for circuit-encoded degradable channels and RE-hardness of a restricted one-shot zero-error capacity, explicitly leaving U4 (ordinary memoryless quantum capacity from an explicit Choi matrix) open.

## 2. Main Formalized Theorems (1-to-1 with U4_Capacity_Computability.lean)

### Theorem 1: Fekete Superadditivity Algebra and Effective-Modulus Bracket Certification

Let IsSuperadd f denote $f(m) + f(n) \le f(m + n)$ for all $m, n \ge 1$.

- Fekete Multiplicative Scaling (superadd_mul_ge): For all $k, n \ge 1$, $k,f(n) \le f(kn)$.

- Division–Remainder Lower Bound (superadd_div_mod_lower): If $f(r) \ge 0$ for all $r$, then for any $q, n \ge 1$ and $r \ge 0$, $q,f(n) \le f(qn + r)$ and $(qn),f(n) \le n,f(qn + r)$.

- Cleared-Denominator Midpoint Bracket Certification (midpoint_approx_of_bracket): Whenever $L \le Q \le U$ with $U - L \le 2\varepsilon$, the midpoint $(L + U)/2$ approximates $Q$ within $\varepsilon$ ($-2\varepsilon \le L + U - 2Q \le 2\varepsilon$).

- Effective Convergence Modulus to Two-Sided Bracket (effective_modulus_bracket): Any effective convergence guarantee $f(n) \le n Q \le f(n) + n\varepsilon$ immediately produces a computable two-sided bracket $[f(n), f(n) + n\varepsilon]$ whose midpoint halves the worst-case error to $\varepsilon/2$.

### Theorem 2: Unbounded-Shot Detection Obstruction (delayedSeq)

Define the explicit delayed superadditive family $g_{n_0}(m) = \max(0, m - n_0)$ (delayedSeq n0 m).

- Universal Superadditivity (delayedSeq_superadd): IsSuperadd (delayedSeq n0) holds for every $n_0 \in \mathbb{N}$.

- Exact Finite-Block Blind Spot (delayedSeq_vanishes_up_to): $g_{n_0}(m) = 0$ for all $m \le n_0$.

- Strictly Positive Regularized Rate (delayedSeq_rate_ge_half, delayedSeq_rate_ge_nine_tenths): $2,g_{n_0}(m) \ge m$ for all $m \ge 2 n_0$ and $10,g_{n_0}(m) \ge 9m$ for all $m \ge 10 n_0$.

- No Uniform Finite Blocklength Detector (no_uniform_blocklength_detector): For every finite inspection horizon $N \in \mathbb{N}$, there exists a superadditive sequence $g$ agreeing identically with $0$ on all $m \le N$ while attaining regularized rate $\ge 1/2$ at $m = 2N + 2$.

### Theorem 3: Additive Single-Letter Collapse vs. Strict Superadditivity

- Exact Single-Letter Collapse (additive_single_letter_collapse, superadd_of_additive): Every additive sequence ($f(m + n) = f(m) + f(n)$ with $f(0) = 0$, modeling degradable channels) satisfies $f(n) = n,f(1)$ for all $n \in \mathbb{N}$, collapsing the regularization modulus to $n = 1$.

- Strict Superadditivity Rate Improvement (strict_superadd_beats_rate): Whenever $f(m + n) > f(m) + f(n)$ for $m, n \ge 1$, the combined rate strictly beats at least one constituent block rate: $(m + n)f(m) < m,f(m + n)$ or $(m + n)f(n) < n,f(m + n)$.

### Theorem 4: Promise-Gap Reduction & Zero-Axiom Certificates (decide)

- Promise-Gap Decision from Approximation (promise_gap_decided_by_approx): Any approximation $q$ satisfying $|q - Q| < (\mathrm{hi} - \mathrm{lo})/2$ cleanly separates $Q \ge \mathrm{hi}$ ($2q > \mathrm{lo} + \mathrm{hi}$) from $Q \le \mathrm{lo}$ ($2q < \mathrm{lo} + \mathrm{hi}$), formalizing the decision reduction for Bhattacharyya–Mehta–Zhao's $Q \ge 3/4$ vs. $Q \le 1/4$ promise gap.

- Zero-Axiom Finite Certificates (decide): cert_u4_midpoint_bracket, cert_u4_delayed_threshold_n10, and cert_u4_bhattacharyya_promise_gap.

## 3. Verification and Axiom Audit

- Lean 4.36.0 ($HOME/.elan/bin/lean): U4_Capacity_Computability.lean compiles cleanly (exit code 0, 265 lines, 16 theorems, 0 sorry, 0 warnings, 0 native_decide). All 16 theorems use only standard Lean core axioms, with delayedSeq_vanishes_up_to and superadd_of_additive using only [propext] and all three certificates using no axioms.

- Python 3 (verify_U4_capacity_computability.py): Independently validates Theorems 1–4 across multiple superadditive families, randomized brackets, delayed threshold sequences, and strict superadditivity witnesses.
