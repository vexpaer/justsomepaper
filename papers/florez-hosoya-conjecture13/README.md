# Flórez–Higuita–Junes (2014), Conjecture 13

Provisional first resolution of the literal conjecture (universal refutation), endpoint-amended counterexample at length seven, and additional positive classifications. No equivalent published proof or Lean implementation was located in the December 7, 2026 search. Original: https://cs.uwaterloo.ca/journals/JIS/VOL17/Florez/florez3.pdf (pp. 15–16); related work: https://cs.uwaterloo.ca/journals/JIS/VOL18/Florez/florez12.html and https://cs.uwaterloo.ca/journals/JIS/VOL21/Florez2/florez8.html. The original length-three case is prior work; the new scope does not classify all composite Lucas lengths.

Supplied report: Lean 4.36.0, five main theorems, zero sorry, no Mathlib, standard axioms only. Repository CI independently replays the source archive and audits axioms; release is gated on CI. Original source ZIP contains the exact LaTeX and Python files as well.

Resolution of Flórez–Higuita–Junes (2014) Conjecture 13 and Table 5
Complete resolution and pure Lean 4.36.0 formalization of Conjecture 13 and Table 5 from:


Rigoberto Flórez, Robinson A. Higuita, and Leandro Junes, "GCD Property of the Generalized Star of David in the Generalized Hosoya Triangle", Journal of Integer Sequences, Vol. 17 (2014), Article 14.3.6 (PDF, pp. 15–16).
Main Results
1. Universal Refutation of Literal Conjecture 13 (conjecture13_refuted_universal): For every $l \ge 2$ and every integer $Q \ge 1$, the literal Conjecture 13 equivalence fails.
2. Refutation of Endpoint-Amended Version at $l = 7$ (endpoint_amended_refuted_at_7): Even when restricted to the endpoint indices $i \in {0, 2(l-1)}$ (matching Theorem 12), no $Q \ge 1$ works at $l = 7$, proved via (1, 1, 12, 24), (1, 1, 12, 36), and (1, 3, 18, 18). Table 5's $Q = 18$ fails at (1, 1, 12, 24), and Table 5 also has discrepancies at $l = 10, 11, 12, 13$ (including typo 119^2 instead of $L_{11}^2 = 199^2$ at $l=12$).
3. Universal Non-Divisor Theorem (prime_not_dvd_luc_prime_pow_iff): For every $l \ge 2$ and every prime $p \nmid L_{l-1}$, the $p$-adic valuations of $\gcd(a_1,a_2,a_3)$ and $\gcd(b_1,b_2,b_3)$ are always equal.
4. Odd-Prime Lucas Classification (odd_prime_luc_endpoint_iff): Whenever $L_{l-1} = p$ is an odd prime ($l \ge 3$), the endpoint-amended condition with $Q = p^2$ is unconditionally equivalent to the Star-of-David GCD property (covering $l \in {3, 5, 6, 8, 9, 12}$).
5. Exact Classification for $l = 4$ (l4_endpoint_iff): For $l = 4$ ($L_3 = 4$), the endpoint-amended condition with $Q = 16$ is unconditionally equivalent to the Star-of-David GCD property.
Project Structure
* HosoyaConjecture13/Defs.lean: Core definitions (fib, luc, genFib, genFibRed, sdA1..sdB3, hasGCDProperty, conj13Condition, endpointCondition).
* HosoyaConjecture13/FibIdentities.lean: Fibonacci addition formula, Pigeonhole proof of exists_fib_dvd, Lucas shift identity G_{r+2k} + (-1)^k G_r = L_k G_{r+k}, and coprime shift bounds.
* HosoyaConjecture13/Disproof.lean: Universal refutation of literal Conjecture 13 and $l = 7$ endpoint-amended refutation.
* HosoyaConjecture13/Classification.lean: Universal Non-Divisor Theorem, Odd-Prime Lucas Classification, and $l = 4$ ($Q = 16$) Classification.
* HosoyaConjecture13/Main.lean: Exports main theorems and runs #print axioms.
* verify.py: Independent zero-dependency Python 3 verification script.
* manuscript.tex / manuscript.pdf: Complete mathematical write-up.
Verification
lake clean && lake build
python3 verify.py

Pure Lean 4.36.0 (leanprover/lean4:v4.36.0), zero Mathlib, zero sorry, zero native_decide, zero warnings, and core axioms [propext, Classical.choice, Quot.sound] only.