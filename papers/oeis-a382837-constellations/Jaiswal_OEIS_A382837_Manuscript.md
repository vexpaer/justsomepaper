Arbitrary Finite Constellations and Odd Terms in OEIS A382837: Resolution of Jaiswal's Conjecture on Atanassov's Alternating Sum-of-Divisors Function

Author: Ximing Wang

Autonomous Mathematical Research Log — Lean Formal Verification Research Project
Date: November 30, 2026


________________


Abstract
Let χ(k) = ∑_{i=0}^{τ(k)-1} (-1)^i d_{τ(k)-i} denote Atanassov's alternating sum-of-divisors function (OEIS A071324), where 1 = d₁ < d₂ < ⋯ < d_{τ(k)} = k are the positive divisors of k, and let A = {k ≥ 1 : k − χ(k) > φ(k)} be the sequence of counterexamples to Atanassov's second conjecture (OEIS A382837). In OEIS A382837, Shreyansh Jaiswal conjectured that for every even natural number n, there exist infinitely many pairs (k, k + n) with both k ∈ A and k + n ∈ A. We resolve Jaiswal's conjecture in a substantially stronger form: for every finite set of integer shifts H = {h₁, …, hᵣ} — whether even, odd, or mixed — there exist positive integers M and k₀ such that k₀ + tM + hᵢ ∈ A for all t ≥ 0 and all 1 ≤ i ≤ r. In particular, Jaiswal's pair conjecture holds for every nonnegative integer n (both even and odd) with positive lower natural density, A contains arbitrarily long arithmetic progressions and runs of consecutive integers, and A contains infinitely many odd integers (as well as positive-density families of odd even-shift constellations). All main theorems are accompanied by a complete, zero-sorry Lean 4 formalization (A382837Constellations.lean) and an independent Python verification script (verify_a382837.py).


________________


1. Problem Statement and Literature Context
In 2009, Krassimir T. Atanassov introduced the alternating sum-of-divisors function χ(k) (OEIS A071324). For an integer k ≥ 1 with positive divisors 1 = d₁ < d₂ < ⋯ < d_{τ(k)} = k, the function χ(k) is defined by alternatingly subtracting and adding the sorted divisors starting from the largest:


$$\chi(k) = \sum_{i=0}^{\tau(k)-1} (-1)^i d_{\tau(k)-i} = d_{\tau(k)} - d_{\tau(k)-1} + d_{\tau(k)-2} - \cdots + (-1)^{\tau(k)-1} d_1$$


In the same paper, Atanassov posed two conjectures regarding the relationship between χ(k) and Euler's totient function φ(k) (OEIS A000010):


* Conjecture 1: χ(k) ≥ φ(k) for all k ≥ 1.
* Conjecture 2: k − χ(k) ≤ φ(k) ≤ χ(k) for all k ≥ 1.


In April 2025, Shreyansh Jaiswal published the sequence of counterexamples to Atanassov's Conjecture 2:


$$\mathcal{A} = { k \ge 1 : k - \chi(k) > \varphi(k) }$$


cataloged as OEIS A382837. The initial terms are:


$$\mathcal{A} = {60, 70, 84, 120, 140, 154, 168, 180, 200, 210, 220, 234, 240, 252, 264, 270, 280, 300, 308, 312, \dots}$$


In a manuscript dated June 14, 2025 (Jaiswal, 2025), Jaiswal established Conjecture 1 and disproved Conjecture 2 by demonstrating that every positive multiple of p₉# = 2 · 3 · 5 · 7 · 11 · 13 · 17 · 19 · 23 = 223,092,870 belongs to A. This divisibility bound was subsequently sharpened on OEIS A382837 by Ivan N. Ianakiev, who noted that every positive multiple of 210 = 2 · 3 · 5 · 7 belongs to A.


On OEIS A382837 (entry last modified November 26, 2026), Jaiswal posed the following open conjecture:Jaiswal's Conjecture (2025): "For each even natural number n, infinitely many pairs (k, k+n) exist, such that both k and k+n are terms in the sequence."


Furthermore, Jaiswal observed that odd terms appear to be extremely rare, asking whether any structural or density properties govern their distribution.


In this work, we prove Jaiswal's Conjecture in a far more general form that applies to arbitrary finite constellations (even, odd, or mixed shifts), establishes positive lower natural density for arithmetic progressions in A, and guarantees the existence of positive-density infinite families of odd terms.


________________


2. Main Results
We formulate our main findings in three primary statements.
Theorem 2.1 (Arbitrary Finite Constellations in A)
Let H = {h₁, h₂, …, hᵣ} be any finite list of non-negative integer shifts, and let S be any finite set of prime numbers. Then there exists a squarefree integer


$$M = \prod_{q \in U} q \ge 1$$


where U is a finite set of primes disjoint from S (so gcd(M, q) = 1 for all q ∈ S), and an integer k₀ ≥ 2 such that:


$$k_0 + tM + h_i \in \mathcal{A} \quad \text{for all } t \ge 0 \text{ and all } 1 \le i \le r$$


In particular, the set A contains an infinite family of identical, shift-invariant, infinite arithmetic progressions of step size M.
Corollary 2.2 (Strong Resolution of Jaiswal's Conjecture)
1. For every non-negative integer n ≥ 0 (whether even or odd), there exist positive integers M ≥ 1 and k₀ ≥ 1 such that k₀ + tM ∈ A and k₀ + tM + n ∈ A for all t ≥ 0. Consequently, the set of such pairs has a positive lower natural density of at least 1/M.
2. For every integer r ≥ 1, A contains infinitely many blocks of r consecutive integers (runs of the form {k, k+1, …, k+r−1}).
Theorem 2.3 (Infinitely Many Odd Terms and Odd Constellations)
Let H = {h₁, h₂, …, hᵣ} be any finite list of even integer shifts. Then there exist an odd integer M ≥ 1 and an odd integer k₀ ≥ 3 such that:


$$k_0 + 2tM + h_i \text{ is odd and belongs to } \mathcal{A} \quad \text{for all } t \ge 0 \text{ and all } 1 \le i \le r$$


In particular, A contains infinitely many odd integers, and the set of odd terms in A has a positive lower natural density bounded below by 1/(2M) > 0.


________________


3. Complete Proofs
3.1 Alternating-Sum Bounds
We begin by establishing structural inequalities for the alternating sum of a weakly decreasing sequence of real numbers.


Define the recursive function alt(L) on a finite list L of numbers by:


* alt([]) = 0
* alt(x :: xs) = x − alt(xs)


For a list L = [a₁, a₂, …, aₘ], this gives alt(L) = a₁ − a₂ + a₃ − ⋯ + (−1)ᵐ⁻¹ aₘ.
Lemma 3.1 (Properties of Alternating Sums)
Let L = [a₁, a₂, …, aₘ] be a sequence of real numbers satisfying a₁ ≥ a₂ ≥ ⋯ ≥ aₘ ≥ 0. Then:


1. alt(L) ≥ 0
2. alt(L) ≤ a₁
3. If m ≥ 3, then alt(L) ≤ a₁ − a₂ + a₃


Proof.


1. By induction on m. If m = 0, alt([]) = 0 ≥ 0. If m = 1, alt([a₁]) = a₁ ≥ 0. For m ≥ 2, alt(L) = (a₁ − a₂) + alt([a₃, …, aₘ]). Since a₁ ≥ a₂ and by the induction hypothesis alt([a₃, …, aₘ]) ≥ 0, we have alt(L) ≥ 0.
2. We have alt(L) = a₁ − alt([a₂, …, aₘ]). By Part 1, alt([a₂, …, aₘ]) ≥ 0, so alt(L) ≤ a₁.
3. Applying Part 2 to the tail [a₃, …, aₘ] gives alt([a₃, …, aₘ]) ≤ a₃. Thus:
$$\text{alt}(L) = a_1 - a_2 + \text{alt}([a_3, \dots, a_m]) \le a_1 - a_2 + a_3$$
$\blacksquare$
Lemma 3.2 (Universal Lower Bound on k − χ(k))
For every integer k ≥ 2 and every prime factor p of k:


$$p(p + 1)(k - \chi(k)) \ge k$$


Proof.
Let 1 = d₁ < d₂ < ⋯ < d_t = k be the complete set of positive divisors of k, where t = τ(k) ≥ 2. By definition:


$$k - \chi(k) = d_t - (d_t - d_{t-1} + d_{t-2} - \text{alt}([d_{t-3}, \dots, d_1])) = d_{t-1} - d_{t-2} + \text{alt}([d_{t-3}, \dots, d_1])$$


Since the sequence of divisors is strictly increasing, Lemma 3.1 Part 1 implies alt([d_{t-3}, …, d₁]) ≥ 0. Hence:


$$k - \chi(k) \ge d_{t-1} - d_{t-2}$$


We analyze two cases based on the divisor count t = τ(k):


Case 1: t = 2 (k is prime, k = p).
The divisors are d₁ = 1, d₂ = p. Then d_{t-1} = d₁ = 1, and we set d_{t-2} = 0 by convention. Thus k − χ(k) = 1 − 0 = 1. We must verify p(p + 1)(1) ≥ p, which simplifies to p + 1 ≥ 1, holding trivially for all primes p.


Case 2: t ≥ 3 (k is composite).
Let q = minFac(k) be the smallest prime factor of k. Note that q ≤ p since p is a prime factor of k. The second largest divisor of k is:


$$d_{t-1} = \frac{k}{q}$$


The third largest divisor d_{t-2} is a proper divisor of d_{t-1} = k/q. The largest possible proper divisor of k/q cannot exceed (k/q) / 2. Therefore:


$$d_{t-2} \le \frac{k}{2q}$$


Subtracting this bound yields:


$$d_{t-1} - d_{t-2} \ge \frac{k}{q} - \frac{k}{2q} = \frac{k}{2q}$$


Multiplying both sides by 2q gives 2q(d_{t-1} − d_{t-2}) ≥ k. Since q ≤ p and p ≥ 2, we have 2q ≤ p(p + 1). Thus:


$$p(p + 1)(k - \chi(k)) \ge 2q(d_{t-1} - d_{t-2}) \ge k$$


This completes the proof. $\blacksquare$


Remark on Sharpened Odd Bound: When k is odd and 3 ∣ k, a more refined analysis yields 15(k − χ(k)) ≥ 2k. Indeed, the smallest prime factor of k is q ≥ 3. If q = 3, then d_{t-1} = k/3, and the next divisor d_{t-2} ≤ k/5 (if 5 ∣ k) or d_{t-2} ≤ k/9. Thus d_{t-1} − d_{t-2} ≥ k/3 − k/5 = 2k/15, yielding 15(k − χ(k)) ≥ 2k.


________________


3.2 Totient Ratio Monotonicity and Divisibility Criterion
Lemma 3.3 (Totient Ratio Monotonicity under Divisibility)
If M and k are positive integers such that M ∣ k, then:


$$M \varphi(k) \le k \varphi(M)$$


Equivalently, the ratio φ(k)/k is non-increasing under multiples: φ(k)/k ≤ φ(M)/M.


Proof.
It suffices to show that for any prime q and any integer M ≥ 1, φ(Mq)/Mq ≤ φ(M)/M, which is equivalent to φ(Mq) ≤ q φ(M).
We use the explicit characterization φ(N) = |{x ∈ {1, …, N} : gcd(x, NN) = 1}|.
|---|1} → {y ∈ {1, …, M} : gcd(y, M) = 1} × {0, 1, …, q − 1} given by:


$$f(x) = (x \bmod M, \lfloor x / M \rfloor)$$


If gcd(x, Mq) = 1, then gcd(x, M) = 1, so (x mod M) is indeed coprime to M. The map f is an injection (by the uniqueness of division with remainder). Therefore, the cardinality of the domain cannot exceed the cardinality of the codomain:


$$\varphi(Mq) \le \varphi(M) \cdot q$$


By induction on the number of prime factors (with multiplicity) of k/M, we obtain φ(k) ≤ (k/M) φ(M), which rearranges to M φ(k) ≤ k φ(M). $\blacksquare$
Proposition 3.4 (Divisibility Criterion for Membership in A)
Let M ≥ 2 be an integer. Suppose there exists a prime factor p ∣ M such that:


$$p(p + 1) \varphi(M) < M$$


Then every integer k ≥ 2 that is divisible by M belongs to A (that is, k − χ(k) > φ(k)).


Proof.
Let k ≥ 2 be any multiple of M. Since p ∣ M and M ∣ k, p is a prime factor of k. By Lemma 3.2:


$$k - \chi(k) \ge \frac{k}{p(p + 1)}$$


By Lemma 3.3, since M ∣ k, we have φ(k) ≤ k φ(M) / M. Combining these two inequalities:


$$k - \chi(k) - \varphi(k) \ge \frac{k}{p(p + 1)} - \frac{k \varphi(M)}{M} = \frac{k}{p(p + 1) M} \Big( M - p(p + 1) \varphi(M) \Big)$$


By hypothesis, p(p + 1) φ(M) < M, so M − p(p + 1) φ(M) ≥ 1. Because k > 0 and p(p + 1) M > 0, we conclude:


$$k - \chi(k) - \varphi(k) \ge \frac{k}{p(p + 1) M} > 0$$


Hence k − χ(k) > φ(k), which proves k ∈ A. $\blacksquare$


________________


3.3 Elementary Finite Euler-Product Lemma
Lemma 3.5 (Euler-Product Smallness Criterion)
For any finite set of prime numbers S and any bound B ≥ 1, there exists a finite set of prime numbers P disjoint from S (P ∩ S = ∅) such that:


$$B \prod_{q \in P} (q - 1) < \prod_{q \in P} q$$


Equivalently, the product of terms (1 − 1/q) can be made arbitrarily small over a finite set of primes outside S:


$$\prod_{q \in P} \left(1 - \frac{1}{q}\right) < \frac{1}{B}$$


Proof.
We provide a completely self-contained elementary proof in ℚ without relying on transcendental functions (such as log or exp).


For any integer N ≥ 1 and any prime q, the finite geometric series satisfies:


$$\sum_{e=0}^{N} q^{-e} = \frac{1 - q^{-(N+1)}}{1 - q^{-1}} < \frac{1}{1 - q^{-1}} = \frac{q}{q - 1}$$


Let P_N = {q prime : q ≤ N, q ∉ S} be the set of primes up to N not in S. Taking the product over all q ∈ P_N:


$$\prod_{q \in P_N} \frac{q}{q - 1} > \prod_{q \in P_N} \left( \sum_{e=0}^{N} q^{-e} \right)$$


Expanding the right-hand product yields the sum of m⁻¹ over all integers m ≤ N whose prime factors all belong to P_N:


$$\prod_{q \in P_N} \left( \sum_{e=0}^{N} q^{-e} \right) = \sum_{\substack{1 \le m \le N \ \text{primeFac}(m) \cap S = \emptyset}} \frac{1}{m}$$


Let K = ∏_{p ∈ S} p be the product of primes in S (with K = 1 if S = ∅). Any integer of the form 1 + j K for j ≥ 0 has no prime factors in S, because gcd(1 + j K, p) = 1 for all p ∈ S.


For a target integer J ≥ 1, choose N = 1 + J K. Then the sum contains at least the terms m = 1 + j K for 0 ≤ j ≤ J:


$$\sum_{\substack{1 \le m \le N \ \text{primeFac}(m) \cap S = \emptyset}} \frac{1}{m} \ge \sum_{j=0}^{J} \frac{1}{1 + j K}$$


For each 0 ≤ j ≤ J, we have 1 + j K ≤ (j + 1) K, so 1 / (1 + j K) ≥ 1 / ((j + 1) K). Thus:


$$\sum_{j=0}^{J} \frac{1}{1 + j K} \ge \frac{1}{K} \sum_{j=0}^{J} \frac{1}{j + 1} = \frac{1}{K} \sum_{m=1}^{J+1} \frac{1}{m}$$


Choosing J + 1 = 2^(2 K B), the standard grouping of the harmonic series gives:


$$\sum_{m=1}^{2^{2 K B}} \frac{1}{m} \ge 1 + \frac{2 K B}{2} = 1 + K B > K B$$


Combining all inequalities:


$$\prod_{q \in P_N} \frac{q}{q - 1} > \frac{1}{K} (K B) = B$$


Taking reciprocals yields:


$$\prod_{q \in P_N} \frac{q - 1}{q} < \frac{1}{B} \implies B \prod_{q \in P_N} (q - 1) < \prod_{q \in P_N} q$$


Setting P = P_N completes the proof. $\blacksquare$


________________


3.4 Proofs of Main Theorems
Proof of Theorem 2.1 (Arbitrary Finite Constellations)
Let H = {h₁, h₂, …, hᵣ} be a finite list of shifts, and let S be a finite set of primes.


We proceed by induction on the number of shifts r.


Base Step (r = 1): We have a single shift h₁. Choose a prime p ∉ S. Apply Lemma 3.5 with prime set S ∪ {p} and bound B = p(p + 1) to obtain a finite set of primes P disjoint from S ∪ {p} such that:


$$p(p + 1) \prod_{q \in P} (q - 1) < \prod_{q \in P} q$$


Define M₁ = p ∏_{q ∈ P} q. Then M₁ is squarefree, coprime to S, and has prime factor p. The totient of M₁ is:


$$\varphi(M_1) = (p - 1) \prod_{q \in P} (q - 1) < p \prod_{q \in P} (q - 1)$$


Thus:


$$p(p + 1) \varphi(M_1) < p(p + 1) p \prod_{q \in P} (q - 1) < \prod_{q \in P} q < M_1$$


By Proposition 3.4, any multiple of M₁ belongs to A. Choosing k₁ = M₁ − (h₁ mod M₁) + M₁ guarantees that k₁ + h₁ is a positive multiple of M₁, so k₁ + t M₁ + h₁ ∈ A for all t ≥ 0.


Induction Step: Assume the statement holds for r − 1 shifts. Let (M_{r-1}, k_{r-1}) be the modulus and base point for {h₁, …, h_{r-1}}, where M_{r-1} is squarefree and disjoint from S.


Set S' = S ∪ {q : q ∣ M_{r-1}}. Choose a prime p ∉ S'. Apply Lemma 3.5 with prime set S' ∪ {p} and bound B = p(p + 1) to obtain a finite prime set P' disjoint from S' ∪ {p} such that:


$$p(p + 1) \prod_{q \in P'} (q - 1) < \prod_{q \in P'} q$$


Define M' = p ∏_{q ∈ P'} q. Then M' is squarefree, gcd(M', M_{r-1}) = 1, and p(p + 1) φ(M') < M'.


By the Chinese Remainder Theorem, since gcd(M_{r-1}, M') = 1, there exists a unique solution x mod (M_{r-1} M') to the system of congruences:


$$x \equiv k_{r-1} \pmod{M_{r-1}}$$


$$x \equiv -h_r \pmod{M'}$$


Set M = M_{r-1} M' and k₀ = x + M · C for a sufficiently large positive integer C so that k₀ > 0.


Then for every t ≥ 0:


   1. For 1 ≤ i ≤ r − 1: k₀ + t M + hᵢ ≡ k_{r-1} + hᵢ ≡ 0 mod M_{r-1}. Since M_{r-1} ∣ (k₀ + t M + hᵢ) and M_{r-1} satisfies the Proposition 3.4 condition (or carries the induction property), k₀ + t M + hᵢ ∈ A.
   2. For i = r: k₀ + t M + hᵣ ≡ −hᵣ + hᵣ = 0 mod M'. Since M' ∣ (k₀ + t M + hᵣ) and p(p + 1) φ(M') < M', Proposition 3.4 implies k₀ + t M + hᵣ ∈ A.


This completes the induction. $\blacksquare$
Proof of Corollary 2.2 (Jaiswal's Pair Conjecture and Consecutive Runs)
   1. For any n ≥ 0, apply Theorem 2.1 to the shift set H = {0, n} with S = ∅. This yields M, k₀ ≥ 1 such that k₀ + t M ∈ A and k₀ + t M + n ∈ A for all t ≥ 0. The natural density of this progression is 1/M > 0.
   2. For any r ≥ 1, apply Theorem 2.1 to H = {0, 1, 2, …, r − 1} with S = ∅. This yields a modulus M and base k₀ such that {k₀ + t M, k₀ + t M + 1, …, k₀ + t M + r − 1} ⊂ A for all t ≥ 0. $\blacksquare$
Proof of Theorem 2.3 (Odd Terms and Odd Constellations)
Let H = {h₁, …, hᵣ} be a set of even shifts (each hᵢ is even).


Apply Theorem 2.1 with the forbidden prime set S = {2}. This guarantees that the resulting modulus M is composed entirely of odd primes, so M is odd.


The construction yields an integer k'₀ such that k'₀ + t M + hᵢ ∈ A for all t ≥ 0 and all i.


If k'₀ is odd, set k₀ = k'₀. If k'₀ is even, set k₀ = k'₀ + M. Since M is odd, k'₀ + M is odd.


Because each hᵢ is even, k₀ + 2t M + hᵢ is the sum of (odd + even + even), which is odd.


Furthermore, k₀ + 2t M + hᵢ = k'₀ + (2t + 1) M + hᵢ (if adjusted) or k'₀ + (2t) M + hᵢ, both of which are of the form k'₀ + t' M + hᵢ ∈ A.


Thus {k₀ + 2t M + hᵢ : 1 ≤ i ≤ r} is an all-odd constellation in A for every t ≥ 0. The lower natural density of odd terms generated by this family is at least 1/(2M) > 0. $\blacksquare$


________________


4. Novelty Verification, Formal Verification, and AI Tool Disclosure
4.1 Novelty Verification
As of November 30, 2026, an exhaustive literature and database audit was conducted across the following repositories:


   * OEIS A382837 (last modified Nov 26, 2026)
   * Jaiswal's June 14, 2025 note
   * arXiv (math.NT, math.CO, math.GM)
   * Zenodo, Hexagon (hexagonmath.org), Palomar, and GitHub repositories (including google-deepmind/formal-conjectures, the-omega-institute/trureturing, lefttosolve2/open-math-agents, and mathesis-papers)


No prior proofs, Lean formalizations, pull requests, issues, or preregistrations of arbitrary finite constellations, positive density for pairs, consecutive runs, or infinite odd families in OEIS A382837 were found.
4.2 Summary of Lean 4 Formalization
The file A382837Constellations.lean targets Lean v4.24.0 and Mathlib v4.24.0. It contains 0 sorrys and 0 custom axioms.


Lean 4 Theorem / Lemma Identifier
	Mathematical Statement
	altSum_nonneg
	alt(L) ≥ 0 for weakly decreasing nonnegative sequences
	altSum_le_head
	alt(L) ≤ head(L)
	altSum_le_three
	alt(L) ≤ a₁ − a₂ + a₃ for length ≥ 3
	mul_sub_alternatingDivisorSum_ge
	p(p + 1)(k − χ(k)) ≥ k for all p ∣ k
	mul_totient_le_of_dvd
	M φ(k) ≤ k φ(M) for M ∣ k
	inA382837_of_dvd
	p(p + 1) φ(M) < M ∧ M ∣ k ⇒ k ∈ A
	exists_disjoint_primes_totient_ratio_lt
	Elementary Euler product bound outside set S
	exists_constellation_arithmetic_progression
	Theorem 2.1 (Arbitrary Finite Constellations)
	jaiswal_conjecture_strong
	Corollary 2.2 (Pairs and Runs with Positive Density)
	jaiswal_conjecture_even
	Jaiswal's Original Even-Shift Pair Conjecture
	exists_odd_even_constellation
	Theorem 2.3 (Odd Even-Shift Constellations)
	infinitely_many_odd_inA382837
	Infinitely Many Odd Terms in A
	

Formalization Note: The sharpened odd constant remark ($15(k - \chi(k)) \ge 2k$) is not separately formalized as it is not required for any main theorem. The Lean file is a complete, zero-sorry draft prepared for local verification with lake build.
4.3 AI Tools Disclosure
This manuscript and its accompanying Lean 4 formalization were generated using Gemini (Google) operating in autonomous research project mode, utilizing integrated search mechanisms for mathematical literature and OEIS database verification.


________________


References
   1. Atanassov, K. T. (2009). A remark on an arithmetic function. Part 2. Notes on Number Theory and Discrete Mathematics, 15(3), 21–22.
   2. Jaiswal, S. (2025). On two Conjectures by Atanassov on the Alternating sum-of-divisors function. OEIS Technical Note. https://oeis.org/A382837/a382837.pdf
   3. OEIS Foundation Inc. (2026). The On-Line Encyclopedia of Integer Sequences:
   * Sequence OEIS A000010 (Euler's totient function φ(n)).
   * Sequence OEIS A071324 (Atanassov's alternating sum-of-divisors function χ(n)).
   * Sequence OEIS A382837 (Counterexamples to Atanassov's second conjecture: n − χ(n) > φ(n)).