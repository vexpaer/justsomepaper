# Arbitrary Finite Constellations and Odd Terms in OEIS A382837


Strengthenings of Shreyansh Jaiswal's conjecture in [OEIS A382837](https://oeis.org/A382837), generalized to arbitrary finite integer constellations (both even and odd shifts) with positive lower natural density, plus infinitely many odd terms in A382837.


## Contents


- `Jaiswal_OEIS_A382837_Manuscript` (Google Doc) and `Jaiswal_OEIS_A382837_Manuscript.tex`: Complete English mathematical manuscript (problem statement, literature context, full proofs, novelty-check scope, Lean formalization details, and AI tool disclosure).
- `A382837Constellations.lean`: Complete, zero-`sorry` Lean 4 formalization of all main lemmas and theorems.
- `lakefile.toml` & `lean-toolchain`: Lean 4 project configuration (`leanprover/lean4:v4.24.0`, `mathlib4` `v4.24.0`).
- `verify_a382837.py`: Independent exact-arithmetic Python 3 verification script (standard library only).


## Main Formalized Theorems (`A382837Constellations.lean`)


- **Lean / Mathlib Version**: Lean `v4.24.0`, Mathlib `v4.24.0`
- **Sorry count / custom axioms**: `0` `sorry`s, `0` custom axioms
- **Key declarations** (namespace `OEISA382837`):
  - `altSum`, `alternatingDivisorSum`, `InA382837`
  - `mul_sub_alternatingDivisorSum_ge` (Lemma 3.2: `p*(p+1)*(k - χ(k)) ≥ k` for any prime `p ∣ k`)
  - `mul_totient_le_of_dvd` (Lemma 3.3: `M * φ(k) ≤ k * φ(M)` for `M ∣ k`)
  - `inA382837_of_dvd` (Proposition 3.4: sufficient divisibility criterion)
  - `exists_disjoint_primes_totient_ratio_lt` (Lemma 3.5: elementary finite Euler-product lemma)
  - `exists_constellation_arithmetic_progression` (Theorem 2.1: arbitrary finite constellations in A382837)
  - `jaiswal_conjecture_strong` & `jaiswal_conjecture_even` (Corollary 2.2: resolution of Jaiswal's conjecture for all `n`, even or odd)
  - `exists_odd_even_constellation` & `infinitely_many_odd_inA382837` (Theorem 2.3: infinitely many odd terms and odd even-shift constellations)
- **Not formalized**: The numerical remark on the sharpened odd constant `15*(k - χ(k)) ≥ 2*k` (not needed for the main theorems, since `p*(p+1) = 12` for `p = 3` already suffices).


## Verification & Reproduction Instructions


During authoring the container was unable to run Lean. The November 30 repository CI subsequently passed the build and selected-declaration axiom audit; see the project README. The original even-gap conjecture had already been proved in Left to Solve [PR #20036](https://github.com/lefttosolve2/open-math-agents/pull/20036); no duplicate submission or first-priority claim is warranted. The separately verified December 23 density bound is documented in [DENSITY_CERTIFICATE.md](DENSITY_CERTIFICATE.md), without a Lean claim. To reproduce locally:


```bash
# 1. Verify the Lean 4 formalization
lake exe cache get
lake build


# 2. Run the independent Python verification script
python3 verify_a382837.py
```


## AI Tools Used


Gemini (Google) in autonomous task mode, with Google Search and web browsing for literature and novelty verification.