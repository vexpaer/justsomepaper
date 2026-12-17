# Scope audit

## Formal statement

For a star forest G = S_{n₁} ∪ … ∪ S_{n_t}, let q = Σᵢ nᵢ and let cᵢ be the center of the i-th star. If G has a strongly even harmonious labeling f, then

(q+t)(q+t−1) + 2 Σᵢ (nᵢ−1)f(cᵢ) ≤ 2q(q+1).

For G = S_n ∪ kP₂ this implies 2k² ≤ n(n+1). Hence n ≥ 3 and k ≥ n gives a contradiction.

## Proof audit

1. The strong condition means the q unreduced edge sums are exactly 2,4,…,2q.
2. Their total is q(q+1).
3. The degree-weighted vertex-label sum is exactly the sum of all vertex labels plus Σᵢ(nᵢ−1)f(cᵢ).
4. Injectivity into nonnegative integers gives Σ_v f(v) ≥ (q+t)(q+t−1)/2.
5. Combining these identities yields the universal inequality.
6. For S_n ∪ kP₂, q=n+k, t=k+1 and the only nonzero center-excess term is (n−1)f(c₁) ≥ 0, giving the quadratic obstruction.
7. For n ≥ 3 and k ≥ n, 2k² ≥ 2n² > n²+n, contradiction.

## Lean coverage

The master theorem R115.gallian_schoenhard_2014_resolution covers:
- the universal inequality for arbitrary valid star forests;
- nonexistence for S_n ∪ kP₂ when n ≥ 3 and k ≥ n;
- nonexistence for every single star S_n;
- the explicit positive construction for 2k ≤ n+1;
- exact iff classifications for n = 3, 4, 5.

Additional declarations in R115/Refutation.lean prove the general necessary bound and nonexistence whenever 2k² > n(n+1). R115/Construction.lean formalizes eight finite gap witnesses for (n,k) = (4,3), (6,4), (7,5), (8,5), (8,6), (9,6), (10,6), (10,7).

The project is Init-only, with no Mathlib dependency. No sorry, admit or native_decide occurs in the Lean source. The master module includes #print axioms audits; the reported core axioms are Lean's standard [propext, Classical.choice, Quot.sound].

## Python coverage and limitation

The verifier checks 2,548 closed-form instances, all eight finite gap witnesses, the quadratic inequality on generated labelings, and exhaustive backtracking for S₃ ∪ 3P₂ and S_n (2 ≤ n ≤ 6). It reports ALL_PASS.

The Python checks are finite consistency checks. The universal inequality and infinite refutation are established by Lean theorem proofs, not by finite search.

## Remaining scope

The inequality is necessary for all n,k, but its sufficiency is not proved for arbitrary n. Exact thresholds are established through n = 10. No complete classification of S_n ∪ kP₂ for every n ≥ 11 is claimed.
