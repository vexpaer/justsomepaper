# Priority review — BGG A321941 Casoratian companion

**Review date:** 2026-12-05

## Mathematical priority

### Original BGG Conjecture 10

**Not first.** The integrality statement `r_k = 64^k d_k ∈ Z` for all `k ≥ 0`, together with the strengthening `r_k ∈ 2Z` for `k ≥ 1`, was already proved in ProveIt's public report *A321941 — Arithmetic Conjectures*, Part I, Theorem 1.1. The report is dated 2026-10-01 and its placement commit is [70d252805bebd07d7cdeac1d8c24737d6b077354](https://github.com/VladimirReshetnikov/ProveIt/commit/70d252805bebd07d7cdeac1d8c24737d6b077354), dated 2026-10-02. The prior theorem also gives a mod-32 congruence for `r_k`. The report is unrefereed, but it is a public prior proof under the repository's provisional-priority standard.

The earlier report uses a quadratic Wronskian invariant and develops an integral polynomial deformation `P_k(t)`. It does not state or prove the present companion-series theorem for `S(h)` and `q_k`.

### New companion-series result

**Provisional first proof.** The new claim is the existence of the companion series `S(h) = Σ s_k h^k` satisfying the two-equation backward-shift discrete Ermakov–Pinney system, together with integrality and evenness of `q_k = 64^k s_k`, the base relation `q_1 - r_1 = 16`, and `q_k ≡ r_k (mod 32)` for `k ≥ 2`.

Targeted searches used the identifiers A321941, Brent–Glasser–Guttmann, the companion/Casoratian terms, and the first companion values. The original 2019 paper, OEIS entry, and the ProveIt prior proof were found; no earlier equivalent `S(h)`/`q_k` coefficient theorem was located. This is a scoped provisional claim, not a certification of global priority.

## Lean formalization priority

**Provisional first formalization.** The ProveIt report's collection-status section explicitly says that its A321941 proof is not formalized in Lean, Rocq, or another proof assistant. The only earlier GitHub Lean hit found in the targeted search was [OMA PR #82930](https://github.com/lefttosolve2/open-math-agents/pull/82930). Its imported statement is `theorem main : ∀ n : ℕ, ∃ d : ℕ, d = 1`, which proves only a tautology and does not formalize A321941. No valid earlier Lean formalization of the original conjecture or the companion `q_k` theorem was found.

The supplied Lean archive contains the actual rational recurrence, formal power-series construction, equivalence with BGG Corollary 15, and the four main declarations listed in the project README. The package reports zero `sorry` and only Lean core axioms. The repository CI independently rebuilds and audits the declarations.

## Search evidence

- [ProveIt prior article — Theorem 1.1 and collection status](https://github.com/VladimirReshetnikov/ProveIt/blob/main/SetTheory/Cardinals/docs/reports/congruences-and-valuations/a321941-asymptotic-coefficient-integrality/article.tex)
- [ProveIt placement commit, 2026-10-02](https://github.com/VladimirReshetnikov/ProveIt/commit/70d252805bebd07d7cdeac1d8c24737d6b077354)
- [OMA PR #82930 — invalid tautological Lean statement](https://github.com/lefttosolve2/open-math-agents/pull/82930)
- [BGG 2019 paper](https://arxiv.org/abs/1812.00316)
- [OEIS A321941](https://oeis.org/A321941)

## Filing decision

Filed under `papers/` because the companion `S(h)`/`q_k` theorem is a new mathematical contribution with provisional proof priority. The original Conjecture 10 proof and its evenness strengthening are credited to ProveIt and are not claimed as first. The Lean package is included with the paper; it is not duplicated under `formalizations/`.
