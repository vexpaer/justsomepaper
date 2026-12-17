# MathOverflow 203695 — q-binomial alternating-sum conjectures

**Status:** 🟡 provisional first proof; 🟡 provisional first Lean formalization.

This package proves the two evaluations posed by Johann Cigler in [MathOverflow 203695](https://mathoverflow.net/questions/203695/some-q-analogues-of-sum-limits-j-kk-1-j-binomnk-j) (23 April 2015). The original question presents them as computer-experiment conjectures and has no posted answer. Targeted literature and public-code searches found no earlier proof or equivalent formalization of these two exact evaluations.

## Main results

For a generic q in a commutative field K, and 0 ≤ k ≤ n:

**Conjecture 1** (exponent 3·binom(j,2)):
\[
\sum_{j=-k}^{k}(-1)^j q^{3\binom{j}{2}}
{n\brack k-j}_q{n\brack k+j}_q
=(q^k+q^{n-k}-q^n){n\brack k}_q.
\]

**Conjecture 2** (exponent 2·binom(j,2) = j(j−1)):
\[
\sum_{j=-k}^{k}(-1)^j q^{j(j-1)}
{n\brack k-j}_q{n\brack k+j}_q
=
\begin{cases}
1,&k=0,\\
q^k{n\brack k}_q
\dfrac{(-q^{n-k+1};q)_{k-1}(1+q^{n-2k})}{(-q;q)_k},&1\le k\le n.
\end{cases}
\]
The k=0 case is separated to avoid a negative Pochhammer index.

The package also formalizes the known Cigler base identity
\[
\sum_{j=-k}^{k}(-1)^j q^{j(3j-1)/2}{n\brack k-j}_q{n\brack k+j}_q={n\brack k}_q,
\]
a companion involution cancellation, and a companion r-variant derived from the base identity. The base identity is prior work; the companion involution is closely related to a cancellation in Prodinger (2020, §2).

## Source correction audit

The incoming Drive README and PDF incorrectly simplified Conjecture 2's right-hand side to only {n bracket k}. The original MathOverflow post includes the Pochhammer factor shown above; the supplied Lean theorem and Python verifier use that correct expression. The simplified statement is false: at n=2, k=1, q=2, the left-hand side is 4 while the erroneous right-hand side is 3.

The incoming manuscript also gave the terminating q-Pfaff–Saalschütz balance as cd=abq^(n+1). The formalized identity uses cd=abq^(1−n); the repository manuscript now matches the Lean statement and includes its nonvanishing hypotheses.

The supplied Lean archive's top-level Main.lean docstring also contains the stale simplified Conjecture 2 display and misattributes the companion r-variant. The theorem implementation in Conjecture2.lean and the independent Python verifier use the correct original-MO formula. This repository overlays a corrected Main.lean docstring during CI; the proof terms are unchanged.

## Verification

- Lean 4.36.0, Init-only; 8 project files, 5,388 source lines, 224 declarations.
- Supplied Lean report: 18/18 Lake build jobs; 0 sorry, 0 native_decide, standard axioms only. CI replays the build and prints an axiom audit.
- verify_mo203695.py: five exact-arithmetic suites over Q(q), including both conjectures, the generating-function recurrence, terminating hypergeometric identities, and companion identities.
- Python tests cover 0 ≤ k ≤ n ≤ 14 for both main identities. The corrected TeX manuscript was compiled locally to a six-page PDF; CI checks the source structure while concentrating on the Lean build and exact-rational tests.

## Files

- paper.tex — corrected manuscript source; CI compiles the PDF.
- lean/MO203695Lean.zip — original Lean source archive from the supplied Drive package.
- lean/Main.lean — corrected top-level module documentation, overlaid during CI.
- lean/AxiomAudit.lean — CI axiom audit.
- verify_mo203695.py — independent exact-rational verifier.
- .github/workflows/mo203695-qbinomial-identities-lean.yml — Lean build, verifier, PDF compilation, and release workflow.

## References

- [MathOverflow 203695](https://mathoverflow.net/questions/203695/some-q-analogues-of-sum-limits-j-kk-1-j-binomnk-j).
- [H. Prodinger, A new recursion for Bressoud's polynomials (2020), DOI 10.30538/psrp-odam2020.0034](https://doi.org/10.30538/psrp-odam2020.0034).
