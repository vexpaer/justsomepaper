# Complete resolution of Sundarrajan–Murugan Conjecture 4.1

By Ximing Wang (with AI assistance). **Provisional first complete resolution** of Conjecture 4.1 in Sundarrajan R. and Murugan V., “Gap-vertex labellings of generalized Petersen graphs,” *Ars Combinatoria* **168** (2026), 123–137. [DOI: 10.61091/ars168-08](https://doi.org/10.61091/ars168-08) · [Original article](https://combinatorialpress.com/ars-articles/).

## Main theorem

For every generalized Petersen graph (P(n,k)), with (n\ge3) and (1\le k<n/2),

\[
\chi_v^g(P(n,k))=
\begin{cases}
4,&(n,k)\in\{(3,1),(6,2)\},\\
2,&n\text{ is even and }k\text{ is odd},\\
3,&\text{otherwise}.
\end{cases}
\]

This settles the full parameter range of Conjecture 4.1. The original 2026 article establishes the bipartite case and several non-bipartite families, then states the classification as Conjecture 4.1.

## Priority assessment (2026-12-07)

A literature and GitHub search found the original article, which explicitly leaves Conjecture 4.1 open, but no earlier complete resolution or prior Lean formalization of this theorem. The proof and Lean priority claims are therefore recorded as **provisional firsts**, pending independent mathematical review and broader indexing.

## Verification

- **Lean 4.36.0:** 10 source modules, 4,357 lines, 79 theorems and lemmas. The supplied verification report records `lake clean && lake build` with 22/22 jobs passing. The source contains no `sorry`, `admit`, custom `axiom`, or `native_decide`; it has no Mathlib dependency. The main theorem is `GapPetersen.sundarrajan_murugan_conjecture_4_1`, with reported axiom dependencies `[propext, Classical.choice, Quot.sound]`.
- **Independent Python verifier:** exhaustively rules out gap-[3] labellings for the two exceptional graphs and checks the explicit constructions for all 5,550 graphs with (3\le n\le150). The verifier was run successfully: 5,550/5,550 passed, zero failures.
- **Repository CI:** extracts the Lean source bundle, builds the project, audits forbidden proof placeholders and axiom dependencies, and runs the Python verifier. The release job runs only after the verification job succeeds on `main`.

The Python finite-range checks are regression evidence; the universal theorem is established by the Lean formalization.

## Files

- [Proof PDF](proof.pdf)
- [LaTeX source](manuscript.tex)
- [Lean source archive](gap_petersen_lean_source.zip) — includes all ten Lean modules, `lakefile.toml`, `lean-toolchain`, the manuscript and verifier
- [Python verifier](verify_gap_petersen.py)

## Reproduce

```bash
unzip gap_petersen_lean_source.zip
cd gap_petersen_lean
lake clean && lake build
python3 verify_gap_petersen.py
```
