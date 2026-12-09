# Shiu–Lau Conjecture 5.1 — constructive families for edge k-product cordial K_{2,2n}

**Author:** Ximing Wang.  
**Research disclosure:** AI-assisted proof development and Lean formalization.

## Status and scope

This project proves and formally verifies several general sufficient families for Conjecture 5.1 of Wai Chee Shiu and Gee-Choon Lau, *Edge k-product cordial labeling of complete bipartite graph K_{2,2n}*, Utilitas Mathematica 128 (2026), 427–439, [DOI 10.61091/um128-20](https://doi.org/10.61091/um128-20).

The result is **partial**. Conjecture 5.1 remains open for a finite set of composite moduli for each fixed n. This repository does not claim a complete resolution of the conjecture.

For every n ≥ 4 and k ≥ 4n + 1, the formalized constructions establish edge k-product cordiality in each of these cases:

1. **Large-order units:** (Z/kZ)× contains a unit of order at least 4n. This includes all primes k ≥ 4n + 1.
2. **All prime powers:** k = p^j for any prime p and j ≥ 1.
3. **Twice odd prime powers:** k = 2p^j for any odd prime p and j ≥ 1.
4. **Coprime odd prime-power factors:** k = a p^j, with a ≥ 2, gcd(a,p)=1 and φ(p^j) ≥ 2n.
5. **Coprime powers-of-two factors:** k = b 2^a, with b ≥ 3 odd and 2^(a−2) ≥ 2n.
6. **Explicit witnesses:** 16 additional composite pairs (n,k), listed in the manuscript and Lean module Witnesses.lean.

For a fixed n, any composite k ≥ 4n + 1 outside the general families must satisfy λ(k) < 4n, φ(p^j) < 2n for every odd prime-power factor p^j ∥ k, and 2^(a−2) < 2n for the 2-adic factor 2^a ∥ k. These bounds leave only finitely many candidates for each fixed n.

## What changed from the v1 research package

The earlier v1 Drive package had the large-order-unit and unitary-factor constructions, partial 2-adic lemmas, and explicit witnesses. The v2 package completes the general 2-power and odd-prime-power arguments, proves the full 2p^j family, and adds the general composite CRT factor theorems. The earlier components and explicit witnesses are not claimed as new in this version.

## Lean and computational verification

- Lean 4.36.0, Init only, zero external dependencies.
- 12 Lean modules, 9,327 Lean source lines.
- Supplied build report: lake build, 24/24 jobs, 0 errors, 0 warnings, 0 sorry, 0 native_decide.
- Main.lean audits the core theorem declarations; reported dependencies are propext, Classical.choice, and Quot.sound.
- verify_k22n.py checks 1,829 concrete instances. It was run during this review and all four suites passed.
- The repository CI independently rebuilds the Lean project, checks the theorem axioms, reruns Python verification, and publishes the release only after success.

## Main files

- round92_shiu_lau_k22n.zip — complete Lean project and source bundle.
- verify_k22n.py — independent zero-dependency Python verifier.
- paper/paper.tex — canonical manuscript source; the release contains its compiled PDF.

## Prior work and links

- Shiu & Lau (2026), [original Conjecture 5.1 paper](https://doi.org/10.61091/um128-20).
- Shiu & Lau (2026), [invalid proofs and revisions](https://doi.org/10.61091/jcmcc131-12); this is related background, not a prior proof of Conjecture 5.1.
- [Original v2 Drive folder](https://drive.google.com/drive/folders/1O9ySNuVgNfJqH5-86EIPhAmOgMtlZlwK).

See [PRIORITY.md](PRIORITY.md) for the scoped priority assessment and comparison with the v1 package.
