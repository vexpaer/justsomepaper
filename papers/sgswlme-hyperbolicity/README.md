# Global Hyperbolicity, Exact Symmetrization, and Sharpness for SGSWLME

## Priority assessment — 2026-12-07

**Mathematical proof: provisional first. Lean formalization: first located for the new results.** The original [Kuijpers–Koellermeier paper](https://arxiv.org/abs/2607.14750) (July 2026), §5.2 Theorem 5.2 / Eq. (5.16), leaves general K and N>1 open; §5.3 treats uniform K=1. The present manuscript extends the raw Eq. (4.7) with a general commuting-algebra symmetrizer, minimal regularization, exact spectrum, sharpness examples and arbitrary skewness K=1. The previously established symmetric special cases are not claimed as new. Related [Dai–Epshteyn–Narayan SWE work](https://doi.org/10.1137/20M1360736) concerns a different model. [GitHub code search](https://github.com/search?q=SGSWLME&type=code) did not locate an earlier equivalent Lean formalization.

## Artifacts

- [Manuscript PDF](sgswlme_hyperbolicity.pdf)
- [Original complete source archive](round28_sgswlme_hyperbolicity.zip): PDF, LaTeX, README, all Lean sources and Python verifier.
- [Python verifier](verify_sgswlme.py)

Gemini reports Lean 4.36.0, 5967 lines, 219 theorems/lemmas, 22/22 build jobs, no sorry and only core axioms. Original source archive is preserved unchanged. The master spectral theorem establishes positivity and eigenvector identities; multiplicities and existence of a complete real eigenbasis are not separately asserted in that master statement. Hyperbolicity is encoded through exclusion of nonreal eigenpairs and Jordan chains over an abstract ordered field; scope should not be overstated as an explicit real diagonalization theorem. No independent local build was required for intake. CI verifies the supplied Lean package.

```sh
unzip round28_sgswlme_hyperbolicity.zip
cd round28_sgswlme_hyperbolicity/lean_sgswlme
lake build
```
