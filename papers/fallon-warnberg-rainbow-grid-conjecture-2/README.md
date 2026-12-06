# Exact Rainbow Numbers for Fixed-Difference and Parallel APs on Grids

**Author:** Ximing Wang.

[![Lean and release CI](https://img.shields.io/github/actions/workflow/status/vexpaer/justsomepaper/fallon-warnberg-rainbow-grid-conjecture-2-lean.yml?branch=main)](https://github.com/vexpaer/justsomepaper/actions/workflows/fallon-warnberg-rainbow-grid-conjecture-2-lean.yml) [![Release](https://img.shields.io/github/v/release/vexpaer/justsomepaper?filter=fallon-warnberg-rainbow-grid-conjecture-2-v*)](https://github.com/vexpaer/justsomepaper/releases/tag/fallon-warnberg-rainbow-grid-conjecture-2-v1.0.0)

**Priority:** mathematical result 🟡 provisional first resolution; Lean formalization 🟡 provisional first formalization of this resolution. See [SCOPE_AUDIT.md](SCOPE_AUDIT.md).

This project resolves Conjecture 2 from Fallon, Manhart, Miller, Rehm, Warnberg, and Zinnel, *Rainbow numbers of [m] × [n] for x₁+x₂=x₃*, INTEGERS 23 (2023), #A47, p. 29 ([arXiv:2301.10349](https://arxiv.org/abs/2301.10349)).

## Main results

Let D₁,…,Dₖ be the maximal δ-diagonals partitioning [m] × [n], for nonzero δ ∈ ℤ².

1. **Exact fixed-difference formula**

   rb([m] × [n], δ, 3) = 1 + Σᵢ (⌊|Dᵢ|/2⌋ + 1).

2. **Sharp resolution of Conjecture 2**

   The conjectured expression 1 + Σᵢ (aw([|Dᵢ|],3) − 1) agrees with the true fixed-difference rainbow number exactly when every diagonal has length at most 5. It is strictly too small whenever at least one diagonal has length at least 6. In particular, [6] × [6] with δ=(1,1) gives 27 rather than 26.

3. **Parallel-direction companion theorem**

   If all positive multiples tδ are allowed as common differences, the conjectured additivity expression is valid for every grid and nonzero direction. The proof is an instance of disjoint-union rainbow additivity for finite 3-uniform hypergraphs.

The distinction is that fixed-δ triples become consecutive 3-APs on each diagonal, while allowing all tδ gives all-step 3-APs. Their one-dimensional rainbow numbers differ from length 6 onward.

## Prior work and attribution

- The 2023 source paper explicitly states Conjecture 2 in its Future Work section. Its earlier main theorem concerns the different Schur equation x₁+x₂=x₃.
- The exact one-dimensional anti-van der Waerden values used for the parallel version are due to Berikkyzy, Schulte, and Young (2017), building on earlier bounds of Butler et al. (2016). Those results are credited, not claimed here as new.
- Google DeepMind's [formalization of arXiv:2301.10349](https://github.com/google-deepmind/formal-papers-2023/tree/main/arxiv/2301.10349) covers the source paper's Sections 2–5. Its project README does not include Section 6's Conjecture 2; it is prior related formalization, not a formalization of the present resolution.

## Lean verification scope

The supplied Lean 4.36.0 source reports a clean build with zero Mathlib dependencies, zero sorry, zero warnings, and standard core axioms only. Repository CI rebuilds the project and audits the named theorem axioms.

- rb_grid_fixed_delta_exact is formalized for natural d₁,d₂ with d₁+d₂>0; the paper's coordinate-reflection reduction from signed integer directions is not formalized.
- The parallel-direction theorem and sharpness dichotomy are parameterized by awVal : ℕ → ℕ and a hypothesis that each awVal L is the exact anti-van der Waerden number for the interval. The Lean development proves the conditional reduction but does not construct a global awVal or formalize its existence for all lengths.

See [SCOPE_AUDIT.md](SCOPE_AUDIT.md) and [PRIORITY.md](PRIORITY.md).

## Reproduce

The original source bundle is preserved byte-for-byte as [original-source.zip](original-source.zip). The corrected canonical manuscript and verifier are [manuscript.tex](manuscript.tex) and [verify.py](verify.py).

```bash
bash reproduce.sh /tmp/fallon
```

The script overlays the corrected manuscript, verifier, and axiom audit on the original Lean source, runs lake clean && lake build, checks the named theorem axioms, and runs the standard-library Python verifier.

## References

1. Z. Berikkyzy, A. Schulte, and M. Young, *Anti-van der Waerden numbers of 3-term arithmetic progressions*, Electronic Journal of Combinatorics 24 (2017), no. 2, P2.39 ([arXiv:1604.08819](https://arxiv.org/abs/1604.08819)).
2. S. Butler et al., *Rainbow arithmetic progressions*, Journal of Combinatorics 7 (2016), no. 4, 595–626.
3. K. Fallon et al., *Rainbow numbers of [m] × [n] for x₁+x₂=x₃*, INTEGERS 23 (2023), #A47 ([arXiv:2301.10349](https://arxiv.org/abs/2301.10349)).
