# Resolution of the Fischermann–Rautenbach–Volkmann (2003) Conjecture

**Author:** Ximing Wang.

[Zenodo preprint v1.0.0](https://doi.org/10.5281/zenodo.24793808) · DOI `10.5281/zenodo.24793808`

Complete mathematical proof, pure **Lean 4.36.0** formalization (zero Mathlib), and independent Python 3 verification of the **Fischermann–Rautenbach–Volkmann (2003) Conjecture** (*Discrete Mathematics* 260(1–3), 197–203; also Conjecture 2 in Fraboni & Shank, *Australasian J. Combin.* 46 (2010), 91–99).

## Main Result

For every integer $\gamma \ge 2$ and every integer $n \ge 3\gamma$, the maximum number of edges $m(n, \gamma)$ of a finite simple graph $G$ of order $n$ without isolated vertices having a unique minimum dominating set of cardinality $\gamma$ is

$$m(n, \gamma) = \binom{n - \gamma}{2} - \gamma(\gamma - 2).$$

## Verification Summary

- **Toolchain**: `leanprover/lean4:v4.36.0` (zero external dependencies, zero Mathlib).
- **Build**: `lake clean && lake build` — **20/20 jobs passed**, **0 errors**, **0 warnings**, **0 `sorry`**, **0 `native_decide`**.
- **Axioms**: `fischermann_upper_bound`, `extremalGraph_edgeCount`, and `fischermann_conjecture_complete` depend only on `[propext, Classical.choice, Quot.sound]`.
- **Total Lean code**: 5,686 lines across 8 modules (`Graph.lean`, `PrivateNeighbors.lean`, `PairGraph.lean`, `PairGraphGeneral.lean`, `PairBounds.lean`, `MainTheorem.lean`, `Extremal.lean`, `Verification.lean`).
- **Python verifier**: `python3 verify.py` (zero external dependencies) exits with code 0 after testing:
  1. Extremal family $E(n, \gamma)$ (8 brute-force UMD checks + 84 large instances up to $\gamma = 15, n = 60$).
  2. Exhaustive enumeration of all 32,768 labeled graphs on $n = 6$ vertices (1,260 UMD graphs).
  3. 486 randomized UMD graphs across 11 distinct $(n, \gamma)$ pairs ($\gamma \in \{2, 3, 4\}$).
  4. Exhaustive verification of all four abstract `PairHyp` inequalities across 3,832 pair graphs (2,288 satisfying `BothNonIso`).

## Reproducing Locally

```bash
# 1. Verify the pure Lean 4.36.0 proof
lake clean && lake build

# 2. Run the independent Python 3 verifier
python3 verify.py

# 3. Compile the manuscript
pdflatex manuscript.tex && pdflatex manuscript.tex
```
