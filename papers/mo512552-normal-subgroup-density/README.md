# MathOverflow 512552 — Normal Subgroup Densities in Infinite Groups

**Author:** Ximing Wang.

[Zenodo preprint v1.0.0](https://doi.org/10.5281/zenodo.24793893) · DOI `10.5281/zenodo.24793893`

**Problem**: *Which reals in $[0,1]$ can be attained as a density of normal subgroups in an infinite group?*
- MathOverflow: https://mathoverflow.net/questions/512552
- Left to Solve: https://lefttosolve.com/p/mo-512552

## Main Result

**Theorem (`MO512552.mo_512552_main`)**: Every real number $\alpha \in [0, 1]$ is attained as the asymptotic normal subgroup density
$$\rho(G) = \lim_{k \to \infty} \frac{N_k(G)}{S_k(G)} = \alpha$$
of a countable, infinite, residually finite, metabelian group $G$ with $1 \le S_k(G) < \infty$ for all $k \ge 1$.

- $\alpha = 1$: $G = \mathbb{Z}$ (`IntGroup.case_one`)
- $\alpha = 0$: $G = D_{\mathbb{P}_{\text{odd}}} = (\bigoplus_{p \ge 3\text{ prime}} C_p) \rtimes C_2$ (`DP.case_zero`)
- $\alpha \in (0, 1)$: $G = \mathbb{Z}[1/S]^2 \times D_P$, where $P$ is a greedily chosen set of odd primes with $\sum_{p \in P} 1/p < \infty$ and $S = \{2\} \cup P$ (`case_interior`).

## Contents

- `MO512552_Normal_Subgroup_Density.tex` / `.pdf` — Complete mathematical proof and formalization paper.
- `MO512552_Formal/` — Pure Lean 4.36.0 formalization (11,947 lines, zero Mathlib, zero `sorry`, zero warnings):
  - `MO512552/RatReal.lean` (1,222 lines): Self-contained `QRat`, Cauchy `Real`, `Real.TendstoRat`.
  - `MO512552/GroupDef.lean` (1,064 lines): Groups, subgroups, index, residual finiteness, Bézout direct-product splitting, $\alpha = 1$.
  - `MO512552/Primes.lean` (1,067 lines): Primes, Euclid's lemma, $\prod (1 + 1/(2n+3)^2) < 2$, Erdős 1938 proof of $\sum 1/p = \infty$.
  - `MO512552/GreedyPrimes.lean` (593 lines): Greedy odd-prime selection and convergence `greedyRho_tendsto`.
  - `MO512552/DihedralSum.lean` (2,262 lines): $D_P$ construction, subgroup classification, exact counts, $\alpha = 0$.
  - `MO512552/LocalizedZ2.lean` (1,231 lines): $\mathbb{Z}[1/S]^2$, Hermite Normal Form bijection, coprime exponent property.
  - `MO512552/Asymptotic.lean` (2,317 lines): Prime omission, periodic-sieve bounds, hyperbola identity, quadratic asymptotic for $S_k(A_S^2)$.
  - `MO512552/Main.lean` (2,183 lines) & `MO512552.lean` (8 lines): Product counts, Euler product sandwich, dominated convolution, `mo_512552_main`.
- `verify_mo512552.py` — Independent zero-dependency Python 3 verifier.
- `23_MO512552_Normal_Subgroup_Density.zip` — Complete bundled archive.

## Reproduction

### Lean 4.36.0 Verification
```bash
cd MO512552_Formal
lake clean && lake build
lake env lean --stdin << 'EOF'
import MO512552
#print axioms MO512552.mo_512552_main
EOF
```
Expected axiom output:
`'MO512552.mo_512552_main' depends on axioms: [propext, Classical.choice, Quot.sound]`

### Python 3 Verification
```bash
python3 verify_mo512552.py
```
