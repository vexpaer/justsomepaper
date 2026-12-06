# Complete Proof of Andrew Vince (2017) Conjecture 3

**Author:** Ximing Wang.

[Zenodo preprint v1.0.0](https://doi.org/10.5281/zenodo.24793911) · DOI `10.5281/zenodo.24793911`

This repository contains a complete, machine-verified proof of **Conjecture 3** from Andrew Vince, *"Counting connected sets and connected partitions of a graph"*, *Australasian Journal of Combinatorics* **67**(2), 2017, pp. 281–293 (`https://ajc.maths.uq.edu.au/pdf/67/ajc_v67_p281.pdf`).

## Main Result

Vince (2017, Conjecture 3, p. 292) conjectured that every *dense* infinite family of graphs $\mathcal{G}$ (i.e., for every $c > 0$, $\delta(G) > c$ for all but finitely many $G \in \mathcal{G}$) has super-exponential growth with respect to the connected partition number $P(G)$ ($\liminf_{G \in \mathcal{G}} P(G)^{1/|V(G)|} = \infty$).

We prove this conjecture completely (without relying on Vince's auxiliary Conjecture 4) by establishing the explicit universal finite-graph lower bound:
$$P(G)^4 \;\ge\; \prod_{v \in V(G)} (d_G(v) + 1) \;\ge\; (\delta(G) + 1)^{|V(G)|}$$
for every finite simple graph $G$ of order $n = |V(G)| \ge 1$.

## Contents

- `manuscript.tex`, `manuscript.pdf`: Complete self-contained research manuscript.
- `lean-toolchain`, `lakefile.toml`, `VinceConnectedPartitions.lean`, `VinceConnectedPartitions/Basic.lean`, `VinceConnectedPartitions/Main.lean`: Pure **Lean 4.36.0** formalization (zero Mathlib, zero `sorry`, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- `verify.py`: Zero-dependency Python 3 verification script computing exact values of $P(G)$ and validating the star-partition bound, degree-product bound, and minimum-degree bound across standard and random graphs.

## Build & Verify

```bash
lake build
python3 verify.py
```
