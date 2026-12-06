# Affirmative Resolution of Zaker's Conjecture on $(\Gamma, b)$-Boundedness of $b$-Monotone Graphs

**Author:** Ximing Wang.

This repository contains the complete mathematical proof, pure Lean 4.36.0 formalization (zero Mathlib), and independent Python 3 verification resolving **Manouchehr Zaker's Conjecture (2020)** in full generality:

- M. Zaker, *"A note concerning the Grundy and $b$-chromatic number of graphs"*, [arXiv:2003.14233](https://arxiv.org/abs/2003.14233) (2020), Conjecture (p. 4).
- Z. Masih and M. Zaker, *"On Grundy and $b$-chromatic number of some families of graphs: a comparative study"*, *Graphs and Combinatorics* **37** (2021), [arXiv:2012.10070](https://arxiv.org/abs/2012.10070) (Conjecture 1).
- Z. Masih and M. Zaker, *"A comparison of the Grundy and $b$-chromatic number of $K_{2,t}$-free graphs"*, *Graphs and Combinatorics* **39** (2023), Article 24.

## Main Results

We prove that there exists an explicit computable function $F : \mathbb{N} \to \mathbb{N}$ (`zakerBound`) such that:

1. **Hereditary $(\Gamma, b)$-Boundedness (`zaker_hereditary_bound`)**: For every integer $p \ge 1$ and every simple graph $G$ (finite or infinite) whose induced subgraphs all have $b$-chromatic number at most $p$, every Grundy coloring of $G$ uses at most $F(p)$ colors; hence $\Gamma(G) \le F(p)$.
2. **Zaker's Conjecture (`zaker_conjecture`)**: For every $b$-monotone graph $G$ with $b(G) = p \ge 1$, $\Gamma(G) \le F(p)$. Thus the family of all $b$-monotone graphs is $(\Gamma, b)$-bounded.

The proof is completely elementary and Ramsey-theoretic: a two-stage Heavy/Light Dichotomy Lemma shows that any graph with $\Gamma(G) > F(p)$ must contain an induced subgraph $H$ with $b(H) \ge p + 1$, witnessed by one of three explicit patterns: a clique $K_{p+1}$, a private-neighbor star, or a colored double half-graph.

## Project Structure

- `manuscript.tex` / `manuscript.pdf`: Complete publication-ready English manuscript.
- `lean-toolchain`: Pinned to `leanprover/lean4:v4.36.0`.
- `lakefile.toml`: Standalone Lake package (`ZakerBMonotoneGrundy`, zero external dependencies).
- `ZakerBMonotoneGrundy.lean` (3 lines): Root library export.
- `ZakerBMonotoneGrundy/Basic.lean` (46 lines): `SimpleGraph`, `inducedSubgraph`, `IsGrundyColoring`, `IsBColoring`, `HasHereditaryBBound`, `IsBMonotoneWith`.
- `ZakerBMonotoneGrundy/Ramsey.lean` (131 lines): Explicit binomial Ramsey bound `ramseyBound` and ordered-list 2-color Ramsey theorem `ramsey_list`.
- `ZakerBMonotoneGrundy/MainTheorem.lean` (904 lines): Forbidden-pattern `b`-coloring lemmas, `greedy_extract`, `dichotomy_lemma`, `zaker_hereditary_bound`, and `zaker_conjecture`.
- `verify.py`: Independent zero-dependency Python 3 verification script.

## Verification

```bash
# Lean 4.36.0 build (10/10 jobs, 0 errors, 0 warnings, 0 sorry, standard axioms only)
lake build

# Independent Python 3 verification
python3 verify.py
```


See [priority and source audit](PRIORITY.md) for provisional novelty and source-version details.
