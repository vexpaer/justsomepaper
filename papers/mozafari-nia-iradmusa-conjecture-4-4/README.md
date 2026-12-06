# Mozafari-Nia–Iradmusa Conjecture 4.4 — Fractional-power incidence coloring

[Current manuscript source](manuscript.tex) · [PDF](manuscript.pdf). The original archive is retained unchanged for provenance.

**Author:** Ximing Wang.

**Provisional first complete proof** of the incidence-coloring conjecture in the 2023 paper.

## Theorem

For every finite simple graph $G$ with maximum degree $\Delta(G)\geq3$ and every integer $m\geq2$,

$$
\chi_i(G^{m/(2m)})=\chi_{i,2}(G^{m/(2m)})=m\Delta(G)+1.
$$

The construction gives an explicit $(m\Delta+1,2)$-incidence coloring. The $m=1$ case follows from Theorem 1.5 of Mozafari-Nia and Iradmusa (2023), so the full conjecture is settled for all positive $m$. That $m=1$ case is prior work and is not included in the new Lean theorem.

## Original conjecture

M. Mozafari-Nia and M. N. Iradmusa, *On incidence coloring of graph fractional powers*, **Opuscula Mathematica** 43(1) (2023), 109–123.

- [Publisher page](https://www.opuscula.agh.edu.pl/om-vol43iss1art7)
- [DOI](https://doi.org/10.7494/OpMath.2023.43.1.109)
- [Original PDF](https://opuscula.agh.edu.pl/vol43/1/art/opuscula_math_4307.pdf)

Theorem 1.7 gives the upper bound $m\Delta+2$ for connected graphs; p. 121 states the exact value $m\Delta+1$ as Conjecture 4.4.

## Proof outline

1. Greedy $(\Delta+1)$-vertex coloring for the base palette.
2. König edge-coloring of the bipartite incidence subdivision to obtain asymmetric ports $\pi_u(v)\ne\pi_v(u)$.
3. A fixed-point-swap lemma gives local injections avoiding the neighbor's base color.
4. A closed-form layered palette colors all incidences.
5. Direct verification of the three incidence-conflict conditions and the two-incoming-color bound.
6. A vertex of degree $m\Delta$ gives the matching lower bound.

## Lean and computational verification

The supplied pure Lean 4.36.0 project has zero Mathlib dependencies. Its theorem conjecture_4_4_proved formalizes the complete new result for all finite simple graphs with $\Delta\geq3$ and $m\geq2$.

The supplied README reports 16/16 Lake build jobs, zero warnings and zero sorry. The source has no sorry, admit or custom axiom declarations; Verification.lean contains #print axioms checks. The reported dependencies are the standard Lean axioms propext, Classical.choice and Quot.sound. The $m=1$ case is prior work, not a new Lean theorem.

The independent zero-dependency Python verifier passed all 200 BFS and incidence-coloring checks.

## Priority

Mathematical proof: 🟡 provisional first public proof. Lean: 🟡 provisional first public formalization for $m\geq2$. The 2023 source explicitly leaves Conjecture 4.4 open; public literature and GitHub searches on 2026-12-04 found no equivalent proof or Lean implementation.

The 2025 paper *On the chromatic number of powers of subdivisions of graphs* concerns ordinary vertex chromatic number $\chi$, not incidence chromatic number $\chi_i$. The public Graph-Theory-LLM-Proofs entry for vertex coloring of graph fractional powers concerns $\chi(G^{m/n})=\omega(G^{m/n})$ for $n>m$, a different conjecture.

See [PRIORITY.md](PRIORITY.md) for evidence and limitations. Priority remains provisional pending independent external confirmation and peer review.

## Files

- [Manuscript PDF](manuscript.pdf)
- [Complete Lean 4.36.0 bundle, including LaTeX source and Python verifier](proof-bundle.zip)
- [Lean CI](https://github.com/vexpaer/justsomepaper/actions/workflows/mozafari-nia-iradmusa-conjecture-4-4-lean.yml)
- [Original Drive folder](https://drive.google.com/drive/folders/121_jauGoT-Zjx4lKoDLhvDQxD25oPaM8)
