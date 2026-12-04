# Priority — Mozafari-Nia–Iradmusa Conjecture 4.4

Assessment date: 2026-12-04.

## Mathematical proof — 🟡 provisional first public proof

The 2023 source is M. Mozafari-Nia and M. N. Iradmusa, *On incidence coloring of graph fractional powers*, Opuscula Mathematica 43(1) (2023), 109–123 ([publisher](https://www.opuscula.agh.edu.pl/om-vol43iss1art7), [DOI](https://doi.org/10.7494/OpMath.2023.43.1.109), [PDF](https://opuscula.agh.edu.pl/vol43/1/art/opuscula_math_4307.pdf)). Theorem 1.7 gives the upper bound $m\Delta+2$ for connected graphs; p. 121 states $\chi_i(G^{m/(2m)})=m\Delta(G)+1$ as Conjecture 4.4.

Searches on 2026-12-04 covered the exact title, both authors, "Conjecture 4.4", the formula $m\Delta+1$, incidence-coloring terminology and later work on fractional graph powers. No equivalent published proof was located.

Adjacent results excluded:
- Anastos, Boyadzhiyska, Rathke and Rué, *On the chromatic number of powers of subdivisions of graphs* (Discrete Applied Mathematics 360, 2025; [DOI](https://doi.org/10.1016/j.dam.2024.10.002)), studies ordinary vertex chromatic number, not incidence chromatic number.
- The Graph-Theory-LLM-Proofs OpenProblemGarden task concerns vertex coloring and the conjecture $\chi(G^{m/n})=\omega(G^{m/n})$ for $n>m$, not incidence coloring: [repository entry](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/tree/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_opg/vertex_coloring_of_graph_fractional_powers).

The new proof gives the exact result for $m\geq2$. The $m=1$ case follows from Theorem 1.5 of the 2023 paper.

## Lean formalization — 🟡 provisional first public formalization

Public GitHub code searches on 2026-12-04 covered "FractionalPowerIncidence", "conjecture_4_4_proved", "fracAdj_iff_walkLe", "Iradmusa", "Mozafari-Nia", "fractional power incidence coloring" and "mDelta+1". No equivalent public Lean formalization was located. The repository had no existing matching paper or formalization directory.

The Lean source formalizes the complete new $m\geq2$ theorem, not the prior $m=1$ case. The supplied README reports a complete Lean 4.36.0 build, zero sorry and only standard Lean axioms.

## Decision

- Proof priority: 🟡 provisional first public proof.
- Lean priority: 🟡 provisional first public formalization for $m\geq2$.
- Destination: papers/mozafari-nia-iradmusa-conjecture-4-4/, because the mathematical proof is provisionally first.
- Searches cannot exclude unpublished, unindexed or private work; the result is not peer-reviewed.

Original Drive folder: https://drive.google.com/drive/folders/121_jauGoT-Zjx4lKoDLhvDQxD25oPaM8
