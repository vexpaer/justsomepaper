# Bock et al. (2023): Disproof of the majority 3-edge-coloring conjecture

Recovered on 2026-12-07 from the original 2026-12-04 archive after the prior upload failure. Mathematical and Lean priority are provisional and separate (see [PRIORITY.md](PRIORITY.md)).

## Artifacts

- [Original ZIP](Bock2023_Majority_Edge_Coloring_Disproof.zip) — all 13 original files, including Lean source, original README, PDF, LaTeX and Python verifier.
- [Original manuscript](manuscript.pdf).
- [Scope audit](SCOPE_AUDIT.md).

## Main results

The 5-wheel W5 requires four majority edge colors while every subcubic subgraph is properly 3-edge-colorable; this refutes the Bock et al. conjecture and Kalinowski–Pilśniak–Stawiski Conjecture 17. The package gives a parity obstruction for degree sequence (5,3,...,3), an infinite connected family and the wheel classification (majority 3-colorable iff m ≠ 5).

Source: Bock et al., [EJC 30(1), #P1.42](https://doi.org/10.37236/11291); Kalinowski et al., [arXiv:2312.00922](https://arxiv.org/abs/2312.00922).

## Reproduction

```sh
unzip Bock2023_Majority_Edge_Coloring_Disproof.zip -d original
cd original
lake clean && lake build
python3 verify.py
```

Original report: Lean 4.36.0, 16/16 jobs, zero sorry, core axioms only. Independent Python verification actually rerun 2026-12-07: four suites passed. CI rebuild and release are gated by the workflow; do not infer CI success from the supplied report. The original ZIP and PDF are byte-identical to their Drive copies.
