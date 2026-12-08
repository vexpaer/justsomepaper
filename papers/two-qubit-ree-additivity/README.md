# Exact product additivity of the relative entropy of entanglement for two qubits

**Ximing Wang**, with AI assistance · 2026-12-09

**v1.1, all ranks:** On identical copies, an entangled two-qubit state is additive exactly when it is locally unitarily Bell diagonal, generalized Horodecki, or maximally correlated. Every other state has strict subadditivity already at two copies, also for PPT and Rains. [Read the new all-rank proof](all-ranks.tex). It includes an explicit rank-three example with a singular closest separable state and an exact positive variational gap.

**v1.0, mixed products:** For any finite product of **full-rank two-qubit states**, the relative entropy of entanglement is additive exactly when at most one factor fails to commute with its closest separable state. The criterion also holds for the PPT and Rains optimizations. Among full-rank entangled two-qubit states, the commuting states are exactly the local-unitary Bell-diagonal and generalized Horodecki families.

This answers the full-rank two-qubit additivity question, not the already-resolved existence of nonadditivity in higher dimensions. In the noncommuting case even two identical copies are strictly subadditive. An explicit rational full-rank state gives a counterexample, and a second explicit family gives a separable two-copy variation with a certified gap.

For algebraic full-rank entangled input, the optimizer has algebraic entries exactly in the commuting case. The optimizer is real analytic but has no semialgebraic graph on any nonempty open subset of the full-rank entangled domain. This rules out algebraic optimizer formulas, not all formulas with logarithms or special functions. The optimizer algebraicity theorem remains full-rank, and the heterogeneous iff is not claimed for arbitrary rank-deficient factors.

- [Full-rank manuscript](paper.tex) · [All-rank supplement](all-ranks.tex) · [Priority and scope](PRIORITY.md) · [Provisional O.W.L. assessment](RATING.md)
- Run **python3 verify_example.py** for the exact rational inequalities in the quantitative certificate.
- Build with **pdflatex -interaction=nonstopmode -halt-on-error paper.tex** and **pdflatex -interaction=nonstopmode -halt-on-error all-ranks.tex** twice each.
- No Lean formalization. The main theorems are analytic proofs.
