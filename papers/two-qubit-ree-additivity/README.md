# Exact product additivity of the relative entropy of entanglement for two qubits

**Ximing Wang**, with AI assistance · 2026-12-09

**v1.2, arbitrary mixed products:** The separable-reference relative entropy of entanglement is additive exactly when at most one two-qubit factor lies outside the separable, Bell-diagonal, generalized Horodecki, and maximally correlated classes (up to local unitaries). This covers arbitrary ranks and factors, including singular closest separable states. Two outside-class factors suffice for strictness in PPT and Rains as well. [Read the heterogeneous proof](mixed-products.tex).

The same class-count rule is **not** valid for the Rains bound: an explicit pure–mixed product is additive for SEP and PPT but strictly subadditive for Rains. The new manuscript gives precise reduced PPT and Rains tests for the remaining maximally correlated products.

**v1.1, all ranks:** On identical copies, an entangled two-qubit state is additive exactly when it is locally unitarily Bell diagonal, generalized Horodecki, or maximally correlated. Every other state has strict subadditivity already at two copies, also for PPT and Rains. [Read the new all-rank proof](all-ranks.tex). It includes an explicit rank-three example with a singular closest separable state and an exact positive variational gap.

**v1.0, mixed products:** For any finite product of **full-rank two-qubit states**, the relative entropy of entanglement is additive exactly when at most one factor fails to commute with its closest separable state. The criterion also holds for the PPT and Rains optimizations. Among full-rank entangled two-qubit states, the commuting states are exactly the local-unitary Bell-diagonal and generalized Horodecki families.

This answers the full-rank two-qubit additivity question, not the already-resolved existence of nonadditivity in higher dimensions. In the noncommuting case even two identical copies are strictly subadditive. An explicit rational full-rank state gives a counterexample, and a second explicit family gives a separable two-copy variation with a certified gap.

For algebraic full-rank entangled input, the optimizer has algebraic entries exactly in the commuting case. The optimizer is real analytic but has no semialgebraic graph on any nonempty open subset of the full-rank entangled domain. This rules out algebraic optimizer formulas, not all formulas with logarithms or special functions. The optimizer algebraicity theorem remains full-rank, and does not furnish a general one-copy closed value. For arbitrary-rank heterogeneous products, the iff above is for SEP.

- [Full-rank manuscript](paper.tex) · [All-rank supplement](all-ranks.tex) · [Heterogeneous theorem](mixed-products.tex) · [Priority and scope](PRIORITY.md) · [Provisional O.W.L. assessment](RATING.md)
- Run **python3 verify_example.py** for the original exact rational inequalities; run **python3 verify_mixed_example.py** for the pure-factor PPT/Rains separation.
- Build with **pdflatex -interaction=nonstopmode -halt-on-error paper.tex** and **pdflatex -interaction=nonstopmode -halt-on-error all-ranks.tex** and **pdflatex -interaction=nonstopmode -halt-on-error mixed-products.tex** twice each.
- No Lean formalization. The main theorems are analytic proofs.
