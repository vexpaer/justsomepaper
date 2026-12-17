# Round 69 — Alternating-sign point-vortex equilibria on a cylinder

**Status:** provisional mathematical first-publication candidate; provisional first Lean formalization. This directory preserves the supplied December 2026 manuscript and its proof artifacts.

## Scope

- Theorem 1: an exact four-vortex nonexistence identity for \(\Gamma=(1,-a,1,-(1-a))\), \(a\ne 1/2\), plus a triple-collision discriminant dichotomy.
- Theorem 2: the symmetric four-vortex classification for \(\Gamma=(1,-a,1,-a)\).
- Theorem 3: a closed-form non-regular reflection-symmetric six-vortex branch.
- Theorem 4: the raw two-dimensional Hamiltonian Hessian reduction and explicit instability eigenmodes for the four-vortex square and six-vortex hexagon.

## Prior-art audit

### Theorem 2 is not mathematically first

Safonova, Demina & Kudryashov (2018), *Stationary Configurations of Point Vortices on a Cylinder*, DOI [10.1134/S1560354718050064](https://doi.org/10.1134/S1560354718050064), state that they construct all stationary configurations with fewer than five vortices for systems with two circulation values \(\Gamma_1\) and \(\Gamma_2=-\mu\Gamma_1\). This includes the symmetric four-vortex family \((1,-a,1,-a)\). Theorem 2 is therefore retained as an exact reconstruction/classification, not claimed as a new mathematical result.

### Theorems 1 and 3 are provisional firsts

- Theorem 1 treats a three-level circulation pattern, outside the two-circulation scope of the 2018 paper. Its identity rules out an ordered horizontal-circle equilibrium for \(0<a<1\), \(a\ne 1/2\).
- Theorem 3 gives a six-vortex non-regular branch. The cited 2018 classification is restricted to fewer than five vortices; no matching closed-form six-vortex branch was located in the literature or GitHub searches performed for this audit.

### Two manuscript claims require explicit reconciliation

1. Montaldi, Soulière & Tokieda (2003), *Vortex Dynamics on a Cylinder*, DOI [10.1137/S1111111102415569](https://doi.org/10.1137/S1111111102415569), §3, p. 6, broadly state that alternating-sign vortices placed on one horizontal circle also admit an equilibrium, while uniqueness is open. Theorem 1 appears to contradict that broad statement for the family above. The supplied manuscript should explicitly discuss this conflict and determine whether the 2003 statement was intended to have additional hypotheses.
2. The supplied abstract claims exponential instability for all same-sign circles with \(N\ge2\). The theorem and Lean files prove positive diagonal entries of \(G\) for general \(N\), but give an explicit exponential eigenmode only for \(N=2\). The general-\(N\) instability claim is therefore not established by the current formalization and should be narrowed or separately proved before external submission.

## Lean verification

- Lean toolchain: leanprover/lean4:v4.36.0.
- The supplied project is Init-only, with 9 Lean files, 4,501 lines, and 99 theorem/lemma declarations.
- The supplied manuscript reports lake build: 20/20 jobs, 0 warnings; source inspection found no sorry, admit, or user-declared axiom.
- The GitHub Actions workflow builds the project, prints the declared axiom dependencies, and runs the independent SymPy verifier. CI is the reproducible repository-side check.

## Files

- paper.pdf — supplied manuscript PDF.
- paper.tex — supplied LaTeX source.
- verify.py — independent SymPy/exact-rational checks.
- lean/CylinderVortex_Lean4_36_0.zip — supplied Lean 4.36.0 project.

**Priority labels:** mathematical proof — 🟡 provisional first (Theorem 2 excluded); Lean formalization — 🟡 provisional first.
