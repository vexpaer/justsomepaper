# Volkmann's weak signed Roman 3-domination conjecture

**Author:** Ximing Wang.

**Priority: provisional first mathematical proof of the weak signed bound; provisional first Lean formalization.**

For every finite tree T of order n ≥ 2, every weak signed Roman 3-dominating function f satisfies 5·weight(f) ≥ 4n+7. The nine-state rooted-tree potential proves the universal bound. The extremal family has n = 5t+2 and weight 4t+3.

## Prior work and scope

- Volkmann (2021), [Weak signed Roman k-domination in graphs](https://doi.org/10.22049/cco.2020.26734.1137), proved the weaker (3n+6)/4 bound and conjectured the stronger weak signed bound.
- Chellali et al., [Varieties of Roman domination IV](https://doi.org/10.1080/09728600.2025.2598772), §2.2.3, Theorem 2.13 and following text (online 2025-12-31), explicitly restates that conjecture. Searches of indexed literature and GitHub found no prior proof of the weak signed bound or matching Lean formalization as of 2026-12-02; priority is provisional.
- [Varieties of Roman domination II](https://doi.org/10.1016/j.akcej.2019.12.001), §3.2, Theorem 3.26 and following discussion, already records the ordinary signed Roman bound (4n+7)/5 and infinitely many sharp examples of order 5p+2. Do not claim first discovery of the ordinary signed bound or infinite sharpness for ordinary signed domination. The new mathematical result is the universal weak signed lower bound, which also proves weak signed sharpness on the displayed family. The original manuscript and ZIP are preserved verbatim; the prior-work attribution here supersedes any broader novelty wording in them.

## Artifacts

- [PDF](manuscript.pdf), [TeX](manuscript.tex), [Python](verify.py), [original ZIP](Volkmann_WSR3_Trees_Round15.zip)
- `lean_project/`: original Lean 4.36.0 source; no Mathlib dependency. Gemini reports successful compilation, no sorry and only standard axioms. Source review confirms the graph-level theorem and extremal family statements; independent CI replay is pending.

```sh
cd lean_project
lake build
lake env lean VolkmannWSR3Trees.lean
```
