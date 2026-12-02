# Vetrík circulant metric dimension — Lean 4 formalization

**Mathematical priority: not first. Lean priority: provisional candidate.**

For k ≥ 6 and n ≥ 2k+1, the metric dimension of the kth power of the n-cycle is at least ⌈2k/3⌉+2. The 2023 conjecture was already proved by Martin Knor, Riste Škrekovski and Tomáš Vetrík, *Sharp lower bounds on the metric dimension of circulant graphs*, Communications in Combinatorics and Optimization 10(1) (2025), 79–98, DOI [10.22049/cco.2023.28792.1725](https://doi.org/10.22049/cco.2023.28792.1725). Original conjecture: [10.1016/j.jksus.2023.102834](https://doi.org/10.1016/j.jksus.2023.102834).

No earlier equivalent Lean formalization was identified in searches for vetrik_conjecture_1, CirculantMetricDim and circulant metric dimension in literature and GitHub on 2026-12-03. This is provisional, not certified worldwide priority.

## Verification

Gemini reported Lean 4.36.0, 12/12 jobs, no sorry, native_decide or Mathlib, and standard axioms only. The original ZIP passed CRC checks; the Python verification script passed locally. CI replay is separate. Source files were extracted from the ZIP; its original manuscript and README are historical materials, and the corrected attribution above supersedes their novelty claims.

Run `lake build` and `python3 verify.py`. Main declarations: `CirculantMetricDim.vetrik_conjecture_1` and `CirculantMetricDim.vetrik_conjecture_1_ceil`. [CI](https://github.com/vexpaer/justsomepaper/actions/workflows/vetrik-circulant-metric-dimension-lean.yml) · [CI-gated release](https://github.com/vexpaer/justsomepaper/releases/tag/vetrik-circulant-metric-dimension-v1.0.0).

[Original archive](CirculantMetricDim_Lean4_v4.36.0.zip).
