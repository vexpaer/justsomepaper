# HKY no-slip bottom-at-rest instability v1.0.0

All-order analytic resolution of the general-N no-slip bottom-at-rest instability problem in Huang–Koellermeier–Yong (2022), with a pure Lean 4.36.0 formalization and independent Python checks.

- Exact HSWME and β-HSWME Froude dichotomy for α₁=0.
- Exact SWLME instability criterion for arbitrary bottom-at-rest equilibria.
- Exact quadratic SWLME interval 5/17 < Fr² < 5/2.
- Simultaneous instability of all three models for 1 < Fr² < 5/2, all N≥2.
- Complete Lean, LaTeX and Python source bundle preserved in original.zip.

Mathematical and Lean priority are provisional. The Lean development is generic over a custom complete-ordered-field interface and does not include a concrete Lean Real instance.
