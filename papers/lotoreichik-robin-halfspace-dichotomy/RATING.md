# O.W.L. Research Rating Assessment (v1.3)

**Project:** `papers/lotoreichik-robin-halfspace-dichotomy`  
**Policy:** `RATING_POLICY.md` v1.3  
**Assessment Date:** 2026-12-12  
**Assessment Status:** Provisional (`O`, Total = `92`)

## Component Scores

| Dimension | Legacy Ref | Score | Justification |
| --- | ---: | ---: | --- |
| Mathematical difficulty | 25 | **21** | Combines self-contained essential-spectrum analysis (Weyl sequences, IMS localization, compact trace), an exact Gauss–Green $(1+\nu_d)$ divergence identity with a distributional tangential-gradient rigidity proof for arbitrary non-graph Lipschitz perturbations in $d \in \{2,3\}$, and volume-preserving boundary flattening + $\psi_0^\perp$ coercivity + $(d-1)$-dimensional Hardy estimates yielding explicit rational coercivity bounds in all $d \ge 4$. |
| Originality | 25 | **25** | Provisional first complete resolution of AIM Open Problem 1.4 (V. Lotoreichik, `http://aimpl.org/shapesurface/1/`), uncovering and proving the sharp dimensional dichotomy at $d = 3$ vs. $d \ge 4$, including the first disproof in all $d \ge 4$ with explicit weak-coupling thresholds and the first unrestricted non-graph Lipschitz existence theorem in $d \in \{2,3\}$. |
| Problem importance | 20 | **18** | Settles a flagship AIM problem in spectral geometry of attractive Robin Laplacians on unbounded domains, directly resolving a spectral question explicitly noted as open in October 2026 scattering-theory work (`arXiv:2610.30575`). |
| Theoretical reach | 15 | **15** | Complete characterization across all dimensions $d \ge 2$, arbitrary non-graph Lipschitz perturbations (overhangs, cavities, obstacles) in $d \in \{2,3\}$, all compactly supported Lipschitz deformations in $d \ge 4$, and proof of a strictly positive critical coupling phase transition $\beta_c(d,f) > 0$ in all $d \ge 4$. |
| History and research attention | 10 | **8** | Posed at the AIM workshop *Shape optimization with surface interactions* (2019), indexed as Difficulty 3 on UnsolvedMath, and explicitly flagged as unresolved in `arXiv:2610.30575` (Oct 2026). |
| Methodological innovation | 5 | **5** | Eliminates all graph and smoothness hypotheses in $d \in \{2,3\}$ via the $(1+\nu_d)$ divergence defect and distributional tangential-gradient argument, and yields explicit rational stability constants in $d \ge 4$ via elementary Hardy + $\psi_0^\perp$ coercivity. |
| **Total** | **100** | **92** | **Grade: O (Outstanding)** |

## Gate Checks
- **E-gate** (`Difficulty >= 17`, `Originality >= 17`, `Importance >= 12`): **PASS** (`21, 25, 18`).
- **O-gate** (`Total >= 90` + resolves an internationally recognized important mathematical problem): **PASS** (provisionally resolves AIM Open Problem 1.4 of V. Lotoreichik in all dimensions $d \ge 2$).
- **Lean formalization**: 未形式化 (not formalized in Lean 4; verified by independent SymPy + axisymmetric $Q_1$ FEM script `verify_lotoreichik_14.py`).
