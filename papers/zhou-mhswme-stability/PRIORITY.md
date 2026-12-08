# Priority and scope audit — Round 42

Author: Ximing Wang (AI-assisted research); original supplied manuscript preserved unchanged.

## Mathematical priority: 🟡 provisional first (scoped)

- [Zhou, Huang, Christlieb, arXiv:2506.14785v3 (2026-09-02)](https://arxiv.org/html/2506.14785v3), §3.2, (36), (62)–(65), Corollary 2: effective mean-velocity wall traction and saturation at 3ν; no sharp weighted dissipation threshold or frozen all-wavevector spectral proof located.
- [Huang, Köllermeier, Yong (2022)](https://doi.org/10.1002/mma.8180), [preprint](https://arxiv.org/abs/2011.08571): earlier equilibrium classification and structural stability for traditional one-horizontal-dimensional models with different friction terms. Credit this prior method; generic water-at-rest stability is not novel.
- Bauerle et al. (2025), cited in the original paper's reference [5]: see also source paper reference [5] for 2D hyperbolicity; the direct 2D HSWME principal part is weakly hyperbolic at generic nonzero first moments, not globally strongly hyperbolic.
- Search terms: MHSWME stability Yong; effective wall closure no-slip shallow water moment equilibrium; MhswmeStability; [GitHub code search](https://github.com/search?q=MhswmeStability&type=code). No earlier equivalent model-specific theorem or Lean package identified in the searches on 2026-12-09 (Asia/Shanghai).

## Corrections to the supplied PDF

The source is written for conserved variables U=(h,hu,hv,hα,hβ); at rest the physical source Jacobian equals the supplied frozen algebraic source matrix divided by h0. The positive scalar 1/h0 leaves the dissipativity, equality kernel, sharp threshold for the weighted quadratic form, and spectral sign unchanged. For perturbations use conserved coordinates consistently. The supplied PDF's equality for -z^T S Q0 z needs this factor. The paper's claim of global hyperbolicity must be read as the weak/strong classification in original Corollary 2, not global strong hyperbolicity. Standard nonlinear Yong structural stability requires an appropriate symmetrizer in the state domain/neighborhood and source rank decomposition; only the frozen equilibrium symmetrizer and dissipativity are established here. Source rank decomposition at rest follows from the positive-definite dissipative velocity/moment block and zero mass row/column. No claim of nonlinear PDE stability or well-posedness. The 12ν and 16ν thresholds are sharp for the chosen S0 weighted dissipation, not necessarily spectral instability beyond the threshold; the physical wall coefficient never reaches these thresholds.

## Lean priority: 🟡 provisional first

Supplied README/PDF report Lean 4.36.0, 11 files, 3529 lines, 184 theorems, build 24/24, 0 sorry and only standard core axioms. Accepted per user's instruction, not independently compiled here. Inspected MainTheorems, System, OrdField and Theorem3Stability: abstract ordered field, explicit finite-dimensional frozen operators, real/imaginary split eigenpair; physical source factor and nonlinear model-to-frozen bridge are external. CI unpacks the original ZIP and builds it; release is a scoped prerelease, not a certification of worldwide priority or nonlinear stability.
