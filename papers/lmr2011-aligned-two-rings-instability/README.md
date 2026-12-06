# LMR 2011 aligned two-ring instability

**Author:** Ximing Wang.

**Release:** lmr2011-aligned-two-rings-instability-v0.1.0 — provisional research snapshot  
**Mathematical priority:** 🟡 First located proof candidate; provisional  
**Lean priority:** 🟡 First located partial formalization; not end-to-end

This directory archives the supplied manuscript and verification package for the aligned two-ring point-vortex stability problem on the sphere.

## Target and prior work

Frédéric Laurent-Polz, James Montaldi, and Mark Roberts, “Point vortices on the sphere: Stability of symmetric relative equilibria,” *Journal of Geometric Mechanics* 3(4) (2011), 439–486. [DOI: 10.3934/jgm.2011.3.439](https://doi.org/10.3934/jgm.2011.3.439) · [arXiv:math/0402430](https://arxiv.org/abs/math/0402430).

Section 7 studies aligned two-ring configurations C_nv(2R). The original article reports numerical evidence that same-sign rings are unstable and that all aligned two-ring equilibria appear unstable for n ≥ 7. It does not formally number these statements “Conjecture 7(a)” and “Conjecture 7(b)”; those labels are used by the supplied manuscript.

## Results claimed in the supplied manuscript

For stereographic radii 0 < r₁ < r₂ and vorticity ratio κ ≠ 0, the manuscript claims:

1. **Same-sign case:** for every n ≥ 2 and κ > 0, the axisymmetric mode has a positive real eigenvalue.
2. **Opposite-sign case:** for every n ≥ 7 and κ < 0, the highest Fourier mode cannot have four real spectral parameters, giving a strictly unstable eigenvalue.
3. Combining the two cases resolves the two numerical expectations from LMR §7 for all n ≥ 7.

The proof strategy is a positivity argument for the mode-zero Hessian in the same-sign case, and exact quartic coefficient inequalities for the highest mode in the opposite-sign case. The odd-n argument uses a split at S=(r₁/r₂)^n=1/6, rational Bernstein-certified boxes, and north–south reflection.

## Priority review (2026-12-04)

Searches of the publisher record, arXiv, general scholarly web results, and public GitHub code search found the 2011 source paper but no later complete analytic proof of these two Section 7 instability statements and no earlier public Lean project matching this package. The result is therefore recorded as a **provisional first located proof candidate**, not as a certified global priority claim.

Relevant primary sources:

- [Original LMR article at AIMS](https://www.aimsciences.org/article/doi/10.3934/jgm.2011.3.439)
- [Original arXiv record](https://arxiv.org/abs/math/0402430)
- [Manchester research record](https://research.manchester.ac.uk/en/publications/point-vortices-on-the-sphere-stability-of-symmetric-relative-equi/)

## Mathematical scope audit

The manuscript states the stereographic mode coefficients and proves the resulting inequalities, but the derivation identifying every stated 2×2/4×4 mode block with the derivative of the full 4n-dimensional rotating-frame point-vortex ODE is not supplied in a complete symbolic form. The Python script checks the characteristic-polynomial correspondence by finite differences at four relative-equilibrium samples (n=7,8,9,10); this is useful independent numerical evidence, not an all-n proof of that identification.

Accordingly, the mathematical result is retained as **provisional** pending a complete written derivation of the physical linearization and independent mathematical review.

## Lean scope audit

The supplied package reports a pure Lean 4.36.0 project with 16 source files, 9,944 lines, 316 theorems, zero sorry, zero native_decide, and no custom axioms. The package README reports that all 34 build jobs pass; the repository CI added here reruns lake build and audits the primary declarations.

The current Lean project proves substantial algebraic content: stereographic identities, pairwise velocity identities, the characteristic-polynomial identity for a parameterized matrix, and the inequalities ruling out all-real quartic roots. However, the main theorem in MainTheorems.lean is stated in terms of those parameterized mode formulas. The project does not prove the full 2n-vortex ODE's rotating-frame derivative, the C_n-Fourier block decomposition, or the equality of the physical Jacobian blocks with the parameterized matrices. The four-case Python finite-difference check does not replace that missing formal bridge.

Thus the Lean build is treated as **passing**, in accordance with the supplied build report, while the Lean formalization's coverage of the physical instability theorem remains **partial**. Lean priority is recorded as 🟡.

## Reproduction

~~~bash
unzip original.zip -d extracted
cd extracted/lean_lmr2011
lake build
cd ..
python3 verify.py
~~~

The Python verification uses only the standard library. Its current five suites pass in the review environment.
