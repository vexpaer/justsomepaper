# PST three-equal-vorticity kite — Hessian block reduction

**Artifact type:** scoped Lean-only formalization.

**Priority:** mathematical result ❌ not first; scoped Lean formalization 🟡 provisional first.

## Novelty audit

- Pérez-Chavela–Santoprete–Tamayo (2015), [arXiv:1407.7151](https://arxiv.org/abs/1407.7151), classify relative-equilibrium counts and bifurcation values for Γ₁=Γ₂=Γ₃=1, Γ₄=m. Their 2020 follow-up, [DOI 10.1007/s12346-020-00350-z](https://doi.org/10.1007/s12346-020-00350-z), studies the same family and its bifurcations.
- The same kite family and parameter curve are already treated in [papers/roberts-kite-four-vortex-stability](../../papers/roberts-kite-four-vortex-stability/). The Round68 polynomial f_num is exactly the negative of the existing curve polynomial F(k,l), and the circulation formula agrees. The new manuscript therefore does not establish a new mathematical stability classification.
- Targeted repository/GitHub searches found no equivalent Lean artifact for this exact 8×8 augmented-Hessian reflection-block decomposition together with the eight local interval certificates. The existing KiteDynamics Lean project formalizes the physical ODE, kite balance/curve, and the C1 physical spectral/normal-form work; it does not contain this exact eight-box package. Lean priority is therefore provisional and limited to the statements below.

## Formalized scope

The supplied Lean 4.36.0 package is Init-only and contains 9 Lean files, 3,399 lines, and 76 theorem/lemma declarations. AxiomAudit probes 37 main declarations.

- Raw force-balance equations and the PST kite-curve polynomial identity.
- Reflection symmetry identities for R8, the augmented Hessian block decomposition, W+/W− orthogonality, and exact determinant/reduced-block identities.
- Exact square/special-point identities and the m=−1 resultant certificate.
- Eight rational interval boxes, each with a sign-change root certificate; local gamma1 positive-definiteness and local gamma2b index-2 hyperbolicity certificates.
- The supplied Python verifier passes all four verification suites in the current environment.

## Scope limits and corrections

- The eight interval certificates are local boxes containing representative roots. They do not prove that the stability signs remain constant along each complete connected sub-arc, nor do they exclude additional degeneracies elsewhere on those arcs. The manuscript's claim of a complete all-eight-arc classification is therefore outside the formalized scope.
- The gamma1 positive-definiteness certificate and gamma2b index-2 certificate are local to their respective boxes. They do not establish those properties on the entire branches.
- Theorem 0 uses the center-of-vorticity coordinate with denominator 3+m, so it needs m≠−3. The M8 inverse/symplectic reduction in Theorem 1 needs m≠0. These exclusions should be explicit in the theorem statements.
- The manuscript's phrase “total vorticity m=−1” is incorrect: at m=−1 the total circulation 3+m equals 2, while the angular impulse L=3(1+m) vanishes. Zero total circulation occurs at m=−3.
- The original PDF and TeX are preserved verbatim under paper/ as submitted historical sources. Their broad global-classification claims are not certified by this Lean package and require correction before being cited as a theorem.

## Reproduction

```bash
unzip -q source/round68_kite_vortex_lean_bundle.zip -d .build
cd .build/KiteVortex
lake build
lake env lean KiteVortex/AxiomAudit.lean
cd ../..
python3 -m pip install sympy==1.14.0 numpy scipy
python3 verify_kite_vortex.py
```

## Preserved source files

- paper/round68_kite_vortex.pdf — original supplied PDF.
- paper/round68_kite_vortex.tex — original supplied TeX.
- source/round68_kite_vortex_lean_bundle.zip — original Lean source bundle.
- verify_kite_vortex.py — original independent numerical/algebraic verifier.

Release v1.0.0 is published by the existing Roberts kite workflow after this package's Lean CI succeeds. It is a Lean-only artifact release and does not claim first mathematical proof or a complete stability classification.

## Published release and CI

- [Lean CI run #49037657113](https://github.com/vexpaer/justsomepaper/actions/runs/49037657113) — successful Lean build, 37-declaration axiom audit, and Python verifier replay.
- [Release v1.0.0](https://github.com/vexpaer/justsomepaper/releases/tag/pst-kite-hessian-local-certificates-v1.0.0) — original PDF, TeX, Lean bundle, verifier, and repository snapshot.
