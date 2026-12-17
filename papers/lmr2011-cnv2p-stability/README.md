# LMR 2011 §9 — Ring with two polar vortices: C_nv(R,2p)

**Author:** Ximing Wang  
**Release:** lmr2011-cnv2p-stability-v0.1.0 — provisional research snapshot  
**Mathematical priority:** 🟡 provisional first located analytic resolution candidate  
**Lean priority:** 🟡 provisional first located formalization of the algebraic certificates and kite KAM calculations

## Target and prior work

F. Laurent-Polz, J. Montaldi, and M. Roberts, “Point vortices on the sphere: stability of symmetric relative equilibria,” *Journal of Geometric Mechanics* 3(4) (2011), 439–486. [DOI: 10.3934/jgm.2011.3.439](https://doi.org/10.3934/jgm.2011.3.439) · [arXiv:math/0402430](https://arxiv.org/abs/math/0402430).

Section 9 gives analytic criteria for modes ℓ≥2, but explicitly leaves the coupled ℓ=1 mode to numerical investigation. For n=2,3 this is the only mode. The kite discussion says that KAM non-degeneracy conditions were not checked. The original article's numerical discussion says configurations with both polar circulations positive appear unstable; the exact example below is a counterexample to that numerical observation, not to a proved theorem.

## Results in the supplied v3 manuscript

1. **General ℓ=1 reduction, n≥3:** exact 6-dimensional symplectic-slice representation, cubic spectral polynomial, determinant factorizations involving explicit Q, and a separate μ=0 reduction.
2. **Analytic regimes:** cubic positivity criterion, equatorial degeneracy loci, large-circulation asymptotic elliptic regimes, and a positive-definite Hessian certificate on the ℓ=1 slice.
3. **Kite n=2:** exact 4-dimensional reduction and positive-circulation example (c,κN,κS)=(1/2,1,71), tr(M2)=469/9, det(M2)=5804/9, Δ=11017/81>0. The squared frequencies are (469±√11017)/18, both positive.
4. **Nonlinear kite stability:** at (κN,κS,c)=(-5,1,0), a two-step Darboux calculation, fourth-order Birkhoff coefficients, and a nonzero Arnold–Moser isoenergetic twist.

## Scope and audit qualifications

- Theorem 2(e) proves positive definiteness on the **ℓ=1 slice**. The abstract's unqualified “nonlinear Lyapunov stability” phrase is narrowed accordingly here; the displayed proof does not establish positivity of every ℓ≥2 block for the full system. No full-space Lyapunov-stability claim is made in this entry.
- The Arnold–Moser theorem is invoked as a classical result; Lean checks the polynomial/symplectic certificates and nonzero twist, not the general KAM theorem.
- The supplied archive reports Lean 4.36.0, 10 files, 3,576 lines, 105 theorems/lemmas, and a 22/22 build. Its ZIP omitted a Lake manifest, so this repository adds a minimal manifest and reproducible CI. The first CI run is the authoritative repository build check.
- The supplied SymPy script reports 4/4 checks. It is retained separately and is not part of the Lean CI job.

## Priority review

The LMR article is the direct prior source and explicitly leaves ℓ=1 to numerical study. Literature and public GitHub searches did not locate a later proof of the same general reduction, the exact positive-circulation kite counterexample, or a matching Lean development. Priority remains **provisional** pending independent mathematical review and broader searches.

Related work: [LMR 2011 aligned two-ring instability (Section 7)](../lmr2011-aligned-two-rings-instability/), a different configuration and problem.

## Reproduction

The Lean archive is lean/round66_cnv2p_v3.zip. CI extracts its sources, supplies the Lake manifest, runs lake build, and prints axiom reports for principal declarations. The SymPy script is verify_cnv2p.py; the original manuscript and PDF are paper.tex and paper.pdf.
