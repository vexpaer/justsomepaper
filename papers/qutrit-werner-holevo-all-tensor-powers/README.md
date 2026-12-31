# Exact tensor powers of the qutrit determinant and the Werner–Holevo output operator norm

**Author:** Ximing Wang, with AI assistance.

For every copy count \(n\), the injective norm of the unnormalized qutrit determinant after grouping the three parties is \((2/\sqrt3)^{\lfloor n/2\rfloor}\). For the qutrit Werner–Holevo channel, the maximum output operator norm is \(3^{-m}\) on \(2m\) copies and \(3^{-m}/2\) on \(2m+1\). The optimization is unrestricted within each grouped party.

An exact SU(3) moment calculation controls near-separable site marginals. Symmetric extendibility produces such marginals asymptotically, and supermultiplicativity then yields every finite-copy value. The separable regularized relative entropy of the two-qutrit antisymmetric state and the regularized minimum output Rényi-infinity entropy are both \(\tfrac12\log_2 3\). This is distinct from Werner-state distillability and the rank-three amplification theorem.

- [Original release PDF (pre-revision)](paper.pdf) · [LaTeX source](paper.tex) · [Priority and prior work](PRIORITY.md) · [Internal O.W.L. assessment](RATING.md)
- Run **python verify.py** with Python 3 and SymPy 1.14.0 to replay the finite Casimir and normalization calculations.
- Run `cd lean && python3 audit_all.py` under Lean 4.36.0 + Mathlib (see [lean/README.md](lean/README.md), [lean/lake_build.log](lean/lake_build.log), and [Lean CI](../../.github/workflows/qutrit-werner-holevo-all-tensor-powers-lean.yml)) for the **unconditional, full-paper end-to-end Lean 4 formalization** (49 libraries, 50 `Audit*.lean` files, 635 unique audited theorems, 0 errors, 0 code/linter warnings, 0 `sorry`, strictly standard axioms `[propext, Classical.choice, Quot.sound]`, verified by [CI 52310811965](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965), [artifact 18060950279](https://github.com/vexpaer/justsomepaper/actions/runs/52310811965/artifacts/18060950279); prior main-norm CI [52106686939](https://github.com/vexpaer/justsomepaper/actions/runs/52106686939)). `QutritFull.lean` unconditionally proves `actual_calibration_gate`, `qutrit_determinant_all_tensor_powers`, and `qutrit_werner_holevo_all_tensor_powers` directly for the unrestricted complex tensor and mixed-input Werner–Holevo channel $\Phi_{\mathrm{WH}}^{\otimes n}$, and `QutritEntropy*.lean` (`QutritEntropy`, `QutritEntropyTensor`, `QutritEntropyEquiv`, `QutritEntropyMatrix`) unconditionally proves the finite 48-element twirl, tensorized separable-cone invariance, Choi contraction equivalence, matrix-level `IsLeast` relative-entropy values (`e9_matrixRelEntropy_isLeast`, `e9_matrixRelEntropy_even`, `e9_matrixRelEntropy_odd`), and the regularized limit (`e9_matrixRelEntropy_limit`).

**Publication revision (2026-12-11) & full Lean upgrade (2026-12-28):** the LaTeX source contains expanded introduction, exact general calibration contraction, third-moment derivations, symmetric-extension and relative-entropy arguments, references, and AI/verification disclosures. The checked-in PDF is the previous release; the manuscript CI builds the revised PDF as an artifact. The earlier Lean 4.33.1 algebraic/conditional formalization has been superseded by the unconditional full-paper end-to-end Lean 4.36.0 + Mathlib formalization in `lean/` (`QutritFull.lean` + `QutritEntropy*.lean`, PR #17 & PR #18). See [publication audit](PUBLICATION_AUDIT.md) and [finite entropy bridge](LEAN-ENTROPY-BRIDGE.md). Independent specialist review remains pending.

## December 31: flat optimizer rigidity (new, not Lean-formalized)

[Supplement PDF](flat-optimizer-rigidity/paper.pdf) · [Scope and reproduction](flat-optimizer-rigidity/README.md). The all-copy norm argument can be simplified by the exact trace-cubic identity, without the sharp adjoint moment/Casimir step. In every even diagonal optimizer each pair marginal is either I₉/9 or has largest eigenvalue strictly > 1/2 (NPT/distillable, trace-norm PPT separation > 1/6). The graph of nontrivial pairs has degree at most 5,695; maximally mixed pairs give an exact isometric restriction. 2,491 exact checks. No complete optimizer classification or higher-dimensional claim. The original parent Lean verification and historical releases remain unchanged; this supplement has no new Lean verification.

## December 31: complete Bell-pair rigidity (new, not Lean-formalized)

[Supplement PDF](complete-bell-pair-rigidity/paper.pdf) · [Audit](complete-bell-pair-rigidity/AUDIT.md). Complete equality-case theory: every even diagonal optimizer is a product of maximally entangled qutrit pairs over a perfect matching, and every odd maximizing unit triple is one local orthonormal basis times a fixed Bell-pair product. Uniform calibration gap plus optimal encoding composition and adjoint contraction prove each pair pure Bell or I9/9; connected matching and determinant-preserver induction exclude the all-mixed case. 158,642 exact checks/term evaluations. The preceding supplement alone does not classify even non-diagonal maximizing triples; that scope is addressed below. No dimensions above three. No new Lean. This supersedes the earlier bounded-degree optimizer result. Parent O/92 provisional.

## December 31: all channel optimizers and optimal separable face (new, not Lean-formalized)

[Supplement PDF](all-input-equality-separable-face/paper.pdf) · [Audit](all-input-equality-separable-face/AUDIT.md). All unrestricted even maximizing triples are collinear Bell-pair products by Carando–Rodríguez Theorem 1.1 and prior diagonal rigidity. All maximizing mixed channel inputs are pure Bell products for even lengths, and Bell products times a rank-at-most-two local density for odd lengths. Exact output spectra and top eigenspaces; all maximizing separable states form the explicit product-vector convex hull; relative-entropy minimizers satisfy omega P=(q_n/3^n)P. Independently twirled nearest separable states have exactly the labeled matching vertices (one unpaired site for odd lengths). 36,872 exact checks. Consequences of the parent norm and preceding rigidity plus established results; no new norm, Lean or higher-dimensional claim. O/92 provisional retained.

## December 31: exact affine geometry of the twirled face (new, not Lean-formalized)

[Supplement PDF](twirled-face-affine-geometry/paper.pdf) · [Audit](twirled-face-affine-geometry/AUDIT.md). Complete affine hull of the independently twirled optimal separable face: dimensions binom(2m,m)/2−1 and binom(2m+1,m)−1; explicit odd-to-next-even affine isomorphism transports the full face lattice. Low marginals project exactly onto the classical perfect-matching polytope, with sharp reconstruction threshold (even n≤6, odd n≤5) and exact higher-order fiber dimensions. Explicit distinct optimal mixtures at n=8 and n=7 have identical one-/two-site marginals. 8,856 exact checks; standard orthogonal FFT and Edmonds credited. Parent O/92 retained, no new Lean or norm claim.



## January 1: exact higher-order marginal reconstruction (new, not Lean-formalized)

[Supplement PDF](higher-order-marginal-reconstruction/paper.pdf) · [Audit](higher-order-marginal-reconstruction/AUDIT.md). Exact rank of all t-site-and-lower moments: for n=2m, sum of binom(n,j)−binom(n,j−1) over even j≤min(t,m); for n=2m+1, binom(n,min(t,m)). Subtract one for affine image dimension. Sharp full reconstruction thresholds 2 floor(m/2) and m; exact relative-interior fibers and explicit indistinguishable convex mixtures at every subthreshold order. Self-contained subset-module decomposition and switch witnesses, 35 exact modular ranks and 1,493,358 exact integer moment identities. Prior equality face and classical subset modules credited; not a new norm theorem, no untwirled claim, no new Lean. Parent O/92 retained.

## January 1: uniform local optimizer stability (new, not Lean-formalized)

[Supplement PDF](uniform-local-optimizer-stability/paper.pdf) · [Audit](uniform-local-optimizer-stability/AUDIT.md). Uniform local quantitative optimizer stability: exact diagonal and maximum-output normal Hessian spectra for every even copy count, pure-output ratio ≤(1−δ/4)^2 at δ≤1/256, arbitrary mixed-input deficit between δ/3 and δ at δ≤1/1024 (lower coefficient 127/256 at δ≤1/4096), local unrestricted triple/odd reference-encoding estimates and exact matching separation. 8,402 exact eigenspace and contraction comparisons, 23 rational endpoints and 1,069 matching overlaps. No copy-uniform global neighborhood entry, new norm, Lean or expert review. Provisional O/92 retained.

## Zenodo archive

- Version 1.0.0: [10.5281/zenodo.25125987](https://doi.org/10.5281/zenodo.25125987) — Mathematical manuscript and exact replay (the later Lean release is separate).
- Concept DOI: [10.5281/zenodo.25125986](https://doi.org/10.5281/zenodo.25125986).
- Author: Ximing Wang.
