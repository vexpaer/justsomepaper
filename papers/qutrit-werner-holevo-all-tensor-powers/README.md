# Exact tensor powers of the qutrit determinant and the Werner–Holevo output operator norm

**Author:** Ximing Wang, with AI assistance.

For every copy count \(n\), the injective norm of the unnormalized qutrit determinant after grouping the three parties is \((2/\sqrt3)^{\lfloor n/2\rfloor}\). For the qutrit Werner–Holevo channel, the maximum output operator norm is \(3^{-m}\) on \(2m\) copies and \(3^{-m}/2\) on \(2m+1\). The optimization is unrestricted within each grouped party.

An exact SU(3) moment calculation controls near-separable site marginals. Symmetric extendibility produces such marginals asymptotically, and supermultiplicativity then yields every finite-copy value. The separable regularized relative entropy of the two-qutrit antisymmetric state and the regularized minimum output Rényi-infinity entropy are both \(\tfrac12\log_2 3\). This is distinct from Werner-state distillability and the rank-three amplification theorem.

- [Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Priority and prior work](PRIORITY.md) · [Internal O.W.L. assessment](RATING.md)
- Run **python verify.py** with Python 3 and SymPy 1.14.0 to replay the finite Casimir and normalization calculations.
- Run `cd lean && lake clean && lake build && lake env lean Audit.lean` under Lean 4.33.1 (see [lean/README.md](lean/README.md)) for the pure Lean 4 formalization (190 theorems, 0 sorry, standard axioms only) covering the Section 1 Schmidt parity bound (`(6 b₁b₂b₃)² ≤ 4/3`), Section 2 equivariant contraction `M(det) = (2/3)I` & `M(det'(U)[HU]) = H`, Section 3 variance gate (`v ≤ 1/4 ⟹ R² ≤ 1`), exact SU(3) Gell-Mann Casimir & `Sym²(su(3))` minimal polynomial `(K₃₆ - 3/4 I)(K₃₆ + 1/2 I) = (3/2)P` yielding `wᵀ F w ≤ (3/4)‖w‖²`, algebraic sharp third moment `128 C(s)² ≤ 1`, Section 4 Archimedean supermultiplicativity upgrade, and Theorem 1 / Section 5 channel norms & Levi-Civita isometry. Analytic/topological steps (Banach's theorem, Haar integration/Schur orthogonality, SVD reduction, compactness/de Finetti Lemma 4, twirling) remain in `paper.tex`.
