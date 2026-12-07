# Exact tensor powers of the qutrit determinant and the Werner–Holevo output operator norm

**Author:** Ximing Wang, with AI assistance.

For every copy count \(n\), the injective norm of the unnormalized qutrit determinant after grouping the three parties is \((2/\sqrt3)^{\lfloor n/2\rfloor}\). For the qutrit Werner–Holevo channel, the maximum output operator norm is \(3^{-m}\) on \(2m\) copies and \(3^{-m}/2\) on \(2m+1\). The optimization is unrestricted within each grouped party.

An exact SU(3) moment calculation controls near-separable site marginals. Symmetric extendibility produces such marginals asymptotically, and supermultiplicativity then yields every finite-copy value. The separable regularized relative entropy of the two-qutrit antisymmetric state and the regularized minimum output Rényi-infinity entropy are both \(\tfrac12\log_2 3\). This is distinct from Werner-state distillability and the rank-three amplification theorem.

- [Paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Priority and prior work](PRIORITY.md) · [Internal O.W.L. assessment](RATING.md)
- Run **python verify.py** with Python 3 and SymPy 1.14.0 to replay the finite Casimir and normalization calculations.
- [Scoped Lean development](lean/QutritCore.lean) · [Axiom audit](lean/Audit.lean) · [CI-verified 32-theorem checkpoint](https://github.com/vexpaer/justsomepaper/actions/runs/47801229552).

### Lean scope

The current development includes exact SU(3) rational-basis commutator, Gram and Casimir certificates, the real quadratic-form spectral bound, a basis-independent polarized quartic trace identity, the centered-SVD scalar inequality, the probability-integral gate under orthogonality and third-moment hypotheses, the quantitative near-separable scalar gate, an abstract compact extension hierarchy argument, the all-copy conditional recurrence, and the arbitrary-copy determinant/Choi kernel. The additional complex-matrix Gram and isometry lemmas on the development branch require CI confirmation.

The full all-copy output-norm theorem is **not yet end-to-end formalized**. Missing bridges include complex tensor injective-norm maximizers and parity, the SU(3) calibration and Haar invariant-tensor moment estimate, the actual quantum symmetric-extension/de Finetti implication and site clustering, and the supremum-level channel bridge. The mathematical v1.0.0 release is unchanged.

