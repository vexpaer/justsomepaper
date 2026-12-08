import QutritWH.RatBasic
import QutritWH.LeviCivita
import QutritWH.Calibration
import QutritWH.SU3Casimir
import QutritWH.ThirdMoment
import QutritWH.AsymptoticUpgrade

/-!
# Exact Tensor Powers of the Qutrit Determinant and the Werner–Holevo Output Operator Norm

Pure Lean 4.33.1 formalization (zero Mathlib, zero external dependencies, zero `sorry`,
zero `native_decide`) of the algebraic, representation-theoretic, and supermultiplicative core
of `papers/qutrit-werner-holevo-all-tensor-powers/paper.tex` and `verify.py`.

## Module Map
- `QutritWH.RatBasic`: Ordered field typeclass `OrderedField K`, exact rational field `Q`,
  `ofNat`/`ofInt` homomorphisms, finite sums `fsum`, and finite-sum Cauchy–Schwarz.
- `QutritWH.LeviCivita`: Levi-Civita tensor `eps`, Section 5 isometry contraction
  `∑_c ε_{abc} ε_{dec} = δ_{ad} δ_{be} - δ_{ae} δ_{bd}`, 3-variable AM-GM, Section 1 Schmidt
  parity bound `(6 b₁ b₂ b₃)² ≤ 4/3` (sharp at flat weights), and Section 5 channel norm &
  tripartite geometric overlap identities.
- `QutritWH.Calibration`: Section 2 equivariant contraction `M(det) = (2/3) I₉` and
  `M(det'(U)[HU]) = H` for every two-sided trace-free diagonal `H`, Section 3 eq. (2)
  variance gate `R² ≤ 1 + s²(2s - 1)/(1 + 4s²)`, and separable variance bound `v ≤ 1/4`.
- `QutritWH.SU3Casimir`: Exact Gell-Mann basis commutator matrices `A_0..A_7`, adjoint Casimir
  `∑ (1/g_k) A_k² = -6 I₈`, quartic identities `3 D_{ij} + F_{ij} = 1/2`, `∑_j F_{ij} = 3/2`,
  `‖d‖² = 20/3`, `‖f‖² = 12`, symmetric-square operator `K₃₆` minimal polynomial
  `(K₃₆ - 3/4 I)(K₃₆ + 1/2 I) = (3/2) P` with multiplicities `1 + 8 + 27 = 36`, and the
  spectral-free algebraic proof of `wᵀ F w ≤ (3/4) ‖w‖²` for all zero-sum `w : Fin 8 → K`.
- `QutritWH.ThirdMoment`: Complete algebraic proof of Lemma 3 (`|𝔼 Y³| ≤ 2 v^{3/2}`):
  Cauchy–Schwarz `d`/`f` bound `(u + v)² ≤ 1/120`, centered SVD expansion
  `C(μ 1 + w) = 2 μ³ + (μ/10) wᵀ F w + C(w)`, zero-calculus polynomial bound
  `(1 + (3/10) t² + (4/√15) t³)² ≤ (1 + t²)³` on `[0, √7]`, `verify.py` rational certificates,
  and scaled third-moment bound `128 C(s)² ≤ 1`.
- `QutritWH.AsymptoticUpgrade`: Archimedean property (`Q_archimedean`), Bernoulli's inequality,
  Section 4 supermultiplicativity + ratio-limit-1 upgrade (`∀ k, a k = 1`), and Theorem 1
  (`main_theorem_all_tensor_powers`).
-/
