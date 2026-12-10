import QutritWH.RatBasic
import QutritWH.LeviCivita
import QutritWH.Calibration
import QutritWH.SU3Casimir
import QutritWH.ThirdMoment
import QutritWH.AsymptoticUpgrade
import QutritWH.EndToEndReductions
import QutritWH.EndToEndMomentsAndSep
import QutritWH.EndToEndChannelAndMaster

/-!
# Exact Tensor Powers of the Qutrit Determinant and the Werner–Holevo Output Operator Norm

Pure Lean 4.33.1 formalization (zero Mathlib, zero external dependencies, zero `sorry`,
zero `native_decide`) covering the complete end-to-end proof chain (Sections 1–5) of
`papers/qutrit-werner-holevo-all-tensor-powers/paper.tex` and `verify.py`.

## Module Map
- `QutritWH.RatBasic`: Ordered field typeclass `OrderedField K`, exact rational field `Q`,
  `ofNat`/`ofInt` homomorphisms, finite sums `fsum`, and finite-sum Cauchy–Schwarz.
- `QutritWH.LeviCivita`: Levi-Civita tensor `eps`, Section 5 isometry contraction
  `∑_c ε_{abc} ε_{dec} = δ_{ad} δ_{be} - δ_{ae} δ_{bd}`, 3-variable AM-GM, Section 1 Schmidt
  parity bound `(6 b₁ b₂ b₃)² ≤ 4/3` (sharp at flat weights), and Section 5 channel norm &
  tripartite geometric overlap identities.
- `QutritWH.Calibration`: Section 2 equivariant contraction `M(det) = (2/3) I₉` and
  `M(det'(U)[HU]) = H` for two-sided trace-free diagonal `H`, Section 3 eq. (2)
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
- `QutritWH.EndToEndReductions`: Section 1–2 concrete operational & algebraic bridges —
  3-vector Gram–Schmidt reduction for alternating trilinear forms, concrete alternating
  expansion `(B ⊗ ε)(x,x,x) = 6 b₀ b₁ b₂ B(v₀,v₁,v₂)` with `(4/3)` bound & flat-weight tightness,
  double Levi-Civita contraction & first-order optimality `M(T) = 2 R G`, general two-sided
  trace-free diagonal equivariance `M(T_H) = H` (all `H`, not just rank-1), and concrete `9×9`
  `H₀ = G - (1/3) I₃ ⊗ G_B` orthogonal decomposition & `‖G_B‖_{HS}² ≥ 3`.
- `QutritWH.EndToEndMomentsAndSep`: Section 2–4 end-to-end bridges — direct moment-to-gate
  derivation from Lemmas 2–3, third-moment rescaling & uniform sharpness, spectral-free
  concrete finite separable `9×9` Gram purity bound (`zᵀ G z ≤ ‖z‖²`, `‖G‖_{HS}² ≤ 3`,
  `‖H₀(G)‖_{HS}² / 8 ≤ 1/4`), encoded-state marginal `Tr_E |Ψ⟩⟨Ψ| = (1/3) Gᵀ` & transpose
  invariance, `H₀` Hilbert–Schmidt contraction, quantitative variance-gate continuity, and
  `theorem1_from_separable_marginals`.
- `QutritWH.EndToEndChannelAndMaster`: Section 5 concrete Werner–Holevo channel `Φ_WH`,
  antisymmetric projector `P_- = (I₉ - F)/2` (symmetry, idempotence, `Tr(P_-) = 3`), exact
  pure-input Lagrange & Choi identities with single-copy max `1/2` attained at `(e₀, e₁)`,
  twirled-REE & tripartite overlap power laws, and `qutrit_wh_end_to_end_master`.
-/
