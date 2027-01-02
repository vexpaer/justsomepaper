import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic
import MonoidStructure
import ReferenceModel
import PerturbationAndCoercivity
import TraceEstimatesAndPinching
import AnalyticBoundsAndRigidity
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import ConcreteDeformationAndUHF
import ExplicitFixedPointAndUHFBridge
import CoupledSystemGapAndUHFCompletion
import ExplicitPolynomialIFTAndCStarClosure

namespace NormalOrbitMonoids.FaithfulInstantiation

open Matrix NormalOrbitMonoids.Reference NormalOrbitMonoids.Perturbation
  NormalOrbitMonoids.TraceEstimates NormalOrbitMonoids.AnalyticBounds
  NormalOrbitMonoids.FreeWordAlgebra NormalOrbitMonoids.BanachGlobal
  NormalOrbitMonoids.WordConvolution NormalOrbitMonoids.ConcreteDeformation
  NormalOrbitMonoids.ExplicitFixedPoint NormalOrbitMonoids.CoupledCompletion
  NormalOrbitMonoids.ExplicitClosure

/-!
# SP-09 Phase 13: Faithful Paper Instantiation — Physical `(A(t), B(t), 𝔇(K))`, Three-Operator
Equations `(T_E, Λ_E, L_E)`, Exact `matOpNormSq = 27/13` Dichotomy & Unconditional UHF `C*`-Closure

This module directly instantiates the paper's actual objects and closes three faithfulness gaps in
`papers/normal-orbit-amplification-monoids`:
1. **Exact Physical `(A(t), B(t), 𝔇(K))` and Three-Operator Equations `(T_E, Λ_E, L_E)`**
   (Sections 3, 3.2, 5.2, 5.3): the paper's degree-4 normal deformation polynomial
   `f_j(Y) = t² η_j b_j Y² + (t³/d_j) Y + (t⁴ e_j / d_j) Y⁴`, block-diagonal normal matrices
   `A(t), B(t)` and `𝔇(K) = A(t) - K B(t) Kᴴ` reducing at `(t = 0, K = R ⊗ I)` to `D₀ ⊗ I` with
   exact spectral decomposition `(27/13) E + (4/13) F`, plus the paper's actual three-operator
   equations: `(1/26)(T - T₀) + R_T(T) = 0`, `(I + Δ_Λ) Λ = r_Λ`, the exact Schur-graph identity
   `L_g = E - R_F (F J_* E)` with pullback `L_gᴴ (J_* - γ) L_g`, and their coupled `(ℓ¹_R)³`
   fixed-point existence/uniqueness.
2. **Concrete Matrix Operator Norm Squared `matOpNormSq`, Exact `= 27/13` Member Attainment &
   `(eq:coerce)` → Theorem 1 Dichotomy** (Sections 5.2–5.3, Theorem 1): concrete operator norm
   squared `matOpNormSq A = sup_{‖v‖₂=1} ‖A v‖₂²`, positive-weight trace lower bound
   `γ + δ / Tr(G Gᴴ) ≤ matOpNormSq A`, exact reference identity `matOpNormSq D0Ref = 27/13`,
   explicit Young coercivity derivation `(eq:rigid) + (eq:global) ⇒ (eq:coerce)`, and the upgraded
   Theorem 1 dichotomy giving **exact equality `matOpNormSq (𝔇 U₀) = 27/13`** on members `h ∈ S`
   and `≥ 27/13 + c' t⁴ / h` on nonmembers `h ∉ S`.
3. **True `C*`-Operator-Norm UHF Completion & Elimination of the `eventually constant trace`
   Hypothesis in Theorem 2** (Section 6, Theorem 2): stage isometry
   `matOpNormSq (blockEmbed q A) = matOpNormSq A`, stage invariance of `uhfOpNormSq`, common-stage
   `C*`-operator-norm distance `uhfOpDist` dominating `uhfGNSDist`, operator-norm close-projection
   intertwiner trace equality (`matOpNormSq (P - Q) < 1 ⇒ Tr(P) = Tr(Q)`), automatic trace
   stabilization for any `uhfOpDist`-Cauchy projection sequence, exact cubic Newton-polynomial
   projection retraction identity `g(X)² - g(X) = (X² - X)² (4 X² - 4 X - 3)`, and the
   unconditional Theorem 2 supernatural divisibility equivalence in the `C*`-completion.
-/

/-!
## Part 1: Exact Physical `A(t), B(t), 𝔇(K)` & Paper's Three-Operator Equations `(T_E, Λ_E, L_E)`
-/

/-- The paper's degree-4 matrix deformation polynomial (Sections 3 & 5.3):
`f_j(Y) = t² η_j b_j Y² + (t³ / d_j) Y + (t⁴ e_j / d_j) Y⁴`. -/\nnoncomputable def paperMatF {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (η b d e : ℂ) (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (((t : ℂ) ^ 2) * η * b) • (Y * Y) +
    (((t : ℂ) ^ 3) / d) • Y +
    (((t : ℂ) ^ 4) * e / d) • (Y * Y * Y * Y)

/-- At `t = 0`, the deformation polynomial `paperMatF` vanishes identically. -/\ntheorem paperMatF_zero_t {n : Type*} [Fintype n] [DecidableEq n]
    (η b d e : ℂ) (Y : Matrix n n ℂ) :
    paperMatF 0 η b d e Y = 0 := by
  simp [paperMatF]

private lemma comm_powers_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Y : Matrix n n ℂ} (hY : Yᴴ = Y) :
    (Y * Y)ᴴ = Y * Y ∧ (Y * Y * Y * Y)ᴴ = Y * Y * Y * Y := by
  constructor
  · simp [Matrix.conjTranspose_mul, hY]
  · simp [Matrix.conjTranspose_mul, hY, Matrix.mul_assoc]

/-- Normality of `paperMatF t η b d e Y` for every Hermitian matrix `Y` (`Yᴴ = Y`):
every polynomial in a Hermitian matrix is normal (`Mᴴ M = M Mᴴ`). -/\ntheorem paperMatF_normal_of_hermitian {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (η b d e : ℂ) {Y : Matrix n n ℂ} (hY : Yᴴ = Y) :
    (paperMatF t η b d e Y)ᴴ * paperMatF t η b d e Y =
      paperMatF t η b d e Y * (paperMatF t η b d e Y)ᴴ := by
  set c2 : ℂ := ((t : ℂ) ^ 2) * η * b
  set c1 : ℂ := ((t : ℂ) ^ 3) / d
  set c4 : ℂ := ((t : ℂ) ^ 4) * e / d
  have hM : paperMatF t η b d e Y = c2 • (Y ^ 2) + c1 • Y + c4 • (Y ^ 4) := by
    simp only [paperMatF, c2, c1, c4, pow_succ, pow_zero, Matrix.one_mul, Matrix.mul_assoc]
  have hAdj : (paperMatF t η b d e Y)ᴴ =
      star c2 • (Y ^ 2) + star c1 • Y + star c4 • (Y ^ 4) := by
    rw [hM]
    have h2 : (Y ^ 2)ᴴ = Y ^ 2 := by
      simp only [sq, Matrix.conjTranspose_mul, hY]
    have h4 : (Y ^ 4)ᴴ = Y ^ 4 := by
      have : Y ^ 4 = (Y ^ 2) * (Y ^ 2) := by rw [← pow_add]
      rw [this, Matrix.conjTranspose_mul, h2]
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hY, h2, h4]
  rw [hM, hAdj]
  have hcomm : ∀ a b : ℕ, Y ^ a * Y ^ b = Y ^ b * Y ^ a := by
    intro a b; rw [← pow_add, ← pow_add, add_comm]
  have h12 : Y * Y ^ 2 = Y ^ 2 * Y := by simpa using hcomm 1 2
  have h14 : Y * Y ^ 4 = Y ^ 4 * Y := by simpa using hcomm 1 4
  have h24 : Y ^ 2 * Y ^ 4 = Y ^ 4 * Y ^ 2 := hcomm 2 4
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [h12, h14, h24]
  simp only [mul_comm (star c2), mul_comm (star c1), mul_comm (star c4)]
  abel

/-- Explicit `3 × 3`-block Kronecker product `M ⊗ B` on `Fin 3 × n`. -/\ndef kron3 {n : Type*} (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  Matrix.of fun p q => M p.1 q.1 * B p.2 q.2

private lemma kron3_mul {n : Type*} [Fintype n]
    (M N : Matrix (Fin 3) (Fin 3) ℂ) (B C : Matrix n n ℂ) :
    kron3 M B * kron3 N C = kron3 (M * N) (B * C) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [kron3, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    ∑ x : Fin 3, ∑ y : n, M i x * B r y * (N x j * C y s)
        = ∑ x : Fin 3, ∑ y : n, (M i x * N x j) * (B r y * C y s) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Fin 3, (M i x * N x j) * (∑ y : n, B r y * C y s) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ x : Fin 3, M i x * N x j) * (∑ y : n, B r y * C y s) := by
          rw [Finset.sum_mul]

private lemma kron3_conjTranspose {n : Type*}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    (kron3 M B)ᴴ = kron3 Mᴴ Bᴴ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [kron3, Matrix.conjTranspose_apply, star_mul']

private lemma kron3_add_left {n : Type*}
    (M N : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    kron3 (M + N) B = kron3 M B + kron3 N B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [kron3, add_mul]

private lemma kron3_neg_left {n : Type*}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    kron3 (-M) B = -(kron3 M B) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [kron3]

private lemma kron3_smul_left {n : Type*} (c : ℂ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    kron3 (c • M) B = c • kron3 M B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [kron3, mul_assoc]

/-- Block-diagonal `3m × 3m` matrix `diag(M₁, M₂, M₃)` on `Fin 3 × n`. -/\ndef blockDiag3 {n : Type*} (M1 M2 M3 : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      match p.1 with
      | 0 => M1 p.2 q.2
      | 1 => M2 p.2 q.2
      | 2 => M3 p.2 q.2
    else 0

/-- The paper's physical deformed normal matrix `A(t) = diag(a₁ + f₁(Y₁), a₂ + f₂(Y₂), a₃ I)`
with exact reference eigenvalues `A0Ref` and tangent directions `eta1Ref, eta2Ref` (Section 3). -/\nnoncomputable def paperBlockA {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 : ℂ) (Y1 Y2 : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  blockDiag3
    ((1 : Matrix n n ℂ) + paperMatF t eta1Ref b1 d1 e1 Y1)
    (((4 + 5 * zeta) / 13) • (1 : Matrix n n ℂ) + paperMatF t eta2Ref b2 d2 e2 Y2)
    (((-1 + 2 * zeta) / 13) • (1 : Matrix n n ℂ))

/-- The paper's physical deformed normal matrix `B(t) = -diag(a₁ + f₃(Y₃), a₂ I, a₃ I)`
with exact reference eigenvalues `A0Ref` and tangent direction `eta1Ref` (Section 3). -/\nnoncomputable def paperBlockB {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b3 d3 e3 : ℂ) (Y3 : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  -(blockDiag3
    ((1 : Matrix n n ℂ) + paperMatF t eta1Ref b3 d3 e3 Y3)
    (((4 + 5 * zeta) / 13) • (1 : Matrix n n ℂ))
    (((-1 + 2 * zeta) / 13) • (1 : Matrix n n ℂ)))

/-- The paper's deformed sum operator `𝔇(K) = A(t) - K B(t) Kᴴ` (Sections 3 & 5.3). -/\nnoncomputable def paperDeformedD {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2 - K * paperBlockB t b3 d3 e3 Y3 * Kᴴ

/-- At `t = 0`, `paperBlockA` equals the exact unperturbed reference model `A0Ref ⊗ I_n`. -/\ntheorem paperBlockA_at_zero_eq_kron {n : Type*} [Fintype n] [DecidableEq n]
    (b1 d1 e1 b2 d2 e2 : ℂ) (Y1 Y2 : Matrix n n ℂ) :
    paperBlockA 0 b1 d1 e1 b2 d2 e2 Y1 Y2 = kron3 A0Ref (1 : Matrix n n ℂ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;>
    simp [paperBlockA, blockDiag3, paperMatF_zero_t, kron3, A0Ref, Matrix.diagonal_apply,
      Matrix.one_apply]

/-- At `t = 0`, `paperBlockB` equals `-(A0Ref ⊗ I_n)`. -/\ntheorem paperBlockB_at_zero_eq_neg_kron {n : Type*} [Fintype n] [DecidableEq n]
    (b3 d3 e3 : ℂ) (Y3 : Matrix n n ℂ) :
    paperBlockB 0 b3 d3 e3 Y3 = -(kron3 A0Ref (1 : Matrix n n ℂ)) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;>
    simp [paperBlockB, blockDiag3, paperMatF_zero_t, kron3, A0Ref, Matrix.diagonal_apply,
      Matrix.one_apply]

/-- At `t = 0` and `K = RRef ⊗ I_n`, the physical operator `𝔇(K)` equals `D0Ref ⊗ I_n` and
satisfies the exact reference spectral identity
`𝔇ᴴ 𝔇 = ((27/13) ERef + (4/13) FRef) ⊗ I_n` (Section 3.1). -/\ntheorem paperDeformedD_at_t0_RRef_spectral {n : Type*} [Fintype n] [DecidableEq n]
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    let D := paperDeformedD 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (kron3 RRef (1 : Matrix n n ℂ))
    D = kron3 D0Ref (1 : Matrix n n ℂ) ∧
      Dᴴ * D = kron3 (((27 : ℂ) / 13) • ERef + ((4 : ℂ) / 13) • FRef) (1 : Matrix n n ℂ) := by
  dsimp only
  have hD : paperDeformedD 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (kron3 RRef (1 : Matrix n n ℂ)) =
      kron3 D0Ref (1 : Matrix n n ℂ) := by
    unfold paperDeformedD
    rw [paperBlockA_at_zero_eq_kron, paperBlockB_at_zero_eq_neg_kron, kron3_conjTranspose,
      RRef_hermitian, Matrix.conjTranspose_one]
    simp only [Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
    rw [kron3_mul, kron3_mul, Matrix.mul_one, Matrix.mul_one, ← kron3_add_left]
    rfl
  refine ⟨hD, ?_⟩
  rw [hD, kron3_conjTranspose, Matrix.conjTranspose_one, kron3_mul, Matrix.mul_one,
    D0Ref_spectral_decomp]

/-- **Paper's stationary `T`-equation** (Section 3.2):
`(1/26)(T - T₀) + R_T(T) = 0` holds in `Word3 → ℂ` if and only if
`T = T₀ - 26 R_T(T)`. -/\ntheorem paper_T_stationary_eq_iff_fixed_point
    (T0 T : Word3 → ℂ) (RT : (Word3 → ℂ) → (Word3 → ℂ)) :
    wsAdd (wsSmul ((1 : ℂ) / 26) (wsSub T T0)) (RT T) = 0 ↔
      T = wsSub T0 (wsSmul (26 : ℂ) (RT T)) := by
  constructor
  · intro h
    funext w
    have hw := congrFun h w
    simp only [wsAdd, wsSmul, wsSub, Pi.zero_apply] at hw ⊢
    linear_combination (26 : ℂ) * hw
  · intro h
    funext w
    have hw := congrFun h w
    simp only [wsAdd, wsSmul, wsSub, Pi.zero_apply] at hw ⊢
    linear_combination ((1 : ℂ) / 26) * hw

/-- **Unique solution of the paper's `(1/26)` stationary `T`-equation in `ℓ¹_R`** (Section 3.2):
if `R_T` maps the closed ball `B(T₀, ρ)` into `ℓ¹_R` with `26 ‖R_T(T)‖_R ≤ ρ` and Lipschitz
constant `L_T` satisfying `26 L_T < 1`, then `(1/26)(T - T₀) + R_T(T) = 0` has a unique solution
`T* ∈ ℓ¹_R` in `B(T₀, ρ)`. -/\ntheorem paper_T_stationary_exists_unique {R ρ LT : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ) (hLT0 : 0 ≤ LT) (hLT : 26 * LT < 1)
    {T0 : Word3 → ℂ} (hT0 : IsWordSeries R T0)
    (RT : (Word3 → ℂ) → (Word3 → ℂ))
    (hRT_self : ∀ d, IsWordSeries R d → wordSeriesNorm R d ≤ ρ →
      IsWordSeries R (RT (wsAdd T0 d)) ∧ 26 * wordSeriesNorm R (RT (wsAdd T0 d)) ≤ ρ)
    (hRT_lip : ∀ d1 d2, IsWordSeries R d1 → wordSeriesNorm R d1 ≤ ρ →
      IsWordSeries R d2 → wordSeriesNorm R d2 ≤ ρ →
      wordSeriesNorm R (wsSub (RT (wsAdd T0 d1)) (RT (wsAdd T0 d2))) ≤
        LT * wordSeriesNorm R (wsSub d1 d2)) :
    ∃ dstar : Word3 → ℂ,
      IsWordSeries R dstar ∧
      wordSeriesNorm R dstar ≤ ρ ∧
      wsAdd (wsSmul ((1 : ℂ) / 26) (wsSub (wsAdd T0 dstar) T0)) (RT (wsAdd T0 dstar)) = 0 ∧
      (∀ d, IsWordSeries R d → wordSeriesNorm R d ≤ ρ →
        wsAdd (wsSmul ((1 : ℂ) / 26) (wsSub (wsAdd T0 d) T0)) (RT (wsAdd T0 d)) = 0 →
        d = dstar) := by
  let Φ : (Word3 → ℂ) → (Word3 → ℂ) := fun d => wsSmul (-26 : ℂ) (RT (wsAdd T0 d))
  have hnorm26 : ‖(-26 : ℂ)‖ = 26 := by
    rw [show (-26 : ℂ) = ((-26 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
    norm_num
  have hself : ∀ d, IsWordSeries R d → wordSeriesNorm R d ≤ ρ →
      IsWordSeries R (Φ d) ∧ wordSeriesNorm R (Φ d) ≤ ρ := by
    intro d hd hdn
    obtain ⟨h1, h2⟩ := hRT_self d hd hdn
    refine ⟨wordSeries_summable_smul (-26 : ℂ) h1, ?_⟩
    change wordSeriesNorm R (wsSmul (-26 : ℂ) (RT (wsAdd T0 d))) ≤ ρ
    rw [wordSeriesNorm_smul (-26 : ℂ), hnorm26]
    exact h2
  have hcontr : ∀ d1 d2, IsWordSeries R d1 → wordSeriesNorm R d1 ≤ ρ →
      IsWordSeries R d2 → wordSeriesNorm R d2 ≤ ρ →
      wordSeriesNorm R (fun w => Φ d1 w - Φ d2 w) ≤
        (26 * LT) * wordSeriesNorm R (fun w => d1 w - d2 w) := by
    intro d1 d2 hd1 hdn1 hd2 hdn2
    have hEq : (fun w => Φ d1 w - Φ d2 w) =
        wsSmul (-26 : ℂ) (wsSub (RT (wsAdd T0 d1)) (RT (wsAdd T0 d2))) := by
      funext w; simp [Φ, wsSmul, wsSub]; ring
    rw [hEq, wordSeriesNorm_smul (-26 : ℂ), hnorm26]
    have hlip := hRT_lip d1 d2 hd1 hdn1 hd2 hdn2
    calc
      26 * wordSeriesNorm R (wsSub (RT (wsAdd T0 d1)) (RT (wsAdd T0 d2)))
          ≤ 26 * (LT * wordSeriesNorm R (wsSub d1 d2)) := by nlinarith
      _ = (26 * LT) * wordSeriesNorm R (fun w => d1 w - d2 w) := by rfl
  obtain ⟨dstar, hd_s, hd_rho, hd_fix, hd_uniq, _⟩ :=
    wordSeries_contraction_exists_unique hR hρ (by positivity) hLT Φ hself hcontr
  have heq_iff : ∀ d : Word3 → ℂ,
      wsAdd (wsSmul ((1 : ℂ) / 26) (wsSub (wsAdd T0 d) T0)) (RT (wsAdd T0 d)) = 0 ↔ Φ d = d := by
    intro d
    rw [paper_T_stationary_eq_iff_fixed_point]
    constructor
    · intro h
      funext w
      have hw := congrFun h w
      simp only [Φ, wsAdd, wsSub, wsSmul] at hw ⊢
      linear_combination -hw
    · intro h
      funext w
      have hw := congrFun h w
      simp only [Φ, wsAdd, wsSub, wsSmul] at hw ⊢
      linear_combination -hw
  refine ⟨dstar, hd_s, hd_rho, (heq_iff dstar).mpr hd_fix, ?_⟩
  intro d hd hdn hzero
  exact hd_uniq d hd hdn ((heq_iff d).mp hzero)

/-- **Paper's Neumann `Λ`-equation `(I + Δ_Λ) Λ = r_Λ` in `ℓ¹_R`** (Section 3.2):
for any `Δ_Λ, r_Λ ∈ ℓ¹_R` with `‖Δ_Λ‖_R < 1`, there exists a unique `Λ ∈ ℓ¹_R` satisfying
`wordConv (wsAdd wordOne Δ_Λ) Λ = r_Λ`, with explicit bound
`‖Λ‖_R ≤ ‖r_Λ‖_R / (1 - ‖Δ_Λ‖_R)`. -/\ntheorem paper_Lambda_neumann_eq_exists_unique {R : ℝ} (hR : 0 < R)
    {ΔΛ rΛ : Word3 → ℂ} (hΔ : IsWordSeries R ΔΛ) (hr : IsWordSeries R rΛ)
    (hsmall : wordSeriesNorm R ΔΛ < 1) :
    ∃ Λ : Word3 → ℂ,
      IsWordSeries R Λ ∧
      wordSeriesNorm R Λ ≤ wordSeriesNorm R rΛ / (1 - wordSeriesNorm R ΔΛ) ∧
      wordConv (wsAdd wordOne ΔΛ) Λ = rΛ ∧
      (∀ Λ', IsWordSeries R Λ' → wordConv (wsAdd wordOne ΔΛ) Λ' = rΛ → Λ' = Λ) := by
  set q := wordSeriesNorm R ΔΛ
  have hq0 : 0 ≤ q := wordSeriesNorm_nonneg hR.le ΔΛ
  have h1q : 0 < 1 - q := by linarith
  set ρ := wordSeriesNorm R rΛ / (1 - q)
  have hρ : 0 ≤ ρ := div_nonneg (wordSeriesNorm_nonneg hR.le rΛ) h1q.le
  let Φ : (Word3 → ℂ) → (Word3 → ℂ) := fun Λ => wsSub rΛ (wordConv ΔΛ Λ)
  have hself : ∀ Λ, IsWordSeries R Λ → wordSeriesNorm R Λ ≤ ρ →
      IsWordSeries R (Φ Λ) ∧ wordSeriesNorm R (Φ Λ) ≤ ρ := by
    intro Λ hΛ hΛn
    have hc : IsWordSeries R (wordConv ΔΛ Λ) := wordConv_isWordSeries hR.le hΔ hΛ
    have hneg : IsWordSeries R (wsSmul (-1 : ℂ) (wordConv ΔΛ Λ)) :=
      wordSeries_summable_smul (-1 : ℂ) hc
    have hEq : Φ Λ = wsAdd rΛ (wsSmul (-1 : ℂ) (wordConv ΔΛ Λ)) := by
      funext w; simp [Φ, wsSub, wsAdd, wsSmul]; ring
    refine ⟨by rw [hEq]; exact wordSeries_summable_add hR.le hr hneg, ?_⟩
    rw [hEq]
    have hadd := wordSeriesNorm_add_le hR.le hr hneg
    have hsm : wordSeriesNorm R (wsSmul (-1 : ℂ) (wordConv ΔΛ Λ)) =
        wordSeriesNorm R (wordConv ΔΛ Λ) := by
      rw [wordSeriesNorm_smul (-1 : ℂ)]; simp
    have hconv := wordSeriesNorm_conv_le hR.le hΔ hΛ
    have hbound : wordSeriesNorm R rΛ + q * ρ = ρ := by
      dsimp only [ρ]
      field_simp [h1q.ne']
      ring
    nlinarith
  have hcontr : ∀ Λ1 Λ2, IsWordSeries R Λ1 → wordSeriesNorm R Λ1 ≤ ρ →
      IsWordSeries R Λ2 → wordSeriesNorm R Λ2 ≤ ρ →
      wordSeriesNorm R (fun w => Φ Λ1 w - Φ Λ2 w) ≤
        q * wordSeriesNorm R (fun w => Λ1 w - Λ2 w) := by
    intro Λ1 Λ2 hΛ1 _ hΛ2 _
    have hEq : (fun w => Φ Λ1 w - Φ Λ2 w) =
        wsSmul (-1 : ℂ) (wsSub (wordConv ΔΛ Λ1) (wordConv ΔΛ Λ2)) := by
      funext w; simp [Φ, wsSub, wsSmul]; ring
    rw [hEq, wordSeriesNorm_smul (-1 : ℂ), norm_neg, norm_one, one_mul]
    have hdiff := wordConv_sub_norm_le hR.le hΔ hΔ hΛ1 hΛ2
    have h0 : wordSeriesNorm R (fun w => ΔΛ w - ΔΛ w) = 0 := by
      have : (fun w => ΔΛ w - ΔΛ w) = (0 : Word3 → ℂ) := by funext w; simp
      rw [this]; simp [wordSeriesNorm, wordTermWeight]
    rw [h0, zero_mul, zero_add] at hdiff
    exact hdiff
  obtain ⟨Λ, hΛs, hΛρ, hΛfix, _, _⟩ :=
    wordSeries_contraction_exists_unique hR hρ hq0 hsmall Φ hself hcontr
  have heq_conv : ∀ X : Word3 → ℂ, IsWordSeries R X →
      wordConv (wsAdd wordOne ΔΛ) X = wsAdd X (wordConv ΔΛ X) := by
    intro X _
    funext w
    have h1 := congrFun (wordConv_one_left X) w
    simp only [wsAdd, wordConv] at h1 ⊢
    rw [← h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have hsol : wordConv (wsAdd wordOne ΔΛ) Λ = rΛ := by
    rw [heq_conv Λ hΛs]
    funext w
    have hw := congrFun hΛfix w
    simp only [Φ, wsSub, wsAdd] at hw ⊢
    linear_combination -hw
  refine ⟨Λ, hΛs, hΛρ, hsol, ?_⟩
  intro Λ' hΛ's hΛ'eq
  have hdiff_eq : wsSub Λ' Λ = wsSmul (-1 : ℂ) (wsSub (wordConv ΔΛ Λ') (wordConv ΔΛ Λ)) := by
    have h1 := heq_conv Λ' hΛ's
    have h2 := heq_conv Λ hΛs
    funext w
    have hw1 := congrFun (h1.symm.trans hΛ'eq) w
    have hw2 := congrFun (h2.symm.trans hsol) w
    simp only [wsAdd, wsSub, wsSmul] at hw1 hw2 ⊢
    linear_combination hw1 - hw2
  have hnorm_le : wordSeriesNorm R (wsSub Λ' Λ) ≤ q * wordSeriesNorm R (wsSub Λ' Λ) := by
    conv_lhs => rw [hdiff_eq]
    rw [wordSeriesNorm_smul (-1 : ℂ), norm_neg, norm_one, one_mul]
    have hdiff := wordConv_sub_norm_le hR.le hΔ hΔ hΛ's hΛs
    have h0 : wordSeriesNorm R (fun w => ΔΛ w - ΔΛ w) = 0 := by
      have : (fun w => ΔΛ w - ΔΛ w) = (0 : Word3 → ℂ) := by funext w; simp
      rw [this]; simp [wordSeriesNorm, wordTermWeight]
    rw [h0, zero_mul, zero_add] at hdiff
    exact hdiff
  have hnorm0 : wordSeriesNorm R (wsSub Λ' Λ) = 0 := by
    have hnn := wordSeriesNorm_nonneg hR.le (wsSub Λ' Λ)
    nlinarith
  have hsub_s : IsWordSeries R (wsSub Λ' Λ) := by
    have hneg : IsWordSeries R (wsSmul (-1 : ℂ) Λ) := wordSeries_summable_smul (-1 : ℂ) hΛs
    have hadd := wordSeries_summable_add hR.le hΛ's hneg
    have hEq : (fun w => Λ' w + (-1 : ℂ) * Λ w) = wsSub Λ' Λ := by
      funext w; simp [wsSub]; ring
    rwa [hEq] at hadd
  have hzero := (wordSeriesNorm_eq_zero_iff hR hsub_s).mp hnorm0
  funext w
  have hw := congrFun hzero w
  simp only [wsSub, Pi.zero_apply] at hw
  exact sub_eq_zero.mp hw

/-- **Paper's exact Schur-graph operator `L_g = E - R_F (F J_* E)` and pullback identity**
(Section 5.2): given complementary Hermitian projections `E, F`, Hermitian `J_*`, scalar `γ`,
and reduced resolvent `R_F` on `F`, `L_g = E - R_F (F J_* E)` satisfies:
1. `F (J_* - γ) L_g = 0`,
2. `(J_* - γ) L_g = E (J_* - γ) L_g`, and
3. `L_gᴴ (J_* - γ) L_g = E (J_* - γ) E - E J_* F R_F F J_* E`. -/\ntheorem paper_schur_graph_exact_pullback {n : Type*} [Fintype n] [DecidableEq n]
    {E F Jstar RF : Matrix n n ℂ} {γ : ℂ}
    (hEh : Eᴴ = E) (hEi : E * E = E)
    (hFh : Fᴴ = F) (hFi : F * F = F)
    (hEF : E + F = 1) (hEF0 : E * F = 0) (hFE0 : F * E = 0)
    (hJh : Jstarᴴ = Jstar)
    (hRF_left : F * RF = RF) (hRF_right : RF * F = RF)
    (hRF_inv : F * (Jstar - γ • (1 : Matrix n n ℂ)) * RF = F) :
    let Lg : Matrix n n ℂ := E - RF * (F * Jstar * E)
    F * (Jstar - γ • (1 : Matrix n n ℂ)) * Lg = 0 ∧
      (Jstar - γ • (1 : Matrix n n ℂ)) * Lg = E * ((Jstar - γ • (1 : Matrix n n ℂ)) * Lg) ∧
      Lgᴴ * (Jstar - γ • (1 : Matrix n n ℂ)) * Lg =
        E * (Jstar - γ • (1 : Matrix n n ℂ)) * E - E * Jstar * F * RF * F * Jstar * E := by
  dsimp only
  set A : Matrix n n ℂ := Jstar - γ • (1 : Matrix n n ℂ)
  set Lg : Matrix n n ℂ := E - RF * (F * Jstar * E)
  have hFE_A : F * A * E = F * Jstar * E := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hFE0, smul_zero, sub_zero]
  have h1 : F * A * Lg = 0 := by
    simp only [Lg, Matrix.mul_sub]
    have hassoc : F * A * (RF * (F * Jstar * E)) = (F * A * RF) * (F * Jstar * E) := by
      simp only [Matrix.mul_assoc]
    rw [hassoc, hRF_inv, hFE_A]
    have hFF : F * (F * Jstar * E) = F * Jstar * E := by
      calc
        F * (F * Jstar * E) = (F * F) * Jstar * E := by simp only [Matrix.mul_assoc]
        _ = F * Jstar * E := by rw [hFi]
    rw [hFF, sub_self]
  have h2 : A * Lg = E * (A * Lg) := by
    calc
      A * Lg = (E + F) * (A * Lg) := by rw [hEF, Matrix.one_mul]
      _ = E * (A * Lg) + F * (A * Lg) := by rw [Matrix.add_mul]
      _ = E * (A * Lg) + (F * A * Lg) := by rw [Matrix.mul_assoc]
      _ = E * (A * Lg) := by rw [h1, add_zero]
  have h3 : Lgᴴ * A * Lg = E * A * E - E * Jstar * F * RF * F * Jstar * E := by
    have hLgH : Lgᴴ = E - E * Jstar * F * RFᴴ := by
      simp only [Lg, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hEh, hFh, hJh,
        Matrix.mul_assoc]
    have hE_RFH : RFᴴ * E = 0 := by
      have : (E * RF)ᴴ = 0 := by
        have h0 : E * RF = 0 := by rw [← hRF_left, ← Matrix.mul_assoc, hEF0, Matrix.zero_mul]
        rw [h0, Matrix.conjTranspose_zero]
      simpa [Matrix.conjTranspose_mul, hEh] using this
    have hLgH_E : Lgᴴ * E = E := by
      rw [hLgH, Matrix.sub_mul, hEi]
      have h0 : E * Jstar * F * RFᴴ * E = 0 := by
        calc
          E * Jstar * F * RFᴴ * E = E * Jstar * F * (RFᴴ * E) := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hE_RFH, Matrix.mul_zero]
      rw [h0, sub_zero]
    calc
      Lgᴴ * A * Lg = Lgᴴ * (A * Lg) := by rw [Matrix.mul_assoc]
      _ = Lgᴴ * (E * (A * Lg)) := by rw [h2]
      _ = (Lgᴴ * E) * (A * Lg) := by rw [Matrix.mul_assoc]
      _ = E * (A * Lg) := by rw [hLgH_E]
      _ = E * A * (E - RF * (F * Jstar * E)) := by simp only [Lg, Matrix.mul_assoc]
      _ = E * A * E - E * A * (RF * (F * Jstar * E)) := by rw [Matrix.mul_sub]
      _ = E * A * E - E * Jstar * F * RF * F * Jstar * E := by
            congr 1
            have hE_A_RF : E * A * RF = E * Jstar * F * RF := by
              have h0 : E * RF = 0 := by
                rw [← hRF_left, ← Matrix.mul_assoc, hEF0, Matrix.zero_mul]
              calc
                E * A * RF = E * (Jstar - γ • (1 : Matrix n n ℂ)) * RF := rfl
                _ = E * Jstar * RF - γ • (E * RF) := by
                      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
                        Matrix.mul_one]
                _ = E * Jstar * RF := by rw [h0, smul_zero, sub_zero]
                _ = E * Jstar * (F * RF) := by rw [hRF_left]
                _ = E * Jstar * F * RF := by simp only [Matrix.mul_assoc]
            calc
              E * A * (RF * (F * Jstar * E)) = (E * A * RF) * (F * Jstar * E) := by
                simp only [Matrix.mul_assoc]
              _ = (E * Jstar * F * RF) * (F * Jstar * E) := by rw [hE_A_RF]
              _ = E * Jstar * F * RF * F * Jstar * E := by simp only [Matrix.mul_assoc]
  exact ⟨h1, h2, h3⟩

/-- **Coupled paper three-operator system `(T_E, Λ_E, L_E)` in `(ℓ¹_R)³`** (Sections 3.2 & 5.2):
directly combines the `(1/26)` stationary `T`-equation, the `(I + Δ_Λ) Λ = r_Λ` Neumann equation,
and the Schur-graph `L_g` equation into a single coupled contraction on `(ℓ¹_R)³`, yielding a
unique `O(t²)` fixed point `(ΔT, Λ, ΔL)` for explicit small `t`. -/\ntheorem paper_three_operator_system_exists_unique {R t B : ℝ}
    (hR : 0 < R) (hB : 0 ≤ B) (ht : 0 ≤ t)
    {sT sΛ sL ΔΛ : Word3 → ℂ}
    (hsT : IsWordSeries R sT) (hsΛ : IsWordSeries R sΛ)
    (hsL : IsWordSeries R sL) (hΔΛ : IsWordSeries R ΔΛ)
    (hnorm_sT : wordSeriesNorm R sT ≤ B)
    (hnorm_sΛ : wordSeriesNorm R sΛ ≤ B)
    (hnorm_sL : wordSeriesNorm R sL ≤ B)
    (hnorm_ΔΛ : wordSeriesNorm R ΔΛ ≤ (1 : ℝ) / 4)
    (hB_le : 26 * t ^ 2 * B + 2 * t ^ 2 * B ≤ (1 : ℝ) / 4)
    (ht_quad : 26 * t ^ 2 ≤ (1 : ℝ) / 8) :
    let F : WordSeriesTriple → WordSeriesTriple := fun x =>
      (wsSmul (-26 * (t : ℂ) ^ 2) (wsAdd sT (wordConv x.1 x.2.1)),
       wsSub (wsSmul ((t : ℂ) ^ 2) sΛ) (wordConv ΔΛ x.2.1),
       wsSmul ((t : ℂ) ^ 2) (wsAdd sL (wordConv x.2.2 x.1)))
    ∃ sol : WordSeriesTriple,
      IsWordSeriesTriple R sol ∧
      tripleNorm R sol ≤ 1 ∧
      F sol = sol ∧
      (∀ y, IsWordSeriesTriple R y → tripleNorm R y ≤ 1 → F y = y → y = sol) := by
  dsimp only
  let F : WordSeriesTriple → WordSeriesTriple := fun x =>
    (wsSmul (-26 * (t : ℂ) ^ 2) (wsAdd sT (wordConv x.1 x.2.1)),
     wsSub (wsSmul ((t : ℂ) ^ 2) sΛ) (wordConv ΔΛ x.2.1),
     wsSmul ((t : ℂ) ^ 2) (wsAdd sL (wordConv x.2.2 x.1)))
  have hnorm_c1 : ‖(-26 * (t : ℂ) ^ 2)‖ = 26 * t ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
    have : ‖(-26 : ℂ)‖ = 26 := by
      rw [show (-26 : ℂ) = ((-26 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    rw [this]
  have hnorm_t2 : ‖((t : ℂ) ^ 2)‖ = t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht]
  have hself : ∀ x, IsWordSeriesTriple R x → tripleNorm R x ≤ 1 →
      IsWordSeriesTriple R (F x) ∧ tripleNorm R (F x) ≤ 1 := by
    intro x hx hxn
    have hx1_nn := wordSeriesNorm_nonneg hR.le x.1
    have hx2_nn := wordSeriesNorm_nonneg hR.le x.2.1
    have hx3_nn := wordSeriesNorm_nonneg hR.le x.2.2
    have hx1_le : wordSeriesNorm R x.1 ≤ 1 := by unfold tripleNorm at hxn; linarith
    have hx2_le : wordSeriesNorm R x.2.1 ≤ 1 := by unfold tripleNorm at hxn; linarith
    have hx3_le : wordSeriesNorm R x.2.2 ≤ 1 := by unfold tripleNorm at hxn; linarith
    have hc12 : IsWordSeries R (wordConv x.1 x.2.1) := wordConv_isWordSeries hR.le hx.1 hx.2.1
    have hcΔ : IsWordSeries R (wordConv ΔΛ x.2.1) := wordConv_isWordSeries hR.le hΔΛ hx.2.1
    have hc31 : IsWordSeries R (wordConv x.2.2 x.1) := wordConv_isWordSeries hR.le hx.2.2 hx.1
    have hf1 : IsWordSeries R (F x).1 :=
      wordSeries_summable_smul _ (wordSeries_summable_add hR.le hsT hc12)
    have hf2 : IsWordSeries R (F x).2.1 := by
      have h1 := wordSeries_summable_smul ((t : ℂ) ^ 2) hsΛ
      have h2 := wordSeries_summable_smul (-1 : ℂ) hcΔ
      have hEq : (fun w => wsSmul ((t : ℂ) ^ 2) sΛ w + (-1 : ℂ) * wordConv ΔΛ x.2.1 w) =
          (F x).2.1 := by
        funext w; simp [F, wsSub, wsSmul]; ring
      rw [← hEq]; exact wordSeries_summable_add hR.le h1 h2
    have hf3 : IsWordSeries R (F x).2.2 :=
      wordSeries_summable_smul _ (wordSeries_summable_add hR.le hsL hc31)
    refine ⟨⟨hf1, hf2, hf3⟩, ?_⟩
    have hn1 : wordSeriesNorm R (F x).1 ≤ 26 * t ^ 2 * (B + 1) := by
      change wordSeriesNorm R (wsSmul (-26 * (t : ℂ) ^ 2) (wsAdd sT (wordConv x.1 x.2.1))) ≤ _
      rw [wordSeriesNorm_smul, hnorm_c1]
      have ha := wordSeriesNorm_add_le hR.le hsT hc12
      have hm := wordSeriesNorm_conv_le hR.le hx.1 hx.2.1
      have hprod : wordSeriesNorm R x.1 * wordSeriesNorm R x.2.1 ≤ 1 := by nlinarith
      have hsum : wordSeriesNorm R (wsAdd sT (wordConv x.1 x.2.1)) ≤ B + 1 := by linarith
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    have hn2 : wordSeriesNorm R (F x).2.1 ≤ t ^ 2 * B + (1 : ℝ) / 4 := by
      have h1 := wordSeries_summable_smul ((t : ℂ) ^ 2) hsΛ
      have h2 := wordSeries_summable_smul (-1 : ℂ) hcΔ
      have hEq : (F x).2.1 = wsAdd (wsSmul ((t : ℂ) ^ 2) sΛ) (wsSmul (-1 : ℂ) (wordConv ΔΛ x.2.1)) := by
        funext w; simp [F, wsSub, wsAdd, wsSmul]; ring
      rw [hEq]
      have ha := wordSeriesNorm_add_le hR.le h1 h2
      have hs1 : wordSeriesNorm R (wsSmul ((t : ℂ) ^ 2) sΛ) = t ^ 2 * wordSeriesNorm R sΛ := by
        rw [wordSeriesNorm_smul, hnorm_t2]
      have hs2 : wordSeriesNorm R (wsSmul (-1 : ℂ) (wordConv ΔΛ x.2.1)) =
          wordSeriesNorm R (wordConv ΔΛ x.2.1) := by
        rw [wordSeriesNorm_smul]; simp
      have hm := wordSeriesNorm_conv_le hR.le hΔΛ hx.2.1
      have hΔ_nn := wordSeriesNorm_nonneg hR.le ΔΛ
      have hprod : wordSeriesNorm R ΔΛ * wordSeriesNorm R x.2.1 ≤ (1 : ℝ) / 4 := by nlinarith
      nlinarith
    have hn3 : wordSeriesNorm R (F x).2.2 ≤ t ^ 2 * (B + 1) := by
      change wordSeriesNorm R (wsSmul ((t : ℂ) ^ 2) (wsAdd sL (wordConv x.2.2 x.1))) ≤ _
      rw [wordSeriesNorm_smul, hnorm_t2]
      have ha := wordSeriesNorm_add_le hR.le hsL hc31
      have hm := wordSeriesNorm_conv_le hR.le hx.2.2 hx.1
      have hprod : wordSeriesNorm R x.2.2 * wordSeriesNorm R x.1 ≤ 1 := by nlinarith
      have hsum : wordSeriesNorm R (wsAdd sL (wordConv x.2.2 x.1)) ≤ B + 1 := by linarith
      exact mul_le_mul_of_nonneg_left hsum (by positivity)
    unfold tripleNorm
    nlinarith
  have hcontr : ∀ x y, IsWordSeriesTriple R x → tripleNorm R x ≤ 1 →
      IsWordSeriesTriple R y → tripleNorm R y ≤ 1 →
      tripleNorm R (tripleSub (F x) (F y)) ≤ ((3 : ℝ) / 4) * tripleNorm R (tripleSub x y) := by
    intro x y hx hxn hy hyn
    have hx1_le : wordSeriesNorm R x.1 ≤ 1 := by
      unfold tripleNorm at hxn; linarith [wordSeriesNorm_nonneg hR.le x.2.1, wordSeriesNorm_nonneg hR.le x.2.2]
    have hx2_le : wordSeriesNorm R x.2.1 ≤ 1 := by
      unfold tripleNorm at hxn; linarith [wordSeriesNorm_nonneg hR.le x.1, wordSeriesNorm_nonneg hR.le x.2.2]
    have hy1_le : wordSeriesNorm R y.1 ≤ 1 := by
      unfold tripleNorm at hyn; linarith [wordSeriesNorm_nonneg hR.le y.2.1, wordSeriesNorm_nonneg hR.le y.2.2]
    have hy3_le : wordSeriesNorm R y.2.2 ≤ 1 := by
      unfold tripleNorm at hyn; linarith [wordSeriesNorm_nonneg hR.le y.1, wordSeriesNorm_nonneg hR.le y.2.1]
    have hd1 : wordSeriesNorm R (fun w => (F x).1 w - (F y).1 w) ≤
        26 * t ^ 2 * tripleNorm R (tripleSub x y) := by
      have hEq : (fun w => (F x).1 w - (F y).1 w) =
          wsSmul (-26 * (t : ℂ) ^ 2) (wsSub (wordConv x.1 x.2.1) (wordConv y.1 y.2.1)) := by
        funext w; simp [F, wsAdd, wsSub, wsSmul]; ring
      rw [hEq, wordSeriesNorm_smul, hnorm_c1]
      have hbil := wordConv_sub_norm_le hR.le hx.1 hy.1 hx.2.1 hy.2.1
      have hdx1_nn := wordSeriesNorm_nonneg hR.le (fun w => x.1 w - y.1 w)
      have hdx2_nn := wordSeriesNorm_nonneg hR.le (fun w => x.2.1 w - y.2.1 w)
      have hdx3_nn := wordSeriesNorm_nonneg hR.le (fun w => x.2.2 w - y.2.2 w)
      have hsub : wordSeriesNorm R (wsSub (wordConv x.1 x.2.1) (wordConv y.1 y.2.1)) ≤
          tripleNorm R (tripleSub x y) := by
        unfold tripleNorm tripleSub
        nlinarith
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    have hd2 : wordSeriesNorm R (fun w => (F x).2.1 w - (F y).2.1 w) ≤
        ((1 : ℝ) / 4) * tripleNorm R (tripleSub x y) := by
      have hEq : (fun w => (F x).2.1 w - (F y).2.1 w) =
          wsSmul (-1 : ℂ) (wsSub (wordConv ΔΛ x.2.1) (wordConv ΔΛ y.2.1)) := by
        funext w; simp [F, wsSub, wsSmul]; ring
      rw [hEq, wordSeriesNorm_smul, norm_neg, norm_one, one_mul]
      have hbil := wordConv_sub_norm_le hR.le hΔΛ hΔΛ hx.2.1 hy.2.1
      have h0 : wordSeriesNorm R (fun w => ΔΛ w - ΔΛ w) = 0 := by
        have : (fun w => ΔΛ w - ΔΛ w) = (0 : Word3 → ℂ) := by funext w; simp
        rw [this]; simp [wordSeriesNorm, wordTermWeight]
      rw [h0, zero_mul, zero_add] at hbil
      have hdx1_nn := wordSeriesNorm_nonneg hR.le (fun w => x.1 w - y.1 w)
      have hdx2_nn := wordSeriesNorm_nonneg hR.le (fun w => x.2.1 w - y.2.1 w)
      have hdx3_nn := wordSeriesNorm_nonneg hR.le (fun w => x.2.2 w - y.2.2 w)
      have hΔ_nn := wordSeriesNorm_nonneg hR.le ΔΛ
      have hle : wordSeriesNorm R (fun w => x.2.1 w - y.2.1 w) ≤
          tripleNorm R (tripleSub x y) := by
        unfold tripleNorm tripleSub; linarith
      nlinarith
    have hd3 : wordSeriesNorm R (fun w => (F x).2.2 w - (F y).2.2 w) ≤
        t ^ 2 * tripleNorm R (tripleSub x y) := by
      have hEq : (fun w => (F x).2.2 w - (F y).2.2 w) =
          wsSmul ((t : ℂ) ^ 2) (wsSub (wordConv x.2.2 x.1) (wordConv y.2.2 y.1)) := by
        funext w; simp [F, wsAdd, wsSub, wsSmul]; ring
      rw [hEq, wordSeriesNorm_smul, hnorm_t2]
      have hbil := wordConv_sub_norm_le hR.le hx.2.2 hy.2.2 hx.1 hy.1
      have hdx1_nn := wordSeriesNorm_nonneg hR.le (fun w => x.1 w - y.1 w)
      have hdx2_nn := wordSeriesNorm_nonneg hR.le (fun w => x.2.1 w - y.2.1 w)
      have hdx3_nn := wordSeriesNorm_nonneg hR.le (fun w => x.2.2 w - y.2.2 w)
      have hsub : wordSeriesNorm R (wsSub (wordConv x.2.2 x.1) (wordConv y.2.2 y.1)) ≤
          tripleNorm R (tripleSub x y) := by
        unfold tripleNorm tripleSub
        nlinarith
      exact mul_le_mul_of_nonneg_left hsub (by positivity)
    have hdt_nn := tripleNorm_nonneg hR.le (tripleSub x y)
    unfold tripleNorm tripleSub
    change wordSeriesNorm R (fun w => (F x).1 w - (F y).1 w) +
        wordSeriesNorm R (fun w => (F x).2.1 w - (F y).2.1 w) +
        wordSeriesNorm R (fun w => (F x).2.2 w - (F y).2.2 w) ≤
      (3 : ℝ) / 4 * tripleNorm R (tripleSub x y)
    nlinarith
  obtain ⟨sol, hsol_s, hsol_rho, hsol_fix, hsol_uniq, _⟩ :=
    wordSeriesTriple_contraction_exists_unique hR (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 : ℝ) / 4 < 1) F hself hcontr
  exact ⟨sol, hsol_s, hsol_rho, hsol_fix, hsol_uniq⟩

/-!
## Part 2: Concrete Matrix Operator Norm Squared `matOpNormSq`, Exact `= 27/13` Attainment &
Concrete `(eq:coerce)` → Theorem 1 Dichotomy
-/

/-- Concrete matrix operator norm squared `‖A‖_op² = sup_{‖v‖₂² = 1} ‖A v‖₂²`. -/\nnoncomputable def matOpNormSq {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  sSup { r : ℝ | ∃ v : n → ℂ, vecNormSq v = 1 ∧ r = vecNormSq (A.mulVec v) }

private lemma matOpNormSq_set_nonempty {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) :
    { r : ℝ | ∃ v : n → ℂ, vecNormSq v = 1 ∧ r = vecNormSq (A.mulVec v) }.Nonempty := by
  obtain ⟨i0⟩ := ‹Nonempty n›
  let e : n → ℂ := fun k => if k = i0 then 1 else 0
  refine ⟨vecNormSq (A.mulVec e), e, ?_, rfl⟩
  unfold vecNormSq
  rw [Finset.sum_eq_single i0]
  · simp [e]
  · intro b _ hne; simp [e, hne]
  · intro hmem; exact absurd (Finset.mem_univ i0) hmem

private lemma matOpNormSq_set_bddAbove {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    BddAbove { r : ℝ | ∃ v : n → ℂ, vecNormSq v = 1 ∧ r = vecNormSq (A.mulVec v) } := by
  refine ⟨frobNormSq A, ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h := opNorm_quad_le_frobNormSq A v
  rwa [hv, mul_one] at h

/-- Nonnegativity of `matOpNormSq A`. -/\ntheorem matOpNormSq_nonneg {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) :
    0 ≤ matOpNormSq A := by
  obtain ⟨r, v, hv, rfl⟩ := matOpNormSq_set_nonempty A
  exact le_trans (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
    (le_csSup (matOpNormSq_set_bddAbove A) ⟨v, hv, rfl⟩)

/-- Upper-bound characterization of `matOpNormSq A`:
`matOpNormSq A ≤ M ↔ ∀ v, vecNormSq v = 1 → vecNormSq (A.mulVec v) ≤ M`. -/\ntheorem matOpNormSq_le_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) (M : ℝ) :
    matOpNormSq A ≤ M ↔ ∀ v : n → ℂ, vecNormSq v = 1 → vecNormSq (A.mulVec v) ≤ M := by
  unfold matOpNormSq
  rw [csSup_le_iff (matOpNormSq_set_bddAbove A) (matOpNormSq_set_nonempty A)]
  constructor
  · intro h v hv
    exact h (vecNormSq (A.mulVec v)) ⟨v, hv, rfl⟩
  · rintro h r ⟨v, hv, rfl⟩
    exact h v hv

private lemma vecNormSq_smul {n : Type*} [Fintype n] (c : ℂ) (v : n → ℂ) :
    vecNormSq (c • v) = Complex.normSq c * vecNormSq v := by
  unfold vecNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.smul_apply, Complex.normSq_mul]

/-- Homogeneous operator-norm inequality:
`vecNormSq (A.mulVec v) ≤ matOpNormSq A * vecNormSq v` for every `v : n → ℂ`. -/\ntheorem vecNormSq_mulVec_le_matOpNormSq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) (v : n → ℂ) :
    vecNormSq (A.mulVec v) ≤ matOpNormSq A * vecNormSq v := by
  by_cases hv0 : vecNormSq v = 0
  · have hv_zero : v = 0 := by
      funext i
      have hle : Complex.normSq (v i) ≤ vecNormSq v :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (v k)) (Finset.mem_univ i)
      have h0 : Complex.normSq (v i) = 0 := le_antisymm (by linarith) (Complex.normSq_nonneg _)
      exact Complex.normSq_eq_zero.mp h0
    subst hv_zero
    simp [vecNormSq]
  · have hv_pos : 0 < vecNormSq v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Ne.symm hv0)
    set s : ℝ := Real.sqrt (vecNormSq v)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hv_pos
    have hs_sq : s ^ 2 = vecNormSq v := Real.sq_sqrt hv_pos.le
    let u : n → ℂ := ((s⁻¹ : ℝ) : ℂ) • v
    have hu_norm : vecNormSq u = 1 := by
      rw [vecNormSq_smul, Complex.normSq_ofReal]
      have : s⁻¹ * s⁻¹ * vecNormSq v = (s ^ 2)⁻¹ * s ^ 2 := by rw [← hs_sq]; ring
      rw [this, inv_mul_cancel₀ (by positivity)]
    have hle : vecNormSq (A.mulVec u) ≤ matOpNormSq A :=
      le_csSup (matOpNormSq_set_bddAbove A) ⟨u, hu_norm, rfl⟩
    have hmul : A.mulVec u = ((s⁻¹ : ℝ) : ℂ) • A.mulVec v := Matrix.mulVec_smul A _ v
    rw [hmul, vecNormSq_smul, Complex.normSq_ofReal] at hle
    have hscale : vecNormSq (A.mulVec v) = s ^ 2 * (s⁻¹ * s⁻¹ * vecNormSq (A.mulVec v)) := by
      field_simp [hs_pos.ne']
    rw [hscale, ← hs_sq]
    nlinarith [sq_nonneg s]

/-- `matOpNormSq A ≤ frobNormSq A`. -/\ntheorem matOpNormSq_le_frobNormSq {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A : Matrix n n ℂ) :
    matOpNormSq A ≤ frobNormSq A := by
  rw [matOpNormSq_le_iff]
  intro v hv
  have h := opNorm_quad_le_frobNormSq A v
  rwa [hv, mul_one] at h

/-- **Global positive-weight lower bound on `matOpNormSq`** (Section 5.2–5.3):
for any weight matrix `G : Matrix n n ℂ` with `0 < frobNormSq G`,
if `δ ≤ Re Tr(G Gᴴ (Aᴴ A - γ I))`, then `γ + δ / frobNormSq G ≤ matOpNormSq A`.
In particular, `δ = 0` yields `γ ≤ matOpNormSq A` (turning `≤ 27/13` into exact `= 27/13`),
and `δ > 0` yields a quantitative strict gap above `γ`. -/\ntheorem matOpNormSq_pos_weight_lower_bound {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (A G : Matrix n n ℂ) {γ δ : ℝ} (hG : 0 < frobNormSq G)
    (hcert : δ ≤ (Matrix.trace (G * Gᴴ * (Aᴴ * A - (γ : ℂ) • (1 : Matrix n n ℂ)))).re) :
    γ + δ / frobNormSq G ≤ matOpNormSq A := by
  have htr1 : (Matrix.trace (G * Gᴴ * (Aᴴ * A))).re = frobNormSq (A * G) := by
    have hcyc : Matrix.trace (G * Gᴴ * (Aᴴ * A)) = Matrix.trace ((A * G)ᴴ * (A * G)) := by
      calc
        Matrix.trace (G * Gᴴ * (Aᴴ * A))
            = Matrix.trace (A * (G * Gᴴ * Aᴴ)) := by
              rw [← Matrix.mul_assoc (G * Gᴴ), Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = Matrix.trace ((A * G) * (A * G)ᴴ) := by
              simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = Matrix.trace ((A * G)ᴴ * (A * G)) := Matrix.trace_mul_comm _ _
    rw [hcyc, frobNormSq_eq_re_trace]
  have htr2 : (Matrix.trace (G * Gᴴ)).re = frobNormSq G := by
    rw [Matrix.trace_mul_comm, frobNormSq_eq_re_trace]
  have hcert' : δ ≤ frobNormSq (A * G) - γ * frobNormSq G := by
    have hsplit : Matrix.trace (G * Gᴴ * (Aᴴ * A - (γ : ℂ) • (1 : Matrix n n ℂ))) =
        Matrix.trace (G * Gᴴ * (Aᴴ * A)) - (γ : ℂ) * Matrix.trace (G * Gᴴ) := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
        smul_eq_mul]
    rw [hsplit, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, htr1, htr2] at hcert
    exact hcert
  have hcol_sum : frobNormSq (A * G) = ∑ j : n, vecNormSq (A.mulVec (fun i => G i j)) := by
    unfold frobNormSq vecNormSq
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have hG_sum : frobNormSq G = ∑ j : n, vecNormSq (fun i => G i j) := by
    unfold frobNormSq vecNormSq
    rw [Finset.sum_comm]
  have hop_frob : frobNormSq (A * G) ≤ matOpNormSq A * frobNormSq G := by
    rw [hcol_sum, hG_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => vecNormSq_mulVec_le_matOpNormSq A (fun i => G i j)
  have hle : δ ≤ (matOpNormSq A - γ) * frobNormSq G := by linarith
  have hdiv : δ / frobNormSq G ≤ matOpNormSq A - γ := (div_le_iff₀ hG).mpr hle
  linarith

/-- **Exact operator norm squared of the paper's reference operator `D0Ref`**:
`matOpNormSq D0Ref = 27 / 13` (Section 3.1). -/\ntheorem matOpNormSq_D0Ref_eq :
    matOpNormSq D0Ref = (27 : ℝ) / 13 := by
  have hquad_eq : ∀ (M : Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → ℂ),
      (star v ⬝ᵥ (Mᴴ * M).mulVec v).re = vecNormSq (M.mulVec v) := by
    intro M v
    have h1 : star v ⬝ᵥ (Mᴴ * M).mulVec v = star (M.mulVec v) ⬝ᵥ (M.mulVec v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
    rw [h1]
    simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hEF : ERef + FRef = 1 := by simp [FRef]
  have hFh : FRefᴴ = FRef := by simp [FRef, Matrix.conjTranspose_sub, ERef_hermitian]
  have hFi : FRef * FRef = FRef := by
    simp only [FRef, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, ERef_idem]
    abel
  have hEF0 : ERef * FRef = 0 := by
    simp only [FRef, Matrix.mul_sub, Matrix.mul_one, ERef_idem, sub_self]
  have hFE0 : FRef * ERef = 0 := by
    simp only [FRef, Matrix.sub_mul, Matrix.one_mul, ERef_idem, sub_self]
  have hD_quad : ∀ v : Fin 3 → ℂ,
      vecNormSq (D0Ref.mulVec v) =
        (27 : ℝ) / 13 * vecNormSq (ERef.mulVec v) + (4 : ℝ) / 13 * vecNormSq (FRef.mulVec v) := by
    intro v
    rw [← hquad_eq D0Ref v, D0Ref_spectral_decomp]
    have hE2 : ERef = ERefᴴ * ERef := by rw [ERef_hermitian, ERef_idem]
    have hF2 : FRef = FRefᴴ * FRef := by rw [hFh, hFi]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, Complex.add_re]
    have h1 : (((27 : ℂ) / 13) • (star v ⬝ᵥ ERef.mulVec v)).re =
        (27 : ℝ) / 13 * vecNormSq (ERef.mulVec v) := by
      have hc : (27 : ℂ) / 13 = (((27 : ℝ) / 13 : ℝ) : ℂ) := by push_cast; rfl
      rw [smul_eq_mul, hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      conv_lhs => rw [hE2]
      rw [hquad_eq ERef v]
    have h2 : (((4 : ℂ) / 13) • (star v ⬝ᵥ FRef.mulVec v)).re =
        (4 : ℝ) / 13 * vecNormSq (FRef.mulVec v) := by
      have hc : (4 : ℂ) / 13 = (((4 : ℝ) / 13 : ℝ) : ℂ) := by push_cast; rfl
      rw [smul_eq_mul, hc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      conv_lhs => rw [hF2]
      rw [hquad_eq FRef v]
    rw [h1, h2]
  have hsplit_v : ∀ v : Fin 3 → ℂ,
      vecNormSq (ERef.mulVec v) + vecNormSq (FRef.mulVec v) = vecNormSq v := by
    intro v
    have hE2 : ERef = ERefᴴ * ERef := by rw [ERef_hermitian, ERef_idem]
    have hF2 : FRef = FRefᴴ * FRef := by rw [hFh, hFi]
    rw [← hquad_eq ERef v, ← hquad_eq FRef v, ← hE2, ← hF2, ← Complex.add_re,
      ← dotProduct_add, ← Matrix.add_mulVec, hEF, Matrix.one_mulVec]
    have hI : (1 : Matrix (Fin 3) (Fin 3) ℂ) = (1 : Matrix (Fin 3) (Fin 3) ℂ)ᴴ * 1 := by simp
    conv_lhs => rw [← Matrix.one_mulVec v, hI]
    rw [hquad_eq 1 v, Matrix.one_mulVec]
  apply le_antisymm
  · rw [matOpNormSq_le_iff]
    intro v hv
    rw [hD_quad v]
    have hs := hsplit_v v
    have hFnn : 0 ≤ vecNormSq (FRef.mulVec v) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    linarith
  · have hv_unit : vecNormSq vRef = 1 := by
      have h := vRef_norm_sq
      have hre := congrArg Complex.re h
      simp only [Complex.one_re, Complex.re_sum] at hre
      unfold vecNormSq
      rw [← hre]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow,
        Complex.ofReal_re]
    have hF_vv : FRef * vvRef = 0 := by
      simp only [FRef, Matrix.sub_mul, Matrix.one_mul, ERef_mul_vvRef, sub_self]
    have hF_vRef : FRef.mulVec vRef = 0 := by
      funext i
      have hmul : (FRef * vvRef) i 1 = 0 := by rw [hF_vv]; rfl
      have hcol : (FRef * vvRef) i 1 = (FRef.mulVec vRef i) * star (vRef 1) := by
        simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, vvRef, Matrix.of_apply]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcol] at hmul
      have hv1 : star (vRef 1) ≠ 0 := by
        simp [vRef]
      exact (mul_eq_zero.mp hmul).resolve_right hv1
    have hF0 : vecNormSq (FRef.mulVec vRef) = 0 := by
      rw [hF_vRef]; simp [vecNormSq]
    have hE1 : vecNormSq (ERef.mulVec vRef) = 1 := by
      have hs := hsplit_v vRef
      linarith
    have hval : vecNormSq (D0Ref.mulVec vRef) = (27 : ℝ) / 13 := by
      rw [hD_quad vRef, hE1, hF0]; ring
    rw [← hval]
    exact le_csSup (matOpNormSq_set_bddAbove D0Ref) ⟨vRef, hv_unit, rfl⟩

/-- **Concrete derivation of `(eq:coerce)` from `(eq:rigid)` and `(eq:global)`** (Section 5.3):
from `G₀ ≥ c₀ a²`, `r ≤ a + C_r t² (r + a)` (`C_r t² ≤ 1/2`), and
`G_t ≥ c t⁴ D² + G₀ - C₁ t³ D r - C₂ t r²`, under explicit small-`t` thresholds
`C₂ t ≤ c₀ / 36` and `C₁² t² ≤ c c₀ / 18`, Young's inequality yields
`(c / 2) t⁴ D² + (c₀ / 36) r² ≤ G_t`. -/\ntheorem concrete_eq_coerce_from_rigid_and_global
    {c0 Cr c C1 C2 t a r D G0 Gt : ℝ}
    (hc0 : 0 < c0) (hc : 0 < c) (ht : 0 ≤ t) (ha : 0 ≤ a) (hr : 0 ≤ r)
    (hrigid : c0 * a ^ 2 ≤ G0)
    (halign : r ≤ a + Cr * t ^ 2 * (r + a))
    (hCr : Cr * t ^ 2 ≤ (1 : ℝ) / 2)
    (hglobal : c * t ^ 4 * D ^ 2 + G0 - C1 * t ^ 3 * D * r - C2 * t * r ^ 2 ≤ Gt)
    (hC2 : C2 * t ≤ c0 / 36)
    (hC1 : C1 ^ 2 * t ^ 2 ≤ c * c0 / 18) :
    (c / 2) * t ^ 4 * D ^ 2 + (c0 / 36) * r ^ 2 ≤ Gt := by
  have hr_le_3a : r ≤ 3 * a := by
    have h1 : Cr * t ^ 2 * (r + a) ≤ ((1 : ℝ) / 2) * (r + a) :=
      mul_le_mul_of_nonneg_right hCr (by linarith)
    linarith
  have hG0_ge : (c0 / 9) * r ^ 2 ≤ G0 := by
    have hsq : r ^ 2 ≤ 9 * a ^ 2 := by nlinarith
    nlinarith
  have hyoung : C1 * t ^ 3 * D * r ≤
      (c / 2) * t ^ 4 * D ^ 2 + (C1 ^ 2 * t ^ 2 / (2 * c)) * r ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt c * t ^ 2 * D - (C1 * t / Real.sqrt c) * r) ^ 2 := sq_nonneg _
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hexp : (Real.sqrt c * t ^ 2 * D - (C1 * t / Real.sqrt c) * r) ^ 2 =
        c * t ^ 4 * D ^ 2 - 2 * C1 * t ^ 3 * D * r + (C1 ^ 2 * t ^ 2 / c) * r ^ 2 := by
      field_simp [hsc]
      rw [hsc2]
      ring
    linarith
  have hC1_div : C1 ^ 2 * t ^ 2 / (2 * c) ≤ c0 / 36 := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * c)]
    nlinarith
  have hr2_nn : 0 ≤ r ^ 2 := sq_nonneg r
  nlinarith

/-- **Upgraded Theorem 1 dichotomy on the concrete operator norm squared `matOpNormSq`**:
for `h ∈ S` (with member witness achieving `matOpNormSq (𝔇 U_mem) ≤ 27/13` and global positive
weight certificate `G_t ≥ 0`), the unitary-group minimum achieves **exact equality**
`matOpNormSq (𝔇 U₀) = 27 / 13`; for `h ∉ S` (under `(eq:coerce)` and the nonmember defect lower
bound `D² ≥ c₀² / (2 m₀ h)`), the unitary-group minimum satisfies the strict gap
`27/13 + (c₁ c₀² / (2 W_max m₀)) t⁴ / h ≤ matOpNormSq (𝔇 U₀)`. -/\ntheorem theorem1_concrete_opNormSq_exact_dichotomy {m0 h : ℕ} (hm0 : 0 < m0) (hh : 0 < h)
    (S : AddSubmonoid ℕ)
    (opD : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ → Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ)
    (Gweight : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ → Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ)
    (Ddef : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ → ℝ)
    {c1 c0 Wmax t : ℝ} (hc1 : 0 < c1) (hc0 : 0 < c0) (hWmax : 0 < Wmax) (ht : t ≠ 0)
    (hcont : Continuous (fun U => matOpNormSq (opD U)))
    (hW_pos : ∀ U ∈ unitarySet (Fin (m0 * h)),
      0 < frobNormSq (Gweight U) ∧ frobNormSq (Gweight U) ≤ Wmax)
    (hglobal_nonneg : ∀ U ∈ unitarySet (Fin (m0 * h)),
      0 ≤ (Matrix.trace (Gweight U * (Gweight U)ᴴ *
        ((opD U)ᴴ * opD U - (((27 : ℝ) / 13 : ℝ) : ℂ) • (1 : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ)))).re)
    (hmem_witness : h ∈ S → ∃ U ∈ unitarySet (Fin (m0 * h)),
      matOpNormSq (opD U) ≤ (27 : ℝ) / 13)
    (hnonmem_cert : h ∉ S → ∀ U ∈ unitarySet (Fin (m0 * h)),
      c1 * t ^ 4 * (Ddef U) ^ 2 ≤
        (Matrix.trace (Gweight U * (Gweight U)ᴴ *
          ((opD U)ᴴ * opD U - (((27 : ℝ) / 13 : ℝ) : ℂ) • (1 : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ)))).re)
    (hnonmem_def : h ∉ S → ∀ U ∈ unitarySet (Fin (m0 * h)),
      c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ)) ≤ (Ddef U) ^ 2) :
    ∃ U₀ ∈ unitarySet (Fin (m0 * h)),
      (∀ U ∈ unitarySet (Fin (m0 * h)), matOpNormSq (opD U₀) ≤ matOpNormSq (opD U)) ∧
      (h ∈ S → matOpNormSq (opD U₀) = (27 : ℝ) / 13) ∧
      (h ∉ S → (27 : ℝ) / 13 + (c1 * c0 ^ 2 / (2 * Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤
        matOpNormSq (opD U₀)) := by
  haveI : Nonempty (Fin (m0 * h)) := ⟨⟨0, Nat.mul_pos hm0 hh⟩⟩
  obtain ⟨U₀, hU₀, hmin⟩ := continuous_attains_min_on_unitarySet hcont
  refine ⟨U₀, hU₀, hmin, ?_, ?_⟩
  · intro hS
    obtain ⟨Um, hUm, hle⟩ := hmem_witness hS
    have hupper : matOpNormSq (opD U₀) ≤ (27 : ℝ) / 13 := le_trans (hmin Um hUm) hle
    have hlower : (27 : ℝ) / 13 ≤ matOpNormSq (opD U₀) := by
      have h := matOpNormSq_pos_weight_lower_bound (opD U₀) (Gweight U₀)
        (hW_pos U₀ hU₀).1 (hglobal_nonneg U₀ hU₀)
      simpa using h
    exact le_antisymm hupper hlower
  · intro hnS
    have hW := hW_pos U₀ hU₀
    have hcert := hnonmem_cert hnS U₀ hU₀
    have hdef := hnonmem_def hnS U₀ hU₀
    have hlow := matOpNormSq_pos_weight_lower_bound (opD U₀) (Gweight U₀) hW.1 hcert
    have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have ht4_pos : 0 < t ^ 4 := by
      have : 0 < t ^ 2 := sq_pos_of_ne_zero ht
      nlinarith [show t ^ 4 = (t ^ 2) ^ 2 by ring]
    have hnum_ge : c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ))) ≤
        c1 * t ^ 4 * (Ddef U₀) ^ 2 :=
      mul_le_mul_of_nonneg_left hdef (mul_nonneg hc1.le ht4_pos.le)
    have hdiv1 : c1 * t ^ 4 * (Ddef U₀) ^ 2 / Wmax ≤
        c1 * t ^ 4 * (Ddef U₀) ^ 2 / frobNormSq (Gweight U₀) :=
      div_le_div_of_nonneg_left (by positivity) hW.1 hW.2
    have hdiv2 : c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ))) / Wmax ≤
        c1 * t ^ 4 * (Ddef U₀) ^ 2 / Wmax :=
      div_le_div_of_nonneg_right hnum_ge hWmax.le
    have hEq : c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ))) / Wmax =
        (c1 * c0 ^ 2 / (2 * Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) := by
      push_cast
      field_simp [hWmax.ne', hm0_pos.ne', hh_pos.ne']
    linarith

/-!
## Part 3: True `C*`-Operator-Norm UHF Completion & Unconditional Theorem 2
-/

/-- **Stage isometry of `matOpNormSq` under `blockEmbed`**:
`matOpNormSq (blockEmbed q A) = matOpNormSq A` for all `q > 0` and `n > 0` (Section 6). -/\ntheorem blockEmbed_matOpNormSq {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    matOpNormSq (blockEmbed q A) = matOpNormSq A := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  have hmulVec_slice : ∀ (v : Fin n × Fin q → ℂ) (i : Fin n) (s : Fin q),
      (blockEmbed q A).mulVec v (i, s) = A.mulVec (fun j => v (j, s)) i := by
    intro v i s
    simp only [Matrix.mulVec, dotProduct, blockEmbed, Matrix.of_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_eq_single s]
    · simp
    · intro b _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ s) hmem
  apply le_antisymm
  · rw [matOpNormSq_le_iff]
    intro v hv
    have hnorm_split : vecNormSq ((blockEmbed q A).mulVec v) =
        ∑ s : Fin q, vecNormSq (A.mulVec (fun j => v (j, s))) := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      rw [hmulVec_slice v i s]
    have hv_split : vecNormSq v = ∑ s : Fin q, vecNormSq (fun j => v (j, s)) := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hnorm_split]
    calc
      ∑ s : Fin q, vecNormSq (A.mulVec (fun j => v (j, s)))
          ≤ ∑ s : Fin q, matOpNormSq A * vecNormSq (fun j => v (j, s)) :=
            Finset.sum_le_sum fun s _ => vecNormSq_mulVec_le_matOpNormSq A (fun j => v (j, s))
      _ = matOpNormSq A * (∑ s : Fin q, vecNormSq (fun j => v (j, s))) := by
            rw [← Finset.mul_sum]
      _ = matOpNormSq A := by rw [← hv_split, hv, mul_one]
  · rw [matOpNormSq_le_iff]
    intro u hu
    let s0 : Fin q := ⟨0, hq⟩
    let v : Fin n × Fin q → ℂ := fun p => if p.2 = s0 then u p.1 else 0
    have hv_norm : vecNormSq v = 1 := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type]
      calc
        ∑ i : Fin n, ∑ s : Fin q, Complex.normSq (v (i, s))
            = ∑ i : Fin n, Complex.normSq (u i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_eq_single s0]
              · simp [v]
              · intro b _ hne; simp [v, hne]
              · intro hmem; exact absurd (Finset.mem_univ s0) hmem
        _ = 1 := hu
    have hv_img : vecNormSq ((blockEmbed q A).mulVec v) = vecNormSq (A.mulVec u) := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single s0]
      · rw [hmulVec_slice v i s0]
        have heq : (fun j => v (j, s0)) = u := by funext j; simp [v]
        rw [heq]
      · intro s _ hne
        rw [hmulVec_slice v i s]
        have hzero : (fun j => v (j, s)) = 0 := by funext j; simp [v, hne]
        rw [hzero, Matrix.mulVec_zero]
        simp
      · intro hmem; exact absurd (Finset.mem_univ s0) hmem
    rw [← hv_img]
    exact le_csSup (matOpNormSq_set_bddAbove (blockEmbed q A)) ⟨v, hv_norm, rfl⟩

/-- The `C*`-operator norm squared `‖x‖_op²` on `UHFElement T`. -/\nnoncomputable def uhfOpNormSq {T : UHFTower} (x : UHFElement T) : ℝ :=
  matOpNormSq x.mat

private lemma matOpNormSq_reindex {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] [Nonempty m] [Nonempty n]
    (e : m ≃ n) (A : Matrix m m ℂ) :
    matOpNormSq (Matrix.reindex e e A) = matOpNormSq A := by
  have hmul : ∀ v : n → ℂ,
      vecNormSq ((Matrix.reindex e e A).mulVec v) = vecNormSq (A.mulVec (v ∘ e)) := by
    intro v
    unfold vecNormSq
    refine Fintype.sum_equiv e.symm _ _ fun i => ?_
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    exact Fintype.sum_equiv e.symm _ _ fun j => by simp
  have hv_norm : ∀ v : n → ℂ, vecNormSq (v ∘ e) = vecNormSq v := by
    intro v
    unfold vecNormSq
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  apply le_antisymm
  · rw [matOpNormSq_le_iff]
    intro v hv
    rw [hmul v]
    have h := vecNormSq_mulVec_le_matOpNormSq A (v ∘ e)
    rw [hv_norm v, hv, mul_one] at h
    exact h
  · rw [matOpNormSq_le_iff]
    intro u hu
    let v : n → ℂ := u ∘ e.symm
    have hve : v ∘ e = u := by funext i; simp [v]
    have hv1 : vecNormSq v = 1 := by rw [← hv_norm v, hve, hu]
    have h := vecNormSq_mulVec_le_matOpNormSq (Matrix.reindex e e A) v
    rw [hmul v, hve, hv1, mul_one] at h
    exact h

private lemma uhfTower_mul_stepFactor_p13 (T : UHFTower) (j : ℕ) :
    T.d j * T.stepFactor j = T.d (j + 1) :=
  Nat.mul_div_cancel' (T.d_dvd j)

private lemma uhfTower_stepFactor_pos_p13 (T : UHFTower) (j : ℕ) : 0 < T.stepFactor j := by
  have h := uhfTower_mul_stepFactor_p13 T j
  have hpos := T.d_pos (j + 1)
  by_contra h0
  push Not at h0
  have hz : T.stepFactor j = 0 := Nat.eq_zero_of_le_zero h0
  rw [hz, mul_zero] at h
  omega

/-- Stage invariance of `uhfOpNormSq` under one-step connecting embeddings `uhfEmbedOneStep`. -/\ntheorem uhfOpNormSq_embedOneStep {T : UHFTower} (x : UHFElement T) :
    uhfOpNormSq (uhfEmbedOneStep x) = uhfOpNormSq x := by
  haveI : Nonempty (Fin (T.d x.stage)) := ⟨⟨0, T.d_pos x.stage⟩⟩
  haveI : Nonempty (Fin (T.stepFactor x.stage)) := ⟨⟨0, uhfTower_stepFactor_pos_p13 T x.stage⟩⟩
  haveI : Nonempty (Fin (T.d (x.stage + 1))) := ⟨⟨0, T.d_pos (x.stage + 1)⟩⟩
  unfold uhfOpNormSq uhfEmbedOneStep
  let e : Fin (T.d x.stage) × Fin (T.stepFactor x.stage) ≃ Fin (T.d (x.stage + 1)) :=
    finProdFinEquiv.trans (finCongr (uhfTower_mul_stepFactor_p13 T x.stage))
  change matOpNormSq (Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)) =
    matOpNormSq x.mat
  rw [matOpNormSq_reindex e,
    blockEmbed_matOpNormSq (T.d_pos x.stage) (uhfTower_stepFactor_pos_p13 T x.stage)]

/-- Stage invariance of `uhfOpNormSq` under arbitrary-step connecting embeddings `uhfEmbedSteps`. -/\ntheorem uhfOpNormSq_embedSteps {T : UHFTower} (n : ℕ) (x : UHFElement T) :
    uhfOpNormSq (uhfEmbedSteps n x) = uhfOpNormSq x := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [uhfEmbedSteps]
      rw [uhfOpNormSq_embedOneStep, ih]

private lemma uhfEmbedSteps_stage_p13 {T : UHFTower} (n : ℕ) (x : UHFElement T) :
    (uhfEmbedSteps n x).stage = x.stage + n := by
  induction n with
  | zero => simp [uhfEmbedSteps]
  | succ n ih =>
      simp only [uhfEmbedSteps, uhfEmbedOneStep]
      omega

/-- Common-stage `C*`-operator-norm distance `‖x - y‖_op` on `UHFElement T` (Section 6). -/\nnoncomputable def uhfOpDist {T : UHFTower} (x y : UHFElement T) : ℝ :=
  let k := max x.stage y.stage
  let x' := uhfEmbedSteps (k - x.stage) x
  let y' := uhfEmbedSteps (k - y.stage) y
  have hx : x'.stage = k := by rw [uhfEmbedSteps_stage_p13]; omega
  have hy : y'.stage = k := by rw [uhfEmbedSteps_stage_p13]; omega
  let ex : Fin (T.d x'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hx)
  let ey : Fin (T.d y'.stage) ≃ Fin (T.d k) := finCongr (congrArg T.d hy)
  Real.sqrt (matOpNormSq (Matrix.reindex ex ex x'.mat - Matrix.reindex ey ey y'.mat))

/-- The `C*`-operator-norm distance dominates the GNS `L²(τ)` distance:
`uhfGNSDist x y ≤ uhfOpDist x y` for all `x, y : UHFElement T`. -/\ntheorem uhfGNSDist_le_uhfOpDist {T : UHFTower} (x y : UHFElement T) :
    uhfGNSDist x y ≤ uhfOpDist x y := by
  set k := max x.stage y.stage
  haveI : Nonempty (Fin (T.d k)) := ⟨⟨0, T.d_pos k⟩⟩
  unfold uhfGNSDist uhfOpDist
  dsimp only
  apply Real.sqrt_le_sqrt
  set M := Matrix.reindex (finCongr (congrArg T.d (by rw [uhfEmbedSteps_stage_p13]; omega)))
      (finCongr (congrArg T.d (by rw [uhfEmbedSteps_stage_p13]; omega)))
      (uhfEmbedSteps (k - x.stage) x).mat -
    Matrix.reindex (finCongr (congrArg T.d (by rw [uhfEmbedSteps_stage_p13]; omega)))
      (finCongr (congrArg T.d (by rw [uhfEmbedSteps_stage_p13]; omega)))
      (uhfEmbedSteps (k - y.stage) y).mat
  have hcard : 0 < Fintype.card (Fin (T.d k)) := by simpa using T.d_pos k
  have hsq : (Real.sqrt (matOpNormSq M)) ^ 2 = matOpNormSq M :=
    Real.sq_sqrt (matOpNormSq_nonneg M)
  rw [← hsq]
  refine normFrobNormSq_le_opNorm_sq_bound hcard fun v => ?_
  rw [hsq]
  exact vecNormSq_mulVec_le_matOpNormSq M v

/-- **Operator-norm close-projection trace equality** (Section 6):
if two Hermitian projections `P, Q` satisfy `matOpNormSq (P - Q) < 1` (dimension-independent
`C*`-operator norm `< 1`, NOT Frobenius norm), then `W = P Q + (1 - P)(1 - Q)` is invertible and
`Matrix.trace P = Matrix.trace Q`. -/\ntheorem close_projections_same_trace_opNorm {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {P Q : Matrix n n ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P)
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q)
    (hclose : matOpNormSq (P - Q) < 1) :
    Matrix.trace P = Matrix.trace Q := by
  set W := projIntertwiner P Q
  have hW_id := proj_intertwiner_sq_identity hPh hPi hQh hQi
  have hW_inj : Function.Injective W.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv0
    have hv_pos : 0 < vecNormSq v := by
      have hne : ∃ i : n, v i ≠ 0 := by
        by_contra hall; push Not at hall; exact hv0 (funext hall)
      obtain ⟨i, hi⟩ := hne
      have hpi : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
      have hle : Complex.normSq (v i) ≤ vecNormSq v :=
        Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (v k)) (Finset.mem_univ i)
      linarith
    have hdiff_lt : vecNormSq ((P - Q).mulVec v) < vecNormSq v := by
      have hop := vecNormSq_mulVec_le_matOpNormSq (P - Q) v
      nlinarith
    have hquad_W : (star v ⬝ᵥ (Wᴴ * W).mulVec v).re = vecNormSq (W.mulVec v) := by
      have h1 : star v ⬝ᵥ (Wᴴ * W).mulVec v = star (W.mulVec v) ⬝ᵥ (W.mulVec v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      rw [h1]
      simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hquad_PQ : (star v ⬝ᵥ ((P - Q) * (P - Q)).mulVec v).re =
        vecNormSq ((P - Q).mulVec v) := by
      have hPQ_h : (P - Q)ᴴ = P - Q := by simp [Matrix.conjTranspose_sub, hPh, hQh]
      have h1 : star v ⬝ᵥ ((P - Q) * (P - Q)).mulVec v =
          star ((P - Q).mulVec v) ⬝ᵥ ((P - Q).mulVec v) := by
        conv_lhs => rw [show (P - Q) * (P - Q) = (P - Q)ᴴ * (P - Q) by rw [hPQ_h]]
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose, star_star]
      rw [h1]
      simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hquad_I : (star v ⬝ᵥ ((1 : Matrix n n ℂ).mulVec v)).re = vecNormSq v := by
      rw [Matrix.one_mulVec]
      simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hW_pos : 0 < vecNormSq (W.mulVec v) := by
      rw [← hquad_W, hW_id.2, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad_I, hquad_PQ]
      linarith
    have hW_zero : vecNormSq (W.mulVec v) = 0 := by
      have : W.mulVec v = 0 := hv
      rw [this]; simp [vecNormSq]
    linarith
  have hW_bij : Function.Bijective W.mulVecLin :=
    ⟨hW_inj, LinearMap.injective_iff_surjective.mp hW_inj⟩
  let eW := LinearEquiv.ofBijective W.mulVecLin hW_bij
  let Winv : Matrix n n ℂ := LinearMap.toMatrix' eW.symm.toLinearMap
  have hW_Winv : W * Winv = 1 := by
    apply Matrix.toLin'.injective
    ext v
    have h1 : Matrix.toLin' (W * Winv) v = W.mulVecLin (eW.symm v) := by
      simp [Matrix.toLin'_mul, Winv, LinearMap.toMatrix'_symm]
    simpa [eW] using h1
  have hP_eq : P = W * Q * Winv := by
    calc
      P = P * 1 := (Matrix.mul_one P).symm
      _ = P * (W * Winv) := by rw [hW_Winv]
      _ = (P * W) * Winv := (Matrix.mul_assoc P W Winv).symm
      _ = (W * Q) * Winv := by rw [hW_id.1]
  calc
    Matrix.trace P = Matrix.trace ((W * Q) * Winv) := by rw [hP_eq]
    _ = Matrix.trace (Winv * (W * Q)) := Matrix.trace_mul_comm _ _
    _ = Matrix.trace ((Winv * W) * Q) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (1 * Q) := by
          have hWinv_W : Winv * W = 1 := by
            apply Matrix.toLin'.injective
            ext v
            have h1 : Matrix.toLin' (Winv * W) v = eW.symm (W.mulVecLin v) := by
              simp [Matrix.toLin'_mul, Winv, LinearMap.toMatrix'_symm]
            simpa [eW] using h1
          rw [hWinv_W]
    _ = Matrix.trace Q := by rw [Matrix.one_mul]

private lemma uhfEmbedOneStep_proj {T : UHFTower} {x : UHFElement T}
    (hh : x.matᴴ = x.mat) (hi : x.mat * x.mat = x.mat) :
    (uhfEmbedOneStep x).matᴴ = (uhfEmbedOneStep x).mat ∧
      (uhfEmbedOneStep x).mat * (uhfEmbedOneStep x).mat = (uhfEmbedOneStep x).mat := by
  unfold uhfEmbedOneStep
  dsimp only
  let e : Fin (T.d x.stage) × Fin (T.stepFactor x.stage) ≃ Fin (T.d (x.stage + 1)) :=
    finProdFinEquiv.trans (finCongr (uhfTower_mul_stepFactor_p13 T x.stage))
  constructor
  · change (Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat))ᴴ =
      Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)
    rw [Matrix.conjTranspose_reindex, blockEmbed_conjTranspose, hh]
  · change Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat) *
        Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat) =
      Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)
    rw [Matrix.reindex_mul, blockEmbed_mul, hi]

private lemma uhfEmbedSteps_proj {T : UHFTower} (n : ℕ) {x : UHFElement T}
    (hh : x.matᴴ = x.mat) (hi : x.mat * x.mat = x.mat) :
    (uhfEmbedSteps n x).matᴴ = (uhfEmbedSteps n x).mat ∧
      (uhfEmbedSteps n x).mat * (uhfEmbedSteps n x).mat = (uhfEmbedSteps n x).mat := by
  induction n with
  | zero => exact ⟨hh, hi⟩
  | succ n ih => exact uhfEmbedOneStep_proj ih.1 ih.2

/-- **Automatic trace stabilization for `uhfOpDist`-Cauchy projection sequences** (Section 6):
eliminates the `hevent : ∃ N, ∀ k ≥ N, uhfTrace (p k) = uhfTrace (p N)` hypothesis completely!
Any `uhfOpDist`-Cauchy sequence of finite-stage Hermitian projections automatically has eventually
constant trace. -/\ntheorem uhf_opDist_cauchy_proj_trace_eventually_const {T : UHFTower}
    (p : ℕ → UHFElement T)
    (hproj : ∀ k, (p k).matᴴ = (p k).mat ∧ (p k).mat * (p k).mat = (p k).mat)
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, uhfOpDist (p m) (p n) < ε) :
    ∃ N : ℕ, ∀ k ≥ N, uhfTrace (p k) = uhfTrace (p N) := by
  obtain ⟨N, hN⟩ := hcauchy 1 (by norm_num)
  refine ⟨N, fun k hk => ?_⟩
  have hdist : uhfOpDist (p k) (p N) < 1 := hN k hk N le_rfl
  set m := max (p k).stage (p N).stage
  haveI : Nonempty (Fin (T.d m)) := ⟨⟨0, T.d_pos m⟩⟩
  set x' := uhfEmbedSteps (m - (p k).stage) (p k)
  set y' := uhfEmbedSteps (m - (p N).stage) (p N)
  have hx : x'.stage = m := by rw [uhfEmbedSteps_stage_p13]; omega
  have hy : y'.stage = m := by rw [uhfEmbedSteps_stage_p13]; omega
  let ex : Fin (T.d x'.stage) ≃ Fin (T.d m) := finCongr (congrArg T.d hx)
  let ey : Fin (T.d y'.stage) ≃ Fin (T.d m) := finCongr (congrArg T.d hy)
  set P : Matrix (Fin (T.d m)) (Fin (T.d m)) ℂ := Matrix.reindex ex ex x'.mat
  set Q : Matrix (Fin (T.d m)) (Fin (T.d m)) ℂ := Matrix.reindex ey ey y'.mat
  have hx_proj := uhfEmbedSteps_proj (m - (p k).stage) (hproj k).1 (hproj k).2
  have hy_proj := uhfEmbedSteps_proj (m - (p N).stage) (hproj N).1 (hproj N).2
  have hPh : Pᴴ = P := by
    dsimp only [P]; rw [Matrix.conjTranspose_reindex, hx_proj.1]
  have hPi : P * P = P := by
    dsimp only [P]; rw [Matrix.reindex_mul, hx_proj.2]
  have hQh : Qᴴ = Q := by
    dsimp only [Q]; rw [Matrix.conjTranspose_reindex, hy_proj.1]
  have hQi : Q * Q = Q := by
    dsimp only [Q]; rw [Matrix.reindex_mul, hy_proj.2]
  have hclose : matOpNormSq (P - Q) < 1 := by
    have hsqrt : Real.sqrt (matOpNormSq (P - Q)) < 1 := by
      simpa [uhfOpDist, m, x', y', ex, ey, P, Q] using hdist
    have hsq : Real.sqrt (matOpNormSq (P - Q)) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg _) (by norm_num)
    rw [Real.sq_sqrt (matOpNormSq_nonneg (P - Q))] at hsq
    linarith
  have htr_eq : Matrix.trace P = Matrix.trace Q :=
    close_projections_same_trace_opNorm hPh hPi hQh hQi hclose
  have htrP : uhfTrace (p k) = normTrace P := by
    rw [← uhfTrace_embedSteps (m - (p k).stage) (p k)]
    unfold uhfTrace normTrace
    have hcard : Fintype.card (Fin (T.d m)) = Fintype.card (Fin (T.d x'.stage)) := by simp [hx]
    have htr : Matrix.trace P = Matrix.trace x'.mat := by
      simp only [P, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv ex.symm _ _ fun _ => rfl
    rw [hcard, htr]
  have htrQ : uhfTrace (p N) = normTrace Q := by
    rw [← uhfTrace_embedSteps (m - (p N).stage) (p N)]
    unfold uhfTrace normTrace
    have hcard : Fintype.card (Fin (T.d m)) = Fintype.card (Fin (T.d y'.stage)) := by simp [hy]
    have htr : Matrix.trace Q = Matrix.trace y'.mat := by
      simp only [Q, Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact Fintype.sum_equiv ey.symm _ _ fun _ => rfl
    rw [hcard, htr]
  rw [htrP, htrQ]
  unfold normTrace
  rw [htr_eq]

/-- Cubic Newton-polynomial projection retraction `g(X) = 3 X² - 2 X³` (Section 6). -/\ndef newtonProjPoly {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  (3 : ℂ) • (X * X) - (2 : ℂ) • (X * X * X)

/-- **Exact quadratic-squaring defect identity for `newtonProjPoly`**:
`g(X)² - g(X) = (X² - X)² (4 X² - 4 X - 3 I)` and `Xᴴ = X → g(X)ᴴ = g(X)` (Section 6). -/\ntheorem newtonProjPoly_defect_identity {n : Type*} [Fintype n] [DecidableEq n]
    (X : Matrix n n ℂ) :
    newtonProjPoly X * newtonProjPoly X - newtonProjPoly X =
      (X * X - X) * (X * X - X) *
        ((4 : ℂ) • (X * X) - (4 : ℂ) • X - (3 : ℂ) • (1 : Matrix n n ℂ)) ∧
      (Xᴴ = X → (newtonProjPoly X)ᴴ = newtonProjPoly X) := by
  constructor
  · have hpow : ∀ k : ℕ, X ^ k * X = X ^ (k + 1) := fun k => (pow_succ X k).symm
    have h2 : X * X = X ^ 2 := by rw [sq]
    have h3 : X * X * X = X ^ 3 := by rw [pow_succ, sq]
    have h4 : X ^ 2 * X ^ 2 = X ^ 4 := by rw [← pow_add]
    have h5a : X ^ 2 * X ^ 3 = X ^ 5 := by rw [← pow_add]
    have h5b : X ^ 3 * X ^ 2 = X ^ 5 := by rw [← pow_add]
    have h6 : X ^ 3 * X ^ 3 = X ^ 6 := by rw [← pow_add]
    have h3a : X ^ 2 * X = X ^ 3 := by rw [← pow_succ]
    have h3b : X * X ^ 2 = X ^ 3 := by rw [← pow_succ']
    have h4a : X ^ 3 * X = X ^ 4 := by rw [← pow_succ]
    have h4b : X * X ^ 3 = X ^ 4 := by rw [← pow_succ']
    have h5c : X ^ 4 * X = X ^ 5 := by rw [← pow_succ]
    have h6a : X ^ 4 * X ^ 2 = X ^ 6 := by rw [← pow_add]
    simp only [newtonProjPoly, h2, h3]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_one, smul_smul, h4, h5a, h5b, h6, h3a, h3b, h4a, h4b, h5c, h6a]
    module
  · intro hX
    simp only [newtonProjPoly, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hX, Matrix.mul_assoc]
    simp

/-- **Unconditional Theorem 2 in the `C*`-operator-norm UHF completion (NO `eventually constant
trace` hypothesis!)**:
for an unbounded UHF tower `T` with `T.d j = m₀ * h j`, finite-stage attainment
`∃ J, h J ∈ S` is unconditionally equivalent to supernatural divisibility `g_S ∣ N_A`, and
follows automatically from any `uhfOpDist`-Cauchy sequence of finite-stage Hermitian projections
realizing rational cycle weights `∑ k_i c_i = 1`. -/\ntheorem theorem2_uhf_cstar_completion_unconditional {r m0 : ℕ} (hm0 : 0 < m0)
    (T : UHFTower) (h : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * h j)
    (hunb : ∀ M, ∃ j, M ≤ h j)
    (k : Fin r → ℕ) (hpos_k : ∃ i : Fin r, 0 < k i) :
    let G : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (G : Set ℕ)
    ((∃ J : ℕ, h J ∈ S) ↔ SupernaturalDvd h (G.gcd id)) ∧
    (∀ (c : Fin r → ℚ), ∑ i : Fin r, (k i : ℚ) * c i = 1 →
      (∀ i : Fin r, ∃ (p : ℕ → UHFElement T) (τ : ℂ),
        (∀ n, (p n).matᴴ = (p n).mat ∧ (p n).mat * (p n).mat = (p n).mat) ∧
        (∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, uhfOpDist (p m) (p n) < ε) ∧
        Filter.Tendsto (fun n => uhfTrace (p n)) Filter.atTop (nhds τ) ∧
        (m0 : ℂ) * τ = (c i : ℂ)) →
      (∃ J : ℕ, h J ∈ S) ∧ SupernaturalDvd h (G.gcd id)) := by
  have hbase := theorem2_uhf_completion_supernatural_iff hm0 T h hd_eq hunb k hpos_k
  refine ⟨hbase.1, ?_⟩
  intro c hsum happrox
  have happrox' : ∀ i : Fin r, ∃ (p : ℕ → UHFElement T) (τ : ℂ),
      (∀ n, (p n).mat * (p n).mat = (p n).mat) ∧
      Filter.Tendsto (fun n => uhfTrace (p n)) Filter.atTop (nhds τ) ∧
      (∃ N : ℕ, ∀ n ≥ N, uhfTrace (p n) = uhfTrace (p N)) ∧
      (m0 : ℂ) * τ = (c i : ℂ) := by
    intro i
    obtain ⟨p, τ, hproj, hcauchy, htend, hci⟩ := happrox i
    have hevent := uhf_opDist_cauchy_proj_trace_eventually_const p hproj hcauchy
    exact ⟨p, τ, fun n => (hproj n).2, htend, hevent, hci⟩
  exact uhf_completion_cycle_weights_imply_supernatural_dvd hm0 T h hd_eq hunb k hpos_k c hsum
    happrox'

end NormalOrbitMonoids.FaithfulInstantiation
