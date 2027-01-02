import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
import ReferenceModel
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import ExplicitFixedPointAndUHFBridge
import FaithfulPaperInstantiation
import ExplicitAnalyticClosure
import ConcreteDeformationClosure

/-!
# Phase 16: Explicit Physical Deformation Operators, Concrete `matExp` Geodesic Taylor Bounds
with Closed-Form `C_2 = O(t²)`, and Full Infinite-Series `WordSeries` `eq:center` / `eq:coerce`
→ Theorem 1 + Theorem 2 Bridge

This module closes three concrete operator-level bridges of
`papers/normal-orbit-amplification-monoids` (`paper.tex`):

1. **Part 1 — Explicit Physical Deformation Algebra & `O(t²)` Bounds on `paperDeformedD`** (7 theorems):
   - Exact splitting of `paperBlockA`, `paperBlockB`, and `paperDeformedD` at `K = RRef ⊗ I` into
     the unperturbed reference operator `kron3 D0Ref 1` plus explicit perturbation blocks
     `paperDeltaA`, `paperDeltaB`, `paperDeltaD`.
   - Exact unperturbed Gram operator spectral identity
     `(kron3 D0Ref 1)ᴴ * (kron3 D0Ref 1) - (27/13) I = -(23/13) (FRef ⊗ I)`.
   - Explicit `O(t²)` Frobenius norm bounds on `paperMatF`, `paperDeltaA`, `paperDeltaB`, and
     exact Gram perturbation expansion + Frobenius bound on `paperDeformedD`.

2. **Part 2 — Concrete `matExp` Geodesic Taylor Bounds on `G_t(K) - G_0(K)` with Explicit `C_2`** (6 theorems):
   - Exact Hermitian-weight Gram trace decomposition `re_trace_mul_herm_gram_eq` and difference
     decomposition `re_trace_diff_gram_eq` isolating `ΔW`, `ΔA`, `ΔB` in every `K`-dependent term.
   - Direct wiring of `concrete_matExp_geodesic_taylor` along `K(s) = matExp Z s * U₀` to prove
     second-order Taylor remainder bounds with a **closed-form explicit constant `C2_expl`** and
     its **`O(t²)` scaling bound** (`concrete_diff_gram_geodesic_taylor_O_t2`).
   - Direct derivation of `eq:coerce` from `concrete_diff_gram_geodesic_taylor_explicit_C2`,
     eliminating abstract `C_2` and `hTaylor` (`section5_3_eq_coerce_from_concrete_geodesic_taylor`).

3. **Part 3 — Exact `WordSeries` Realization of `paperMatF`, Full Infinite-Series `WordSeries`
   `eq:center` / `eq:coerce`, & Unified Theorem 1 + Theorem 2 Bridge** (7 theorems):
   - Concrete `paperWordF : Word3 → ℂ` in `ℓ¹_R` with exact `wordSeriesNorm`, `O(t²)` norm bound,
     and exact evaluation identity `evalWordSeriesMat Y (paperWordF j t η b d e) = paperMatF t η b d e (Y j)`.
   - Upgrade of `deformed_center_eq_center_from_wordPoly` and `section5_3_unconditional_eq_coerce_from_wordPoly`
     from finite `WordPoly` to **arbitrary infinite analytic series `fR ∈ ℓ¹_R`** (`1 ≤ M < R`)
     via `wordSeries_trace_vanishing_quad_comm_bound`.
   - Unified `theorem1_and_theorem2_wordSeries_cstar_bridge` combining exact member attainment
     `matOpNormSq = 27/13`, infinite-series nonmember `c' t⁴ / h` gap, and unconditional `C*`-UHF
     supernatural divisibility.
-/

namespace NormalOrbitMonoids.ExplicitDeformationOperators

open Matrix
open NormalOrbitMonoids
open NormalOrbitMonoids.Reference
open NormalOrbitMonoids.TraceEstimates
open NormalOrbitMonoids.AnalyticBounds
open NormalOrbitMonoids.FreeWordAlgebra
open NormalOrbitMonoids.BanachGlobal
open NormalOrbitMonoids.ConcreteDeformation
open NormalOrbitMonoids.ExplicitFixedPoint
open NormalOrbitMonoids.CoupledCompletion
open NormalOrbitMonoids.FaithfulInstantiation
open NormalOrbitMonoids.ExplicitAnalytic
open NormalOrbitMonoids.ConcreteDeformationClosure

/-!
## Part 1: Explicit Physical Deformation Algebra & `O(t²)` Bounds on `paperDeformedD`
-/

/-- Explicit perturbation block `ΔA(t) = diag(f₁(Y₁), f₂(Y₂), 0)` of `paperBlockA`. -/
noncomputable def paperDeltaA {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 : ℂ) (Y1 Y2 : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  blockDiag3
    (paperMatF t eta1Ref b1 d1 e1 Y1)
    (paperMatF t eta2Ref b2 d2 e2 Y2)
    (0 : Matrix n n ℂ)

/-- Explicit perturbation block `ΔB(t) = -diag(f₃(Y₃), 0, 0)` of `paperBlockB`. -/
noncomputable def paperDeltaB {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b3 d3 e3 : ℂ) (Y3 : Matrix n n ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  -(blockDiag3 (paperMatF t eta1Ref b3 d3 e3 Y3) (0 : Matrix n n ℂ) (0 : Matrix n n ℂ))

/-- Explicit perturbation operator `Δ𝔇(K) = ΔA(t) - K ΔB(t) Kᴴ` of `paperDeformedD`. -/
noncomputable def paperDeltaD {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) :
    Matrix (Fin 3 × n) (Fin 3 × n) ℂ :=
  paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2 - K * paperDeltaB t b3 d3 e3 Y3 * Kᴴ

private lemma frobNorm_mul_le_aux {m : Type*} [Fintype m] [DecidableEq m]
    (A B : Matrix m m ℂ) : frobNorm (A * B) ≤ frobNorm A * frobNorm B :=
  WordConvolution.frobNorm_mul_le A B

private lemma kron3_mul_aux {n : Type*} [Fintype n]
    (M N : Matrix (Fin 3) (Fin 3) ℂ) (B C : Matrix n n ℂ) :
    FaithfulInstantiation.kron3 M B * FaithfulInstantiation.kron3 N C =
      FaithfulInstantiation.kron3 (M * N) (B * C) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [FaithfulInstantiation.kron3, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  calc
    ∑ x : Fin 3, ∑ y : n, M i x * B r y * (N x j * C y s)
        = ∑ x : Fin 3, ∑ y : n, (M i x * N x j) * (B r y * C y s) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    _ = ∑ x : Fin 3, (M i x * N x j) * (∑ y : n, B r y * C y s) := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ = (∑ x : Fin 3, M i x * N x j) * (∑ y : n, B r y * C y s) := by
          rw [Finset.sum_mul]

private lemma kron3_conjTranspose_aux {n : Type*}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    (FaithfulInstantiation.kron3 M B)ᴴ = FaithfulInstantiation.kron3 Mᴴ Bᴴ := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [FaithfulInstantiation.kron3, Matrix.conjTranspose_apply, star_mul']

private lemma kron3_add_left_aux {n : Type*}
    (M N : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    FaithfulInstantiation.kron3 (M + N) B =
      FaithfulInstantiation.kron3 M B + FaithfulInstantiation.kron3 N B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [FaithfulInstantiation.kron3, add_mul]

private lemma kron3_smul_left_aux {n : Type*}
    (c : ℂ) (M : Matrix (Fin 3) (Fin 3) ℂ) (B : Matrix n n ℂ) :
    FaithfulInstantiation.kron3 (c • M) B = c • FaithfulInstantiation.kron3 M B := by
  ext ⟨i, r⟩ ⟨j, s⟩
  simp [FaithfulInstantiation.kron3, mul_assoc]

private lemma kron3_one_one {n : Type*} [DecidableEq n] :
    FaithfulInstantiation.kron3 (1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix n n ℂ) =
      (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) := by
  ext ⟨i, r⟩ ⟨j, s⟩
  by_cases h1 : i = j <;> by_cases h2 : r = s <;>
    simp [FaithfulInstantiation.kron3, Matrix.one_apply, h1, h2]

/-- Exact splitting `A(t) = A₀ ⊗ I + ΔA(t)` for all `t : ℝ`. -/
theorem paperBlockA_eq_kron_add_delta {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 : ℂ) (Y1 Y2 : Matrix n n ℂ) :
    paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2 =
      FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ) +
        paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;>
    simp [paperBlockA, paperDeltaA, blockDiag3, FaithfulInstantiation.kron3, A0Ref,
      Matrix.diagonal_apply, Matrix.one_apply]

/-- Exact splitting `B(t) = -(A₀ ⊗ I) + ΔB(t)` for all `t : ℝ`. -/
theorem paperBlockB_eq_neg_kron_sub_delta {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b3 d3 e3 : ℂ) (Y3 : Matrix n n ℂ) :
    paperBlockB t b3 d3 e3 Y3 =
      -(FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)) + paperDeltaB t b3 d3 e3 Y3 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  fin_cases i <;> fin_cases j <;>
    simp [paperBlockB, paperDeltaB, blockDiag3, FaithfulInstantiation.kron3, A0Ref,
      Matrix.diagonal_apply, Matrix.one_apply]
  ring

/-- Exact splitting `𝔇(R ⊗ I) = D₀ ⊗ I + Δ𝔇(R ⊗ I)` for all `t : ℝ`. -/
theorem paperDeformedD_at_RRef_eq_add_delta {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
      (FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)) =
      FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ) +
        paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
          (FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)) := by
  unfold paperDeformedD paperDeltaD
  rw [paperBlockA_eq_kron_add_delta, paperBlockB_eq_neg_kron_sub_delta]
  have hK_adj : (FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ))ᴴ =
      FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ) := by
    rw [kron3_conjTranspose_aux, RRef_hermitian, Matrix.conjTranspose_one]
  have hR_conj :
      FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ) *
        FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ) *
        (FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ))ᴴ =
      FaithfulInstantiation.kron3 C0Ref (1 : Matrix n n ℂ) := by
    rw [hK_adj, kron3_mul_aux, kron3_mul_aux, Matrix.mul_one, Matrix.mul_one]
    rfl
  have hD0 : FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ) =
      FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ) +
        FaithfulInstantiation.kron3 C0Ref (1 : Matrix n n ℂ) := by
    unfold D0Ref
    exact kron3_add_left_aux A0Ref C0Ref 1
  rw [hD0, ← hR_conj]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
  abel

/-- Exact unperturbed Gram spectral gap identity on `Fin 3 × n`:
`(D₀ ⊗ I)ᴴ (D₀ ⊗ I) - (27/13) I = -(23/13) (FRef ⊗ I)`. -/
theorem kron3_D0Ref_gram_sub_gamma_eq {n : Type*} [Fintype n] [DecidableEq n] :
    (FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ))ᴴ *
      FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ) -
      ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) =
      -((23 : ℂ) / 13) • FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ) := by
  rw [kron3_conjTranspose_aux, Matrix.conjTranspose_one, kron3_mul_aux, Matrix.mul_one,
    D0Ref_spectral_decomp, ← kron3_one_one, kron3_add_left_aux,
    kron3_smul_left_aux, kron3_smul_left_aux]
  have hEF : (1 : Matrix (Fin 3) (Fin 3) ℂ) = ERef + FRef := by
    unfold FRef; abel
  rw [hEF, kron3_add_left_aux, smul_add]
  ext ⟨i, r⟩ ⟨j, s⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Explicit `O(t²)` Frobenius norm bound for the physical degree-4 deformation polynomial
`paperMatF t η b d e Y`, valid for all `t : ℝ` and all `Y : Matrix n n ℂ`. -/
theorem frobNorm_paperMatF_le {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (η b d e : ℂ) (Y : Matrix n n ℂ) :
    frobNorm (paperMatF t η b d e Y) ≤
      (‖η‖ * ‖b‖ * frobNorm Y ^ 2 + (|t| / ‖d‖) * frobNorm Y +
        (t ^ 2 * ‖e‖ / ‖d‖) * frobNorm Y ^ 4) * t ^ 2 := by
  unfold paperMatF
  have h1 := frobNorm_add_le
    ((((t : ℂ) ^ 2) * η * b) • (Y * Y) + (((t : ℂ) ^ 3) / d) • Y)
    ((((t : ℂ) ^ 4) * e / d) • (Y * Y * Y * Y))
  have h2 := frobNorm_add_le
    ((((t : ℂ) ^ 2) * η * b) • (Y * Y))
    ((((t : ℂ) ^ 3) / d) • Y)
  have ht2 : ‖((t : ℂ) ^ 2)‖ = t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have ht3 : ‖((t : ℂ) ^ 3)‖ = |t| * t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, show |t| ^ 3 = |t| * |t| ^ 2 by ring,
      sq_abs]
  have ht4 : ‖((t : ℂ) ^ 4)‖ = t ^ 2 * t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, show |t| ^ 4 = |t| ^ 2 * |t| ^ 2 by ring,
      sq_abs]
  have hY_nn : 0 ≤ frobNorm Y := frobNorm_nonneg Y
  have hY2 : frobNorm (Y * Y) ≤ frobNorm Y ^ 2 := by
    simpa [sq] using frobNorm_mul_le_aux Y Y
  have hY4 : frobNorm (Y * Y * Y * Y) ≤ frobNorm Y ^ 4 := by
    have ha := frobNorm_mul_le_aux (Y * Y * Y) Y
    have hb := frobNorm_mul_le_aux (Y * Y) Y
    have hc : frobNorm (Y * Y * Y) ≤ frobNorm Y ^ 3 := by
      calc frobNorm (Y * Y * Y) ≤ frobNorm (Y * Y) * frobNorm Y := hb
        _ ≤ frobNorm Y ^ 2 * frobNorm Y := mul_le_mul_of_nonneg_right hY2 hY_nn
        _ = frobNorm Y ^ 3 := by ring
    calc frobNorm (Y * Y * Y * Y) ≤ frobNorm (Y * Y * Y) * frobNorm Y := ha
      _ ≤ frobNorm Y ^ 3 * frobNorm Y := mul_le_mul_of_nonneg_right hc hY_nn
      _ = frobNorm Y ^ 4 := by ring
  have hterm1 : frobNorm ((((t : ℂ) ^ 2) * η * b) • (Y * Y)) ≤
      (‖η‖ * ‖b‖ * frobNorm Y ^ 2) * t ^ 2 := by
    rw [frobNorm_smul, ← Complex.norm_def, norm_mul, norm_mul, ht2]
    have hmul := mul_le_mul_of_nonneg_left hY2 (by positivity : 0 ≤ t ^ 2 * ‖η‖ * ‖b‖)
    linarith only [hmul]
  have hterm2 : frobNorm ((((t : ℂ) ^ 3) / d) • Y) ≤ ((|t| / ‖d‖) * frobNorm Y) * t ^ 2 := by
    rw [frobNorm_smul, ← Complex.norm_def, norm_div, ht3]
    have hrew : |t| * t ^ 2 / ‖d‖ * frobNorm Y = |t| / ‖d‖ * frobNorm Y * t ^ 2 := by ring
    linarith only [hrew]
  have hterm3 : frobNorm ((((t : ℂ) ^ 4) * e / d) • (Y * Y * Y * Y)) ≤
      ((t ^ 2 * ‖e‖ / ‖d‖) * frobNorm Y ^ 4) * t ^ 2 := by
    rw [frobNorm_smul, ← Complex.norm_def, norm_div, norm_mul, ht4]
    have hnn : 0 ≤ t ^ 2 * t ^ 2 * ‖e‖ / ‖d‖ := by positivity
    have hmul := mul_le_mul_of_nonneg_left hY4 hnn
    have hrew : t ^ 2 * t ^ 2 * ‖e‖ / ‖d‖ * frobNorm Y ^ 4 =
        t ^ 2 * ‖e‖ / ‖d‖ * frobNorm Y ^ 4 * t ^ 2 := by ring
    linarith only [hmul, hrew]
  linarith only [h1, h2, hterm1, hterm2, hterm3]

private lemma frobNormSq_blockDiag3 {n : Type*} [Fintype n] [DecidableEq n]
    (M1 M2 M3 : Matrix n n ℂ) :
    frobNormSq (blockDiag3 M1 M2 M3) = frobNormSq M1 + frobNormSq M2 + frobNormSq M3 := by
  unfold frobNormSq
  rw [Fintype.sum_prod_type, Fin.sum_univ_three]
  have h0 : (∑ r : n, ∑ q : Fin 3 × n, Complex.normSq (blockDiag3 M1 M2 M3 (0, r) q)) =
      ∑ r : n, ∑ s : n, Complex.normSq (M1 r s) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [blockDiag3]
  have h1 : (∑ r : n, ∑ q : Fin 3 × n, Complex.normSq (blockDiag3 M1 M2 M3 (1, r) q)) =
      ∑ r : n, ∑ s : n, Complex.normSq (M2 r s) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [blockDiag3]
  have h2 : (∑ r : n, ∑ q : Fin 3 × n, Complex.normSq (blockDiag3 M1 M2 M3 (2, r) q)) =
      ∑ r : n, ∑ s : n, Complex.normSq (M3 r s) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fintype.sum_prod_type, Fin.sum_univ_three]
    simp [blockDiag3]
  rw [h0, h1, h2]

/-- Explicit Frobenius norm bounds on `paperDeltaA` and `paperDeltaB` in terms of `paperMatF`. -/
theorem frobNorm_paperDeltaA_and_B_le {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    frobNorm (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤
      frobNorm (paperMatF t eta1Ref b1 d1 e1 Y1) + frobNorm (paperMatF t eta2Ref b2 d2 e2 Y2) ∧
    frobNorm (paperDeltaB t b3 d3 e3 Y3) = frobNorm (paperMatF t eta1Ref b3 d3 e3 Y3) := by
  constructor
  · unfold paperDeltaA frobNorm
    rw [frobNormSq_blockDiag3]
    have h0 : frobNormSq (0 : Matrix n n ℂ) = 0 := by simp [frobNormSq]
    rw [h0, add_zero]
    rw [Real.sqrt_le_iff]
    refine ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
    have hsq1 : Real.sqrt (frobNormSq (paperMatF t eta1Ref b1 d1 e1 Y1)) ^ 2 =
        frobNormSq (paperMatF t eta1Ref b1 d1 e1 Y1) := Real.sq_sqrt (frobNormSq_nonneg _)
    have hsq2 : Real.sqrt (frobNormSq (paperMatF t eta2Ref b2 d2 e2 Y2)) ^ 2 =
        frobNormSq (paperMatF t eta2Ref b2 d2 e2 Y2) := Real.sq_sqrt (frobNormSq_nonneg _)
    have hprod : 0 ≤ 2 * Real.sqrt (frobNormSq (paperMatF t eta1Ref b1 d1 e1 Y1)) *
        Real.sqrt (frobNormSq (paperMatF t eta2Ref b2 d2 e2 Y2)) := by positivity
    nlinarith only [hsq1, hsq2, hprod]
  · unfold paperDeltaB
    have hneg : -(blockDiag3 (paperMatF t eta1Ref b3 d3 e3 Y3) (0 : Matrix n n ℂ)
        (0 : Matrix n n ℂ)) =
        (-1 : ℂ) • blockDiag3 (paperMatF t eta1Ref b3 d3 e3 Y3) (0 : Matrix n n ℂ)
        (0 : Matrix n n ℂ) := by simp
    rw [hneg, frobNorm_smul, ← Complex.norm_def]
    simp only [norm_neg, norm_one, one_mul]
    unfold frobNorm
    rw [frobNormSq_blockDiag3]
    have h0 : frobNormSq (0 : Matrix n n ℂ) = 0 := by simp [frobNormSq]
    rw [h0, add_zero, add_zero]

/-- Exact physical Gram operator perturbation identity and Frobenius norm bound at `K = RRef ⊗ I`:
`𝔇(R⊗I)ᴴ 𝔇(R⊗I) - (27/13) I = -(23/13) (FRef ⊗ I) + (D₀⊗I)ᴴ Δ𝔇 + Δ𝔇ᴴ (D₀⊗I) + Δ𝔇ᴴ Δ𝔇`,
with `frobNorm ((D₀⊗I)ᴴ Δ𝔇 + Δ𝔇ᴴ (D₀⊗I) + Δ𝔇ᴴ Δ𝔇) ≤ 2 ‖D₀⊗I‖_F ‖Δ𝔇‖_F + ‖Δ𝔇‖_F²`. -/
theorem paperDeformedD_gram_sub_unperturbed_eq {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let Dt := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    Dtᴴ * Dt - ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) =
      -((23 : ℂ) / 13) • FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ) +
        (D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ) ∧
    frobNorm (D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ) ≤
      2 * frobNorm D0 * frobNorm Δ + frobNorm Δ ^ 2 := by
  intro K0 D0 Δ Dt
  have hsplit : Dt = D0 + Δ := paperDeformedD_at_RRef_eq_add_delta t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
  constructor
  · have hgram : Dtᴴ * Dt = D0ᴴ * D0 + (D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ) := by
      rw [hsplit, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
      abel
    rw [hgram]
    have hbase := kron3_D0Ref_gram_sub_gamma_eq (n := n)
    have hrew : D0ᴴ * D0 + (D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ) -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) =
        (D0ᴴ * D0 - ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)) +
          (D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ) := by abel
    rw [hrew, hbase]
  · have h1 := frobNorm_add_le (D0ᴴ * Δ + Δᴴ * D0) (Δᴴ * Δ)
    have h2 := frobNorm_add_le (D0ᴴ * Δ) (Δᴴ * D0)
    have h3 := frobNorm_mul_le_aux D0ᴴ Δ
    have h4 := frobNorm_mul_le_aux Δᴴ D0
    have h5 := frobNorm_mul_le_aux Δᴴ Δ
    have hD0_adj : frobNorm D0ᴴ = frobNorm D0 := by
      unfold frobNorm; rw [frobNormSq_conjTranspose]
    have hΔ_adj : frobNorm Δᴴ = frobNorm Δ := by
      unfold frobNorm; rw [frobNormSq_conjTranspose]
    rw [hD0_adj] at h3
    rw [hΔ_adj] at h4 h5
    nlinarith only [h1, h2, h3, h4, h5]

/-!
## Part 2: Concrete `matExp` Geodesic Taylor Bounds on `G_t(K) - G_0(K)` with Explicit `C_2`
-/

/-- Exact Hermitian-weight Gram trace decomposition for `𝔇(K) = A - K B Kᴴ` with `Wᴴ = W` and
unitary `K` (`Kᴴ K = 1`):
`Re Tr(W (A - K B Kᴴ)ᴴ (A - K B Kᴴ)) = Re Tr(W Aᴴ A) + Re Tr(W K (Bᴴ B) Kᴴ) - 2 Re Tr((W Aᴴ) K B Kᴴ)`. -/
theorem re_trace_mul_herm_gram_eq {m : Type*} [Fintype m] [DecidableEq m]
    (W A B K : Matrix m m ℂ) (hW : Wᴴ = W) (hK : Kᴴ * K = 1) :
    ((W * ((A - K * B * Kᴴ)ᴴ * (A - K * B * Kᴴ))).trace).re =
      ((W * (Aᴴ * A)).trace).re +
        ((W * (K * (Bᴴ * B) * Kᴴ)).trace).re -
        2 * (((W * Aᴴ) * (K * B * Kᴴ)).trace).re := by
  set C : Matrix m m ℂ := K * B * Kᴴ
  have hC_adj : Cᴴ = K * Bᴴ * Kᴴ := by
    simp only [C, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hCC : Cᴴ * C = K * (Bᴴ * B) * Kᴴ := by
    rw [hC_adj]
    calc (K * Bᴴ * Kᴴ) * (K * B * Kᴴ)
        = K * Bᴴ * (Kᴴ * K) * B * Kᴴ := by simp only [Matrix.mul_assoc]
      _ = K * (Bᴴ * B) * Kᴴ := by rw [hK]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have hexp : W * ((A - C)ᴴ * (A - C)) =
      W * (Aᴴ * A) + W * (Cᴴ * C) - (W * Aᴴ) * C - W * (Cᴴ * A) := by
    simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hcross : ((W * (Cᴴ * A)).trace).re = (((W * Aᴴ) * C).trace).re := by
    have hM : (((W * Aᴴ) * C)ᴴ).trace = (W * (Cᴴ * A)).trace := by
      have hadj : ((W * Aᴴ) * C)ᴴ = (Cᴴ * A) * W := by
        simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hW,
          Matrix.mul_assoc]
      rw [hadj, Matrix.trace_mul_comm]
    rw [← hM, Matrix.trace_conjTranspose]
    simp
  rw [hexp, hCC, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_add]
  simp only [Complex.sub_re, Complex.add_re]
  linarith only [hcross]

/-- Concrete second-order geodesic Taylor remainder bound for `G(K) = Re Tr(W 𝔇(K)ᴴ 𝔇(K))`
along `K(s) = matExp Z s * U₀` (`Zᴴ = -Z`, `U₀` unitary), derived directly from
`concrete_matExp_geodesic_taylor` with explicit constant
`2 ‖W‖_F ‖Bᴴ B‖_F + 4 ‖W Aᴴ‖_F ‖B‖_F`. -/
theorem concrete_gram_geodesic_second_order_taylor {m : Type*} [Fintype m] [DecidableEq m]
    (W A B Z U₀ : Matrix m m ℂ) (r : ℝ)
    (hW : Wᴴ = W) (hZ : Zᴴ = -Z) (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1) :
    let K := fun s => matExp Z s * U₀
    let G := fun U : Matrix m m ℂ => ((W * ((A - U * B * Uᴴ)ᴴ * (A - U * B * Uᴴ))).trace).re
    let G' :=
      ((W * (Z * (U₀ * (Bᴴ * B) * U₀ᴴ) - (U₀ * (Bᴴ * B) * U₀ᴴ) * Z)).trace).re -
      2 * (((W * Aᴴ) * (Z * (U₀ * B * U₀ᴴ) - (U₀ * B * U₀ᴴ) * Z)).trace).re
    |G (K r) - G U₀ - r * G'| ≤
      (2 * frobNorm W * frobNorm (Bᴴ * B) + 4 * frobNorm (W * Aᴴ) * frobNorm B) *
        frobNorm Z ^ 2 * r ^ 2 := by
  intro K G G'
  have hKr_unit : (K r)ᴴ * K r = 1 := by
    have hE := (matExp_unitary hZ r).1
    dsimp only [K]
    calc (matExp Z r * U₀)ᴴ * (matExp Z r * U₀)
        = U₀ᴴ * ((matExp Z r)ᴴ * matExp Z r) * U₀ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE, Matrix.mul_one, hU₀1]
  have hGKr := re_trace_mul_herm_gram_eq W A B (K r) hW hKr_unit
  have hGU0 := re_trace_mul_herm_gram_eq W A B U₀ hW hU₀1
  have hT1 := concrete_matExp_geodesic_taylor (A := W) (B := Bᴴ * B) (Z := Z) (U₀ := U₀)
    r hZ hU₀1 hU₀2
  have hT2 := concrete_matExp_geodesic_taylor (A := W * Aᴴ) (B := B) (Z := Z) (U₀ := U₀)
    r hZ hU₀1 hU₀2
  dsimp only [G, G'] at hGKr hGU0 ⊢
  dsimp only at hT1 hT2
  have hdiff :
      ((W * ((A - K r * B * (K r)ᴴ)ᴴ * (A - K r * B * (K r)ᴴ))).trace).re -
        ((W * ((A - U₀ * B * U₀ᴴ)ᴴ * (A - U₀ * B * U₀ᴴ))).trace).re -
        r * (((W * (Z * (U₀ * (Bᴴ * B) * U₀ᴴ) - (U₀ * (Bᴴ * B) * U₀ᴴ) * Z)).trace).re -
          2 * (((W * Aᴴ) * (Z * (U₀ * B * U₀ᴴ) - (U₀ * B * U₀ᴴ) * Z)).trace).re) =
      (((W * (K r * (Bᴴ * B) * (K r)ᴴ)).trace).re -
        ((W * (U₀ * (Bᴴ * B) * U₀ᴴ)).trace).re -
        r * ((W * (Z * (U₀ * (Bᴴ * B) * U₀ᴴ) - (U₀ * (Bᴴ * B) * U₀ᴴ) * Z)).trace).re) -
      2 * ((((W * Aᴴ) * (K r * B * (K r)ᴴ)).trace).re -
        (((W * Aᴴ) * (U₀ * B * U₀ᴴ)).trace).re -
        r * (((W * Aᴴ) * (Z * (U₀ * B * U₀ᴴ) - (U₀ * B * U₀ᴴ) * Z)).trace).re) := by
    linarith only [hGKr, hGU0]
  rw [hdiff]
  have htri : ∀ x y : ℝ, |x - 2 * y| ≤ |x| + 2 * |y| := fun x y => by
    calc |x - 2 * y| = |x + -(2 * y)| := by ring_nf
      _ ≤ |x| + |-(2 * y)| := abs_add_le _ _
      _ = |x| + 2 * |y| := by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans (htri _ _) ?_
  linarith only [hT1, hT2]

/-- Exact difference decomposition of `G_t(K) - G_0(K)` isolating `W_t - W_0`, `B_t - B_0`,
`B_tᴴ B_t - B_0ᴴ B_0`, and `W_t A_tᴴ - W_0 A_0ᴴ` in every `K`-dependent term. -/
theorem re_trace_diff_gram_eq {m : Type*} [Fintype m] [DecidableEq m]
    (Wt At Bt W0 A0 B0 K : Matrix m m ℂ)
    (hWt : Wtᴴ = Wt) (hW0 : W0ᴴ = W0) (hK : Kᴴ * K = 1) :
    ((Wt * ((At - K * Bt * Kᴴ)ᴴ * (At - K * Bt * Kᴴ))).trace).re -
      ((W0 * ((A0 - K * B0 * Kᴴ)ᴴ * (A0 - K * B0 * Kᴴ))).trace).re =
      (((Wt * (Atᴴ * At)).trace).re - ((W0 * (A0ᴴ * A0)).trace).re) +
        ((Wt * (K * (Btᴴ * Bt - B0ᴴ * B0) * Kᴴ)).trace).re +
        (((Wt - W0) * (K * (B0ᴴ * B0) * Kᴴ)).trace).re -
        2 * (((Wt * Atᴴ) * (K * (Bt - B0) * Kᴴ)).trace).re -
        2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (K * B0 * Kᴴ)).trace).re := by
  have ht := re_trace_mul_herm_gram_eq Wt At Bt K hWt hK
  have h0 := re_trace_mul_herm_gram_eq W0 A0 B0 K hW0 hK
  have hB_split :
      Wt * (K * (Btᴴ * Bt) * Kᴴ) - W0 * (K * (B0ᴴ * B0) * Kᴴ) =
        Wt * (K * (Btᴴ * Bt - B0ᴴ * B0) * Kᴴ) + (Wt - W0) * (K * (B0ᴴ * B0) * Kᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hAB_split :
      (Wt * Atᴴ) * (K * Bt * Kᴴ) - (W0 * A0ᴴ) * (K * B0 * Kᴴ) =
        (Wt * Atᴴ) * (K * (Bt - B0) * Kᴴ) + (Wt * Atᴴ - W0 * A0ᴴ) * (K * B0 * Kᴴ) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hB_re :
      ((Wt * (K * (Btᴴ * Bt) * Kᴴ)).trace).re - ((W0 * (K * (B0ᴴ * B0) * Kᴴ)).trace).re =
        ((Wt * (K * (Btᴴ * Bt - B0ᴴ * B0) * Kᴴ)).trace).re +
          (((Wt - W0) * (K * (B0ᴴ * B0) * Kᴴ)).trace).re := by
    have htr := congrArg (fun M => (Matrix.trace M).re) hB_split
    simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re] at htr
    exact htr
  have hAB_re :
      (((Wt * Atᴴ) * (K * Bt * Kᴴ)).trace).re - (((W0 * A0ᴴ) * (K * B0 * Kᴴ)).trace).re =
        (((Wt * Atᴴ) * (K * (Bt - B0) * Kᴴ)).trace).re +
          (((Wt * Atᴴ - W0 * A0ᴴ) * (K * B0 * Kᴴ)).trace).re := by
    have htr := congrArg (fun M => (Matrix.trace M).re) hAB_split
    simp only [Matrix.trace_sub, Matrix.trace_add, Complex.sub_re, Complex.add_re] at htr
    exact htr
  linarith only [ht, h0, hB_re, hAB_re]

/-- Concrete second-order geodesic Taylor bound for `G_t(K) - G_0(K)` along `K(s) = matExp Z s * U₀`
with an **explicit closed-form Hessian constant `C2_expl`** built solely from perturbation
differences `W_t - W_0`, `B_t - B_0`, `B_tᴴ B_t - B_0ᴴ B_0`, and `W_t A_tᴴ - W_0 A_0ᴴ`. -/
theorem concrete_diff_gram_geodesic_taylor_explicit_C2 {m : Type*} [Fintype m] [DecidableEq m]
    (Wt At Bt W0 A0 B0 Z U₀ : Matrix m m ℂ) (r : ℝ)
    (hWt : Wtᴴ = Wt) (hW0 : W0ᴴ = W0)
    (hZ : Zᴴ = -Z) (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1) :
    let K := fun s => matExp Z s * U₀
    let Gt := fun U : Matrix m m ℂ => ((Wt * ((At - U * Bt * Uᴴ)ᴴ * (At - U * Bt * Uᴴ))).trace).re
    let G0 := fun U : Matrix m m ℂ => ((W0 * ((A0 - U * B0 * Uᴴ)ᴴ * (A0 - U * B0 * Uᴴ))).trace).re
    let Ddiff :=
      ((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re
    let C2_expl :=
      2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0
    |(Gt (K r) - G0 (K r)) - (Gt U₀ - G0 U₀) - r * Ddiff| ≤
      C2_expl * frobNorm Z ^ 2 * r ^ 2 := by
  intro K Gt G0 Ddiff C2_expl
  have hKr_unit : (K r)ᴴ * K r = 1 := by
    have hE := (matExp_unitary hZ r).1
    dsimp only [K]
    calc (matExp Z r * U₀)ᴴ * (matExp Z r * U₀)
        = U₀ᴴ * ((matExp Z r)ᴴ * matExp Z r) * U₀ := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hE, Matrix.mul_one, hU₀1]
  have hKr := re_trace_diff_gram_eq Wt At Bt W0 A0 B0 (K r) hWt hW0 hKr_unit
  have hU0 := re_trace_diff_gram_eq Wt At Bt W0 A0 B0 U₀ hWt hW0 hU₀1
  have hT1 := concrete_matExp_geodesic_taylor (A := Wt) (B := Btᴴ * Bt - B0ᴴ * B0)
    (Z := Z) (U₀ := U₀) r hZ hU₀1 hU₀2
  have hT2 := concrete_matExp_geodesic_taylor (A := Wt - W0) (B := B0ᴴ * B0)
    (Z := Z) (U₀ := U₀) r hZ hU₀1 hU₀2
  have hT3 := concrete_matExp_geodesic_taylor (A := Wt * Atᴴ) (B := Bt - B0)
    (Z := Z) (U₀ := U₀) r hZ hU₀1 hU₀2
  have hT4 := concrete_matExp_geodesic_taylor (A := Wt * Atᴴ - W0 * A0ᴴ) (B := B0)
    (Z := Z) (U₀ := U₀) r hZ hU₀1 hU₀2
  dsimp only [Gt, G0, Ddiff, C2_expl] at hKr hU0 ⊢
  dsimp only at hT1 hT2 hT3 hT4
  set e1 := ((Wt * (K r * (Btᴴ * Bt - B0ᴴ * B0) * (K r)ᴴ)).trace).re -
    ((Wt * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ)).trace).re -
    r * ((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
      (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re
  set e2 := (((Wt - W0) * (K r * (B0ᴴ * B0) * (K r)ᴴ)).trace).re -
    (((Wt - W0) * (U₀ * (B0ᴴ * B0) * U₀ᴴ)).trace).re -
    r * (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re
  set e3 := (((Wt * Atᴴ) * (K r * (Bt - B0) * (K r)ᴴ)).trace).re -
    (((Wt * Atᴴ) * (U₀ * (Bt - B0) * U₀ᴴ)).trace).re -
    r * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re
  set e4 := (((Wt * Atᴴ - W0 * A0ᴴ) * (K r * B0 * (K r)ᴴ)).trace).re -
    (((Wt * Atᴴ - W0 * A0ᴴ) * (U₀ * B0 * U₀ᴴ)).trace).re -
    r * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re
  have hsum :
      (((Wt * ((At - K r * Bt * (K r)ᴴ)ᴴ * (At - K r * Bt * (K r)ᴴ))).trace).re -
        ((W0 * ((A0 - K r * B0 * (K r)ᴴ)ᴴ * (A0 - K r * B0 * (K r)ᴴ))).trace).re) -
      (((Wt * ((At - U₀ * Bt * U₀ᴴ)ᴴ * (At - U₀ * Bt * U₀ᴴ))).trace).re -
        ((W0 * ((A0 - U₀ * B0 * U₀ᴴ)ᴴ * (A0 - U₀ * B0 * U₀ᴴ))).trace).re) -
      r * (((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
        (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
        2 * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
        2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re) =
      e1 + e2 - 2 * e3 - 2 * e4 := by
    dsimp only [e1, e2, e3, e4]
    linarith only [hKr, hU0]
  rw [hsum]
  have htri : |e1 + e2 - 2 * e3 - 2 * e4| ≤ |e1| + |e2| + 2 * |e3| + 2 * |e4| := by
    have h1 := abs_add_le (e1 + e2) (-(2 * e3) + -(2 * e4))
    have h2 := abs_add_le e1 e2
    have h3 := abs_add_le (-(2 * e3)) (-(2 * e4))
    have h4 : |-(2 * e3)| = 2 * |e3| := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h5 : |-(2 * e4)| = 2 * |e4| := by
      rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have heq : e1 + e2 - 2 * e3 - 2 * e4 = (e1 + e2) + (-(2 * e3) + -(2 * e4)) := by ring
    rw [heq]
    linarith only [h1, h2, h3, h4, h5]
  linarith only [htri, hT1, hT2, hT3, hT4]

/-- Explicit `O(t²)` upper bound on the closed-form geodesic Hessian constant `C2_expl` whenever
`‖W_t - W_0‖_F ≤ C_W t²`, `‖A_t - A_0‖_F ≤ C_A t²`, `‖B_t - B_0‖_F ≤ C_B t²`. -/
theorem concrete_diff_gram_geodesic_taylor_O_t2 {m : Type*} [Fintype m] [DecidableEq m]
    (Wt At Bt W0 A0 B0 : Matrix m m ℂ) (t MW MA MB CW CA CB : ℝ)
    (hMW : frobNorm Wt ≤ MW) (hMAt : frobNorm At ≤ MA) (hMA0 : frobNorm A0 ≤ MA)
    (hMBt : frobNorm Bt ≤ MB) (hMB0 : frobNorm B0 ≤ MB)
    (hCW : frobNorm (Wt - W0) ≤ CW * t ^ 2)
    (hCA : frobNorm (At - A0) ≤ CA * t ^ 2)
    (hCB : frobNorm (Bt - B0) ≤ CB * t ^ 2) :
    2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤
      (4 * MW * MB * CB + 2 * MB ^ 2 * CW + 4 * MW * MA * CB +
        4 * MB * (MW * CA + MA * CW)) * t ^ 2 := by
  have hMW_nn : 0 ≤ MW := le_trans (frobNorm_nonneg Wt) hMW
  have hMA_nn : 0 ≤ MA := le_trans (frobNorm_nonneg At) hMAt
  have hMB_nn : 0 ≤ MB := le_trans (frobNorm_nonneg Bt) hMBt
  have hBt_adj : frobNorm Btᴴ = frobNorm Bt := by
    unfold frobNorm; rw [frobNormSq_conjTranspose]
  have hB0_adj : frobNorm B0ᴴ = frobNorm B0 := by
    unfold frobNorm; rw [frobNormSq_conjTranspose]
  have hAt_adj : frobNorm Atᴴ = frobNorm At := by
    unfold frobNorm; rw [frobNormSq_conjTranspose]
  have hA0_adj : frobNorm A0ᴴ = frobNorm A0 := by
    unfold frobNorm; rw [frobNormSq_conjTranspose]
  have hdB_adj : frobNorm (Btᴴ - B0ᴴ) = frobNorm (Bt - B0) := by
    rw [← Matrix.conjTranspose_sub]; unfold frobNorm; rw [frobNormSq_conjTranspose]
  have hdA_adj : frobNorm (Atᴴ - A0ᴴ) = frobNorm (At - A0) := by
    rw [← Matrix.conjTranspose_sub]; unfold frobNorm; rw [frobNormSq_conjTranspose]
  have hBB_diff : frobNorm (Btᴴ * Bt - B0ᴴ * B0) ≤ 2 * MB * (CB * t ^ 2) := by
    have hsplit : Btᴴ * Bt - B0ᴴ * B0 = Btᴴ * (Bt - B0) + (Btᴴ - B0ᴴ) * B0 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    have h1 := frobNorm_add_le (Btᴴ * (Bt - B0)) ((Btᴴ - B0ᴴ) * B0)
    have h2 := frobNorm_mul_le_aux Btᴴ (Bt - B0)
    have h3 := frobNorm_mul_le_aux (Btᴴ - B0ᴴ) B0
    rw [hBt_adj] at h2
    rw [hdB_adj] at h3
    have h4 : frobNorm Bt * frobNorm (Bt - B0) ≤ MB * (CB * t ^ 2) :=
      mul_le_mul hMBt hCB (frobNorm_nonneg _) hMB_nn
    have h5 : frobNorm (Bt - B0) * frobNorm B0 ≤ (CB * t ^ 2) * MB :=
      mul_le_mul hCB hMB0 (frobNorm_nonneg _) (le_trans (frobNorm_nonneg _) hCB)
    linarith only [h1, h2, h3, h4, h5]
  have hB0sq : frobNorm (B0ᴴ * B0) ≤ MB ^ 2 := by
    have h1 := frobNorm_mul_le_aux B0ᴴ B0
    rw [hB0_adj] at h1
    have h2 : frobNorm B0 * frobNorm B0 ≤ MB * MB :=
      mul_le_mul hMB0 hMB0 (frobNorm_nonneg _) hMB_nn
    nlinarith only [h1, h2]
  have hWA : frobNorm (Wt * Atᴴ) ≤ MW * MA := by
    have h1 := frobNorm_mul_le_aux Wt Atᴴ
    rw [hAt_adj] at h1
    have h2 := mul_le_mul hMW hMAt (frobNorm_nonneg _) hMW_nn
    linarith only [h1, h2]
  have hWA_diff : frobNorm (Wt * Atᴴ - W0 * A0ᴴ) ≤ (MW * CA + MA * CW) * t ^ 2 := by
    have hsplit : Wt * Atᴴ - W0 * A0ᴴ = Wt * (Atᴴ - A0ᴴ) + (Wt - W0) * A0ᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    have h1 := frobNorm_add_le (Wt * (Atᴴ - A0ᴴ)) ((Wt - W0) * A0ᴴ)
    have h2 := frobNorm_mul_le_aux Wt (Atᴴ - A0ᴴ)
    have h3 := frobNorm_mul_le_aux (Wt - W0) A0ᴴ
    rw [hdA_adj] at h2
    rw [hA0_adj] at h3
    have h4 : frobNorm Wt * frobNorm (At - A0) ≤ MW * (CA * t ^ 2) :=
      mul_le_mul hMW hCA (frobNorm_nonneg _) hMW_nn
    have h5 : frobNorm (Wt - W0) * frobNorm A0 ≤ (CW * t ^ 2) * MA :=
      mul_le_mul hCW hMA0 (frobNorm_nonneg _) (le_trans (frobNorm_nonneg _) hCW)
    linarith only [h1, h2, h3, h4, h5]
  have ht1 : 2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) ≤ 4 * MW * MB * CB * t ^ 2 := by
    have hmul := mul_le_mul hMW hBB_diff (frobNorm_nonneg _) hMW_nn
    linarith only [hmul]
  have ht2 : 2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) ≤ 2 * MB ^ 2 * CW * t ^ 2 := by
    have hmul := mul_le_mul hCW hB0sq (frobNorm_nonneg _) (le_trans (frobNorm_nonneg _) hCW)
    linarith only [hmul]
  have ht3 : 4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) ≤ 4 * MW * MA * CB * t ^ 2 := by
    have hmul := mul_le_mul hWA hCB (frobNorm_nonneg _) (mul_nonneg hMW_nn hMA_nn)
    linarith only [hmul]
  have ht4 : 4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤
      4 * MB * (MW * CA + MA * CW) * t ^ 2 := by
    have hmul := mul_le_mul hWA_diff hMB0 (frobNorm_nonneg _)
      (le_trans (frobNorm_nonneg _) hWA_diff)
    linarith only [hmul]
  linarith only [ht1, ht2, ht3, ht4]

/-- **Section 5.3 `eq:coerce` Derived Directly from Concrete `matExp` Geodesic Taylor Bounds**:
wires `concrete_diff_gram_geodesic_taylor_explicit_C2` (eliminating abstract `C_2` and `hTaylor`)
together with the first-derivative gradient bound `eq:grad`, center bound `eq:center`, and
unperturbed rigidity `eq:rigid` directly into `G_t(K(r)) ≥ (c_center / 2) t⁴ D² + (2 c_0 / 9) r²`. -/
theorem section5_3_eq_coerce_from_concrete_geodesic_taylor {m : Type*} [Fintype m] [DecidableEq m]
    (Wt At Bt W0 A0 B0 Z U₀ : Matrix m m ℂ)
    (t r a Dsq c_center c0 Cg : ℝ)
    (hWt : Wtᴴ = Wt) (hW0 : W0ᴴ = W0)
    (hZ : Zᴴ = -Z) (hZ_norm : frobNorm Z ≤ 1)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (_ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hcenter : c_center * t ^ 4 * Dsq ≤
      ((Wt * ((At - U₀ * Bt * U₀ᴴ)ᴴ * (At - U₀ * Bt * U₀ᴴ))).trace).re -
        ((W0 * ((A0 - U₀ * B0 * U₀ᴴ)ᴴ * (A0 - U₀ * B0 * U₀ᴴ))).trace).re)
    (hgrad :
      |((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
      Cg * t ^ 3 * Real.sqrt Dsq)
    (hrigid : c0 * a ^ 2 ≤
      ((W0 * ((A0 - (matExp Z r * U₀) * B0 * (matExp Z r * U₀)ᴴ)ᴴ *
        (A0 - (matExp Z r * U₀) * B0 * (matExp Z r * U₀)ᴴ))).trace).re)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (hC2_small :
      2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤ c0 / 9)
    (hCg_small : Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9)) :
    let K := matExp Z r * U₀
    ((Wt * ((At - K * Bt * Kᴴ)ᴴ * (At - K * Bt * Kᴴ))).trace).re ≥
      (c_center / 2) * t ^ 4 * Dsq + (2 * c0 / 9) * r ^ 2 := by
  intro K
  have htay := concrete_diff_gram_geodesic_taylor_explicit_C2 Wt At Bt W0 A0 B0 Z U₀ r
    hWt hW0 hZ hU₀1 hU₀2
  dsimp only at htay
  set GtK := ((Wt * ((At - K * Bt * Kᴴ)ᴴ * (At - K * Bt * Kᴴ))).trace).re
  set G0K := ((W0 * ((A0 - K * B0 * Kᴴ)ᴴ * (A0 - K * B0 * Kᴴ))).trace).re
  set Gt0 := ((Wt * ((At - U₀ * Bt * U₀ᴴ)ᴴ * (At - U₀ * Bt * U₀ᴴ))).trace).re
  set G00 := ((W0 * ((A0 - U₀ * B0 * U₀ᴴ)ᴴ * (A0 - U₀ * B0 * U₀ᴴ))).trace).re
  set Ddiff :=
    ((Wt * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
      (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
    (((Wt - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
    2 * (((Wt * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
    2 * (((Wt * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re
  set C2_expl :=
    2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
    2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
    4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
    4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0
  have hZ2_le : frobNorm Z ^ 2 ≤ 1 := by
    have hnn := frobNorm_nonneg Z
    nlinarith only [hZ_norm, hnn]
  have hC2_nn : 0 ≤ C2_expl := by
    have := frobNorm_nonneg Wt
    have := frobNorm_nonneg (Btᴴ * Bt - B0ᴴ * B0)
    have := frobNorm_nonneg (Wt - W0)
    have := frobNorm_nonneg (B0ᴴ * B0)
    have := frobNorm_nonneg (Wt * Atᴴ)
    have := frobNorm_nonneg (Bt - B0)
    have := frobNorm_nonneg (Wt * Atᴴ - W0 * A0ᴴ)
    have := frobNorm_nonneg B0
    positivity
  have hC2_bound : C2_expl * frobNorm Z ^ 2 * r ^ 2 ≤ (c0 / 9) * r ^ 2 := by
    have h1 : C2_expl * frobNorm Z ^ 2 ≤ C2_expl := by
      have := mul_le_mul_of_nonneg_left hZ2_le hC2_nn
      linarith only [this]
    exact mul_le_mul_of_nonneg_right (le_trans h1 hC2_small) (sq_nonneg r)
  have hgrad_r : |r * Ddiff| ≤ Cg * t ^ 3 * Real.sqrt Dsq * r := by
    rw [abs_mul, abs_of_nonneg hr]
    have hm := mul_le_mul_of_nonneg_left hgrad hr
    linarith only [hm]
  have htay_lb : GtK - G0K ≥ (Gt0 - G00) - Cg * t ^ 3 * Real.sqrt Dsq * r - (c0 / 9) * r ^ 2 := by
    have h1 := neg_abs_le ((GtK - G0K) - (Gt0 - G00) - r * Ddiff)
    have h2 := neg_abs_le (r * Ddiff)
    linarith only [htay, h1, h2, hgrad_r, hC2_bound]
  have ha_ge : (4 / 9 : ℝ) * c0 * r ^ 2 ≤ G0K := by
    have hr2 : r ^ 2 ≤ (9 / 4 : ℝ) * a ^ 2 := by nlinarith only [hnear, hr]
    nlinarith only [hrigid, hr2, hc0]
  -- Young's inequality: Cg * t^3 * √Dsq * r ≤ (c0 / 9) * r^2 + (c_center / 2) * t^4 * Dsq
  have hyoung : Cg * t ^ 3 * Real.sqrt Dsq * r ≤
      (c0 / 9) * r ^ 2 + (c_center / 2) * t ^ 4 * Dsq := by
    have hD_sq : Real.sqrt Dsq ^ 2 = Dsq := Real.sq_sqrt hD_nn
    have hpos4 : 0 < 4 * (c0 / 9) := by linarith only [hc0]
    have h1 : Cg * t ^ 3 * Real.sqrt Dsq * r ≤
        (c0 / 9) * r ^ 2 + Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9)) := by
      have hsq' : 0 ≤ (2 * (c0 / 9) * r - Cg * t ^ 3 * Real.sqrt Dsq) ^ 2 := sq_nonneg _
      have hexp : (2 * (c0 / 9) * r - Cg * t ^ 3 * Real.sqrt Dsq) ^ 2 =
          4 * (c0 / 9) ^ 2 * r ^ 2 - 4 * (c0 / 9) * (Cg * t ^ 3 * Real.sqrt Dsq * r) +
            Cg ^ 2 * t ^ 6 * (Real.sqrt Dsq) ^ 2 := by ring
      rw [hD_sq] at hexp
      have hcancel : 4 * (c0 / 9) * (Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9))) =
          Cg ^ 2 * t ^ 6 * Dsq := mul_div_cancel₀ _ hpos4.ne'
      have hineq : 4 * (c0 / 9) * (Cg * t ^ 3 * Real.sqrt Dsq * r) ≤
          4 * (c0 / 9) * ((c0 / 9) * r ^ 2 + Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9))) := by
        nlinarith only [hsq', hexp, hcancel]
      exact le_of_mul_le_mul_left hineq hpos4
    have h2 : Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9)) ≤ (c_center / 2) * t ^ 4 * Dsq := by
      rw [div_le_iff₀ hpos4]
      have ht4_nn : 0 ≤ t ^ 4 := by positivity
      have hmul := mul_le_mul_of_nonneg_right hCg_small (mul_nonneg ht4_nn hD_nn)
      have hpow : Cg ^ 2 * t ^ 6 * Dsq = Cg ^ 2 * t ^ 2 * (t ^ 4 * Dsq) := by ring
      have hnn : 0 ≤ (c_center / 2) * (c0 / 9) * (t ^ 4 * Dsq) := by positivity
      have hle4 : (c_center / 2) * (c0 / 9) * (t ^ 4 * Dsq) ≤
          (c_center / 2) * t ^ 4 * Dsq * (4 * (c0 / 9)) := by
        linarith only [hnn]
      linarith only [hmul, hpow, hle4]
    linarith only [h1, h2]
  linarith only [htay_lb, hcenter, ha_ge, hyoung]

/-!
## Part 3: Exact `WordSeries` Realization of `paperMatF`, Full Infinite-Series `WordSeries`
`eq:center` / `eq:coerce`, & Unified Theorem 1 + Theorem 2 Bridge
-/

/-- Concrete `WordSeries` (`Word3 → ℂ`) realizing the physical degree-4 deformation polynomial
`paperMatF t η b d e (Y j)` inside the free-word Banach algebra `ℓ¹_R`. -/
noncomputable def paperWordF (j : Fin 3) (t : ℝ) (η b d e : ℂ) : Word3 → ℂ :=
  fun w =>
    if w = [j, j] then ((t : ℂ) ^ 2) * η * b
    else if w = [j] then ((t : ℂ) ^ 3) / d
    else if w = [j, j, j, j] then ((t : ℂ) ^ 4) * e / d
    else 0

private def paperWordFSupp (j : Fin 3) : Finset Word3 :=
  {[j, j], [j], [j, j, j, j]}

private lemma paperWordF_eq_zero_of_not_mem (j : Fin 3) (t : ℝ) (η b d e : ℂ)
    {w : Word3} (hw : w ∉ paperWordFSupp j) :
    paperWordF j t η b d e w = 0 := by
  simp only [paperWordFSupp, Finset.mem_insert, Finset.mem_singleton, not_or] at hw
  simp [paperWordF, hw.1, hw.2.1, hw.2.2]

/-- `paperWordF j t η b d e` lies in the weighted Banach algebra `ℓ¹_R` for every `R : ℝ`. -/
theorem paperWordF_isWordSeries (j : Fin 3) (R t : ℝ) (η b d e : ℂ) :
    IsWordSeries R (paperWordF j t η b d e) := by
  refine summable_of_ne_finset_zero (s := paperWordFSupp j) fun w hw => ?_
  unfold wordTermWeight
  rw [paperWordF_eq_zero_of_not_mem j t η b d e hw]
  simp

/-- Exact closed-form weighted `ℓ¹_R` norm of `paperWordF j t η b d e`. -/
theorem wordSeriesNorm_paperWordF_eq (j : Fin 3) (R t : ℝ) (η b d e : ℂ) :
    wordSeriesNorm R (paperWordF j t η b d e) =
      ‖((t : ℂ) ^ 2) * η * b‖ * R ^ 2 +
        ‖((t : ℂ) ^ 3) / d‖ * R +
        ‖((t : ℂ) ^ 4) * e / d‖ * R ^ 4 := by
  unfold wordSeriesNorm
  rw [tsum_eq_sum (s := paperWordFSupp j) (fun w hw => by
    unfold wordTermWeight
    rw [paperWordF_eq_zero_of_not_mem j t η b d e hw]
    simp)]
  have h12 : ([j, j] : Word3) ∉ ({[j], [j, j, j, j]} : Finset Word3) := by simp
  have h23 : ([j] : Word3) ∉ ({[j, j, j, j]} : Finset Word3) := by simp
  simp only [paperWordFSupp, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton,
    wordTermWeight, paperWordF]
  simp [add_assoc]

/-- Explicit `O(t²)` weighted `ℓ¹_R` norm bound for `paperWordF j t η b d e` at any `R ≥ 0`. -/
theorem wordSeriesNorm_paperWordF_le_C_t2 (j : Fin 3) (R t : ℝ) (η b d e : ℂ) :
    wordSeriesNorm R (paperWordF j t η b d e) =
      (‖η‖ * ‖b‖ * R ^ 2 + (|t| / ‖d‖) * R + (t ^ 2 * ‖e‖ / ‖d‖) * R ^ 4) * t ^ 2 := by
  rw [wordSeriesNorm_paperWordF_eq]
  have ht2 : ‖((t : ℂ) ^ 2)‖ = t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have ht3 : ‖((t : ℂ) ^ 3)‖ = |t| * t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, show |t| ^ 3 = |t| * |t| ^ 2 by ring,
      sq_abs]
  have ht4 : ‖((t : ℂ) ^ 4)‖ = t ^ 2 * t ^ 2 := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, show |t| ^ 4 = |t| ^ 2 * |t| ^ 2 by ring,
      sq_abs]
  rw [norm_mul, norm_mul, norm_div, norm_div, norm_mul, ht2, ht3, ht4]
  ring

/-- Exact realization identity: evaluating `paperWordF j t η b d e ∈ ℓ¹_R` at a matrix triple `Y`
reproduces the physical deformation polynomial `paperMatF t η b d e (Y j)`. -/
theorem evalWordSeriesMat_paperWordF_eq {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (j : Fin 3) (t : ℝ) (η b d e : ℂ) :
    evalWordSeriesMat Y (paperWordF j t η b d e) = paperMatF t η b d e (Y j) := by
  ext r s
  unfold evalWordSeriesMat paperMatF
  simp only [Matrix.of_apply]
  rw [tsum_eq_sum (s := paperWordFSupp j) (fun w hw => by
    rw [paperWordF_eq_zero_of_not_mem j t η b d e hw]
    simp)]
  have h12 : ([j, j] : Word3) ∉ ({[j], [j, j, j, j]} : Finset Word3) := by simp
  have h23 : ([j] : Word3) ∉ ({[j, j, j, j]} : Finset Word3) := by simp
  simp only [paperWordFSupp, Finset.sum_insert h12, Finset.sum_insert h23, Finset.sum_singleton,
    paperWordF, ↓reduceIte]
  have hne1 : ([j] : Word3) ≠ [j, j] := by simp
  have hne2 : ([j, j, j, j] : Word3) ≠ [j, j] := by simp
  have hne3 : ([j, j, j, j] : Word3) ≠ [j] := by simp
  simp only [hne1, hne2, hne3, ↓reduceIte]
  have ew1 : evalWord Y [j] = Y j := by simp [evalWord]
  have ew2 : evalWord Y [j, j] = Y j * Y j := by simp [evalWord]
  have ew4 : evalWord Y [j, j, j, j] = Y j * Y j * Y j * Y j := by
    simp [evalWord, Matrix.mul_assoc]
  rw [ew1, ew2, ew4]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- **Full Infinite-Series Section 4 `eq:center` (`fR ∈ ℓ¹_R`, `1 ≤ M < R`)**:
upgrades `deformed_center_eq_center_from_wordPoly` from finite `WordPoly` to arbitrary infinite
analytic free-word series `fR : Word3 → ℂ` with `IsWordSeries R fR`, using
`wordSeries_trace_vanishing_quad_comm_bound` directly. -/
theorem deformed_center_eq_center_from_wordSeries {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Nonempty n]
    (μ κ M R δ t : ℝ) (_hκ : 0 < κ) (_hμ : 0 < μ) (hM1 : 1 ≤ M) (hMR : M < R) (ht0 : 0 < t)
    (Y : Fin 3 → Matrix n n ℂ)
    (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a, ‖lam0 a‖ ≤ M) (hM1' : ∀ b, ‖lam1 b‖ ≤ M) (hM2 : ∀ c, ‖lam2 c‖ ≤ M)
    (hS0_tr : Complex.re (normTrace (Y 0 + Y 1 + Y 2)) = 0)
    (fR : Word3 → ℂ) (hfR : IsWordSeries R fR)
    (hvan : ∀ a b c, evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) fR = 0)
    (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR_ge :
      let s := min (R / M - 1) 1
      ((4 / s) ^ 3 * wordSeriesNorm R fR / δ) * max (16 * M ^ 2) 5 ≤ C_R)
    (ht_le : t ≤ min κ μ / (2 * C_R)) :
    let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
    let τWf :=
      t ^ 3 * Complex.re (normTrace (Y 0 + Y 1 + Y 2)) +
      t ^ 4 * Complex.re (normTrace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
        dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))) +
      t ^ 5 * Complex.re (normTrace (evalWordSeriesMat Y fR))
    (min κ μ / 2) * t ^ 4 * Dsq ≤ τWf := by
  intro Dsq τWf
  set s := min (R / M - 1) 1
  have hm_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hD_nn : 0 ≤ Dsq :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hm_pos.le) (frobNormSq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr hm_pos.le) (frobNormSq_nonneg _))
  have hM0sq : ∀ a, Complex.normSq (lam0 a) ≤ M ^ 2 := fun a => by
    rw [← Real.sq_sqrt (Complex.normSq_nonneg _), ← Complex.norm_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM0 a) 2
  have hM1sq : ∀ b, Complex.normSq (lam1 b) ≤ M ^ 2 := fun b => by
    rw [← Real.sq_sqrt (Complex.normSq_nonneg _), ← Complex.norm_def]
    exact pow_le_pow_left₀ (norm_nonneg _) (hM1' b) 2
  have hcomm_e := commutator_energy_le_defect_sq (Y 0) (Y 1) (Y 2)
    lam0 P0 lam1 P1 M hG.hY0 hG.hP0_herm hG.hP0_orth hG.hP0_sum hM0sq
    hG.hY1 hG.hP1_herm hG.hP1_orth hG.hP1_sum hM1sq
  set E_comm := Real.sqrt (max (16 * M ^ 2) 5 *
    (frobNormSq (Y 0 + Y 1 + Y 2) + frobNormSq (Y 0 * Y 1 - Y 1 * Y 0)))
  have hE_comm_sq : E_comm ^ 2 = max (16 * M ^ 2) 5 *
      (frobNormSq (Y 0 + Y 1 + Y 2) + frobNormSq (Y 0 * Y 1 - Y 1 * Y 0)) := by
    apply Real.sq_sqrt
    exact mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
      (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
  have hE_all : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm := by
    intro a b
    have hsq_ab : frobNormSq (Y a * Y b - Y b * Y a) ≤ E_comm ^ 2 := by
      rw [hE_comm_sq]
      have hskew : ∀ X Z : Matrix n n ℂ, frobNormSq (Z * X - X * Z) = frobNormSq (X * Z - Z * X) := by
        intro X Z
        have : Z * X - X * Z = (-1 : ℂ) • (X * Z - Z * X) := by simp
        rw [this, frobNormSq_smul]; simp
      have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
      have hb : b = 0 ∨ b = 1 ∨ b = 2 := by fin_cases b <;> simp
      have h0 : frobNormSq (0 : Matrix n n ℂ) = 0 := by simp [frobNormSq]
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · rw [sub_self, h0]; exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 5) (le_max_right (16 * M ^ 2) 5))
          (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
      · linarith only [hcomm_e, frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · linarith only [hcomm_e, frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · rw [hskew]; linarith only [hcomm_e, frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · rw [sub_self, h0]; exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 5) (le_max_right (16 * M ^ 2) 5))
          (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
      · linarith only [hcomm_e, frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0)]
      · rw [hskew]; linarith only [hcomm_e, frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 1 * Y 2 - Y 2 * Y 1)]
      · rw [hskew]; linarith only [hcomm_e, frobNormSq_nonneg (Y 0 * Y 1 - Y 1 * Y 0), frobNormSq_nonneg (Y 0 * Y 2 - Y 2 * Y 0)]
      · rw [sub_self, h0]; exact mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 5) (le_max_right (16 * M ^ 2) 5))
          (add_nonneg (frobNormSq_nonneg _) (frobNormSq_nonneg _))
    unfold frobNorm
    exact (Real.sqrt_le_iff).mpr ⟨Real.sqrt_nonneg _, hsq_ab⟩
  have htr_fR := wordSeries_trace_vanishing_quad_comm_bound Y M R E_comm δ hM1 hMR hB
    lam0 P0 lam1 P1 lam2 P2 hG hM0 hM1' hM2 hE_all hfR hvan
  dsimp only at htr_fR hCR_ge
  have hRt_bound : |Complex.re (normTrace (evalWordSeriesMat Y fR))| ≤ C_R * Dsq := by
    have hre_le : |Complex.re (normTrace (evalWordSeriesMat Y fR))| ≤
        ‖normTrace (evalWordSeriesMat Y fR)‖ := Complex.abs_re_le_norm _
    have hnt_norm : ‖normTrace (evalWordSeriesMat Y fR)‖ =
        ‖Matrix.trace (evalWordSeriesMat Y fR)‖ / (Fintype.card n : ℝ) := by
      unfold normTrace
      rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_inv_mul]
    rw [hnt_norm] at hre_le
    have hdiv : ‖Matrix.trace (evalWordSeriesMat Y fR)‖ / (Fintype.card n : ℝ) ≤
        (((4 / s) ^ 3 * wordSeriesNorm R fR / δ) * max (16 * M ^ 2) 5) * Dsq := by
      have h1 := div_le_div_of_nonneg_right htr_fR hm_pos.le
      rw [hE_comm_sq] at h1
      have hrew : ((4 / s) ^ 3 * wordSeriesNorm R fR / δ) *
          (max (16 * M ^ 2) 5 *
            (frobNormSq (Y 0 + Y 1 + Y 2) + frobNormSq (Y 0 * Y 1 - Y 1 * Y 0))) /
          (Fintype.card n : ℝ) =
        (((4 / s) ^ 3 * wordSeriesNorm R fR / δ) * max (16 * M ^ 2) 5) * Dsq := by
        dsimp only [Dsq]; unfold normFrobNormSq; ring
      exact hrew ▸ h1
    exact le_trans hre_le (le_trans hdiv (mul_le_mul_of_nonneg_right hCR_ge hD_nn))
  have hexp : τWf ≥ t ^ 3 * Complex.re (normTrace (Y 0 + Y 1 + Y 2)) +
      t ^ 4 * (min κ μ * Dsq) + t ^ 5 * Complex.re (normTrace (evalWordSeriesMat Y fR)) := by
    dsimp only [τWf]
    rw [normTrace_order4_dual_weight_exact μ κ Y hY]
    have h1 : min κ μ * normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) ≤
        κ * normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _)
        (mul_nonneg (inv_nonneg.mpr hm_pos.le) (frobNormSq_nonneg _))
    have h2 : min κ μ * normFrobNormSq (Y 0 + Y 1 + Y 2) ≤
        μ * normFrobNormSq (Y 0 + Y 1 + Y 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _)
        (mul_nonneg (inv_nonneg.mpr hm_pos.le) (frobNormSq_nonneg _))
    have h3 : min κ μ * Dsq ≤
        κ * normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) + μ * normFrobNormSq (Y 0 + Y 1 + Y 2) := by
      dsimp only [Dsq]; linarith only [h1, h2]
    have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ t ^ 4)
    linarith only [h4]
  have htCR : t * C_R ≤ min κ μ / 2 := by
    have h2CR : 0 < 2 * C_R := by linarith only [hCR_pos]
    have hmul := mul_le_mul_of_nonneg_right ht_le h2CR.le
    rw [div_mul_cancel₀ _ h2CR.ne'] at hmul
    linarith only [hmul]
  have hRt_lb : -(C_R * Dsq) ≤ Complex.re (normTrace (evalWordSeriesMat Y fR)) := by
    have := neg_abs_le (Complex.re (normTrace (evalWordSeriesMat Y fR)))
    linarith only [this, hRt_bound]
  have ht5_lb : -(min κ μ / 2) * t ^ 4 * Dsq ≤
      t ^ 5 * Complex.re (normTrace (evalWordSeriesMat Y fR)) := by
    have ht5_nn : 0 ≤ t ^ 5 := pow_nonneg ht0.le 5
    have ht4D : 0 ≤ t ^ 4 * Dsq := mul_nonneg (pow_nonneg ht0.le 4) hD_nn
    have h1 := mul_le_mul_of_nonneg_left hRt_lb ht5_nn
    have h2 := mul_le_mul_of_nonneg_right htCR ht4D
    have hrew1 : t ^ 5 * -(C_R * Dsq) = -(t * C_R * (t ^ 4 * Dsq)) := by ring
    have hrew2 : -(min κ μ / 2) * t ^ 4 * Dsq = -(min κ μ / 2 * (t ^ 4 * Dsq)) := by ring
    linarith only [h1, h2, hrew1, hrew2]
  rw [hS0_tr, mul_zero, zero_add] at hexp
  linarith only [hexp, ht5_lb]

/-- **Full Infinite-Series Section 5.3 Unconditional `eq:coerce` & Nonmember `c' t⁴ / h` Gap**:
upgrades `section5_3_unconditional_eq_coerce_from_wordPoly` and
`section5_3_nonmember_gap_from_wordPoly_end_to_end` to arbitrary infinite `fR ∈ ℓ¹_R` (`1 ≤ M < R`),
yielding both `eq:coerce` and `((min κ μ / 4) * c_gap² / (CW * m₀)) * t⁴ / h ≤ ε`. -/
theorem section5_3_unconditional_eq_coerce_from_wordSeries
    {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Nonempty n]
    (μ κ M R δ t : ℝ) (hκ : 0 < κ) (hμ : 0 < μ) (hM1 : 1 ≤ M) (hMR : M < R) (ht0 : 0 < t)
    (Y : Fin 3 → Matrix n n ℂ) (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a : α0, ‖lam0 a‖ ≤ M) (hM1' : ∀ b : α1, ‖lam1 b‖ ≤ M) (hM2 : ∀ c : α2, ‖lam2 c‖ ≤ M)
    (hS0_tr : (normTrace (Y 0 + Y 1 + Y 2)).re = 0)
    (fR : Word3 → ℂ) (hfR : IsWordSeries R fR)
    (hvan : ∀ a b c, evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) fR = 0)
    (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR_ge :
      let s := min (R / M - 1) 1
      ((4 / s) ^ 3 * wordSeriesNorm R fR / δ) * max (16 * M ^ 2) 5 ≤ C_R)
    (ht_le : t ≤ min κ μ / (2 * C_R))
    (GtK G0K r a c0 Cg C2 CW ε c_gap : ℝ) (m0 h : ℕ)
    (hc0 : 0 < c0) (hr : 0 ≤ r) (_ha : 0 ≤ a)
    (hCW : 0 < CW) (hm0 : 0 < m0) (hh : 0 < h)
    (hrigid : c0 * a ^ 2 ≤ G0K)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (ht_small1 : C2 * t ≤ c0 / 9)
    (ht_small2 : Cg ^ 2 * t ^ 2 ≤ (min κ μ / 4) * (c0 / 9))
    (hTaylor :
      let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
      let GtI := t ^ 3 * (normTrace (Y 0 + Y 1 + Y 2)).re +
        t ^ 4 * (normTrace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))).re +
        t ^ 5 * (normTrace (evalWordSeriesMat Y fR)).re
      GtK - G0K ≥ GtI - Cg * t ^ 3 * Real.sqrt Dsq * r - C2 * t * r ^ 2)
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤
      normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0))
    (hGt_ub : GtK ≤ CW * ε) :
    let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
    GtK ≥ (min κ μ / 4) * t ^ 4 * Dsq + (2 * c0 / 9) * r ^ 2 ∧
      ((min κ μ / 4) * c_gap ^ 2 / (CW * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤ ε := by
  have hcenter := deformed_center_eq_center_from_wordSeries μ κ M R δ t hκ hμ hM1 hMR ht0 Y hY hB
    lam0 P0 lam1 P1 lam2 P2 hG hM0 hM1' hM2 hS0_tr fR hfR hvan C_R hCR_pos hCR_ge ht_le
  have hD_nn : 0 ≤ normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) :=
    add_nonneg
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg _))
      (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg _))
  dsimp only at hcenter hTaylor ⊢
  have hcoerce : GtK ≥ (min κ μ / 4) * t ^ 4 *
      (normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)) +
      (2 * c0 / 9) * r ^ 2 := by
    generalize normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0) = Dsq
      at hcenter hTaylor hD_nn ⊢
    have hglob : GtK ≥ (min κ μ / 2) * t ^ 4 * Dsq + G0K -
        Cg * t ^ 3 * Real.sqrt Dsq * r - C2 * t * r ^ 2 := by
      linarith only [hcenter, hTaylor]
    have ha_ge : (4 / 9 : ℝ) * c0 * r ^ 2 ≤ G0K := by
      have hr2 : r ^ 2 ≤ (9 / 4 : ℝ) * a ^ 2 := by nlinarith only [hnear, hr]
      nlinarith only [hrigid, hr2, hc0]
    have hyoung : Cg * t ^ 3 * Real.sqrt Dsq * r ≤
        (c0 / 9) * r ^ 2 + (min κ μ / 4) * t ^ 4 * Dsq := by
      have hD_sq : Real.sqrt Dsq ^ 2 = Dsq := Real.sq_sqrt hD_nn
      have hpos4 : 0 < 4 * (c0 / 9) := by linarith only [hc0]
      have h1 : Cg * t ^ 3 * Real.sqrt Dsq * r ≤
          (c0 / 9) * r ^ 2 + Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9)) := by
        have hsq' : 0 ≤ (2 * (c0 / 9) * r - Cg * t ^ 3 * Real.sqrt Dsq) ^ 2 := sq_nonneg _
        have hexp : (2 * (c0 / 9) * r - Cg * t ^ 3 * Real.sqrt Dsq) ^ 2 =
            4 * (c0 / 9) ^ 2 * r ^ 2 - 4 * (c0 / 9) * (Cg * t ^ 3 * Real.sqrt Dsq * r) +
              Cg ^ 2 * t ^ 6 * (Real.sqrt Dsq) ^ 2 := by ring
        rw [hD_sq] at hexp
        have hcancel : 4 * (c0 / 9) * (Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9))) =
            Cg ^ 2 * t ^ 6 * Dsq := mul_div_cancel₀ _ hpos4.ne'
        have hineq : 4 * (c0 / 9) * (Cg * t ^ 3 * Real.sqrt Dsq * r) ≤
            4 * (c0 / 9) * ((c0 / 9) * r ^ 2 + Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9))) := by
          nlinarith only [hsq', hexp, hcancel]
        exact le_of_mul_le_mul_left hineq hpos4
      have h2 : Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9)) ≤ (min κ μ / 4) * t ^ 4 * Dsq := by
        rw [div_le_iff₀ hpos4]
        have ht4_nn : 0 ≤ t ^ 4 := by positivity
        have hmul := mul_le_mul_of_nonneg_right ht_small2 (mul_nonneg ht4_nn hD_nn)
        have hmin_nn : 0 ≤ min κ μ := le_min hκ.le hμ.le
        have hpow : Cg ^ 2 * t ^ 6 * Dsq = Cg ^ 2 * t ^ 2 * (t ^ 4 * Dsq) := by ring
        have hnn : 0 ≤ (min κ μ / 4) * (c0 / 9) * (t ^ 4 * Dsq) := by positivity
        have hle4 : (min κ μ / 4) * (c0 / 9) * (t ^ 4 * Dsq) ≤
            (min κ μ / 4) * t ^ 4 * Dsq * (4 * (c0 / 9)) := by
          linarith only [hnn]
        linarith only [hmul, hpow, hle4]
      linarith only [h1, h2]
    have hC2r : C2 * t * r ^ 2 ≤ (c0 / 9) * r ^ 2 :=
      mul_le_mul_of_nonneg_right ht_small1 (sq_nonneg r)
    linarith only [hglob, ha_ge, hyoung, hC2r]
  refine ⟨hcoerce, ?_⟩
  have hc1_pos : 0 < min κ μ / 4 := div_pos (lt_min hκ hμ) (by norm_num)
  have hc2_pos : 0 < 2 * c0 / 9 := div_pos (mul_pos (by norm_num) hc0) (by norm_num)
  exact nonmember_eps_ge_c_t4_div_h GtK (min κ μ / 4) (2 * c0 / 9) CW c_gap t
    (normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0))
    (r ^ 2) ε m0 h
    hc1_pos hc2_pos.le hCW hm0 hh (sq_nonneg r) hcoerce hGt_ub hD_lb

/-- **Unified Theorem 1 (Infinite `WordSeries` `eq:coerce` + Exact `27/13` Attainment) &
Theorem 2 (`C*`-UHF Completion Supernatural Divisibility) Bridge**:
packages the exact member operator-norm attainment `matOpNormSq = 27/13`, the infinite-series
`fR ∈ ℓ¹_R` nonmember quantitative gap `ε ≥ c' t⁴ / h`, and the unconditional `C*`-operator-norm
UHF completion equivalence `∃ J, h J ∈ S ↔ g_S ∣ N_A` into a single audited theorem. -/
theorem theorem1_and_theorem2_wordSeries_cstar_bridge
    {n α0 α1 α2 ι : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Fintype ι] [DecidableEq ι] [Nonempty n] [Nonempty ι]
    {q_dim : ℕ} (hq_pos : 0 < q_dim)
    (blockD : ι → Matrix (Fin q_dim) (Fin q_dim) ℂ)
    (hblock_le : ∀ i : ι, matOpNormSq (blockD i) ≤ (27 : ℝ) / 13)
    (i0 : ι) (hi0_eq : matOpNormSq (blockD i0) = (27 : ℝ) / 13)
    (μ κ M R δ t : ℝ) (hκ : 0 < κ) (hμ : 0 < μ) (hM1 : 1 ≤ M) (hMR : M < R) (ht0 : 0 < t)
    (Y : Fin 3 → Matrix n n ℂ) (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a : α0, ‖lam0 a‖ ≤ M) (hM1' : ∀ b : α1, ‖lam1 b‖ ≤ M) (hM2 : ∀ c : α2, ‖lam2 c‖ ≤ M)
    (hS0_tr : (normTrace (Y 0 + Y 1 + Y 2)).re = 0)
    (fR : Word3 → ℂ) (hfR : IsWordSeries R fR)
    (hvan : ∀ a b c, evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) fR = 0)
    (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR_ge :
      let s := min (R / M - 1) 1
      ((4 / s) ^ 3 * wordSeriesNorm R fR / δ) * max (16 * M ^ 2) 5 ≤ C_R)
    (ht_le : t ≤ min κ μ / (2 * C_R))
    (GtK G0K r a c0 Cg C2 CW ε c_gap : ℝ) (m0 h : ℕ)
    (hc0 : 0 < c0) (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hCW : 0 < CW) (hm0 : 0 < m0) (hh : 0 < h)
    (hrigid : c0 * a ^ 2 ≤ G0K)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (ht_small1 : C2 * t ≤ c0 / 9)
    (ht_small2 : Cg ^ 2 * t ^ 2 ≤ (min κ μ / 4) * (c0 / 9))
    (hTaylor :
      let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
      let GtI := t ^ 3 * (normTrace (Y 0 + Y 1 + Y 2)).re +
        t ^ 4 * (normTrace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))).re +
        t ^ 5 * (normTrace (evalWordSeriesMat Y fR)).re
      GtK - G0K ≥ GtI - Cg * t ^ 3 * Real.sqrt Dsq * r - C2 * t * r ^ 2)
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤
      normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0))
    (hGt_ub : GtK ≤ CW * ε)
    {r_gen : ℕ} (T : UHFTower) (hseq : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * hseq j)
    (hunb : ∀ B, ∃ j, B ≤ hseq j) (k : Fin r_gen → ℕ) (hpos_k : ∃ i : Fin r_gen, 0 < k i) :
    let G : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (G : Set ℕ)
    matOpNormSq (Matrix.of fun p q : ι × Fin q_dim =>
      if p.1 = q.1 then blockD p.1 p.2 q.2 else 0) = (27 : ℝ) / 13 ∧
    ((min κ μ / 4) * c_gap ^ 2 / (CW * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤ ε ∧
    ((∃ J : ℕ, hseq J ∈ S) ↔ SupernaturalDvd hseq (G.gcd id)) := by
  have : Nonempty (Fin q_dim) := ⟨⟨0, hq_pos⟩⟩
  have hmem := blockDiag_matOpNormSq_eq blockD ((27 : ℝ) / 13) hblock_le i0 hi0_eq
  have hnonmem := (section5_3_unconditional_eq_coerce_from_wordSeries
    μ κ M R δ t hκ hμ hM1 hMR ht0 Y hY hB
    lam0 P0 lam1 P1 lam2 P2 hG hM0 hM1' hM2 hS0_tr fR hfR hvan C_R hCR_pos hCR_ge ht_le
    GtK G0K r a c0 Cg C2 CW ε c_gap m0 h hc0 hr ha hCW hm0 hh
    hrigid hnear ht_small1 ht_small2 hTaylor hD_lb hGt_ub).2
  have huhf := (theorem2_uhf_cstar_completion_unconditional hm0 T hseq hd_eq hunb k hpos_k).1
  exact ⟨hmem, hnonmem, huhf⟩

end NormalOrbitMonoids.ExplicitDeformationOperators
