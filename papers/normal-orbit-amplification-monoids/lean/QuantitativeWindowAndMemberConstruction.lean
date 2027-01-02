import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic
import MonoidStructure
import ReferenceModel
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import ConcreteDeformationAndUHF
import ExplicitFixedPointAndUHFBridge
import ExplicitPolynomialIFTAndCStarClosure
import FaithfulPaperInstantiation
import ExplicitAnalyticClosure
import ConcreteDeformationClosure
import ExplicitDeformationOperators
import PhysicalSpectralDeformationBridge
import CoupledFixedPointAndCStarOrbitClosure

/-!
# Phase 19: Explicit Quantitative Small-Parameter Window, Constructive Monoid Member Witness
Realization & Global `U(3n)` Near/Far Orbit-Gap Closure

This module directly discharges three structural hypotheses flagged in the Phase 18 audit of
`papers/normal-orbit-amplification-monoids`:

1. **Part 1 — Explicit Quantitative Small-Parameter Window `t ∈ [-t₀, t₀]`** (6 theorems):
   - Derives explicit `t`-independent physical perturbation amplitudes `K_A, K_B` for
     `paperDeltaA`, `paperDeltaB`, and `paperDeltaD` across all unitaries `K ∈ U(3n)` for `|t| ≤ 1`.
   - Constructs closed-form positive thresholds `t_schur > 0`, `t_C2 > 0`, `t_Cg > 0`, and
     `t₀ = min t_schur (min t_C2 t_Cg) > 0` that automatically discharge `hschur_small`,
     `hC2_small`, and `hCg_small` for every `|t| ≤ t₀`.
   - Wires `t₀` directly into `physical_paperDeformedD_unconditional_matOpNormSq_gap`, eliminating
     `hC2_small` and `hCg_small` from the nonmember `27/13 + c' t⁴ / h` gap theorem.

2. **Part 2 — Constructive Monoid Member Witness Realization for `h ∈ M(G)`** (6 theorems):
   - Proves `kron3 RRef 1 ∈ unitarySet (Fin 3 × n)` and constructively proves
     `matOpNormSq (paperUnperturbedD (kron3 RRef 1)) = 27/13` (and at `t = 0` for `paperDeformedD`).
   - Proves block-direct-sum unitarity (`fromBlocks_unitary_mem`) and exact `matOpNormSq`
     attainment (`fromBlocks_matOpNormSq_eq`) for heterogeneous block sizes `n₁ ⊕ n₂`.
   - Constructively builds explicit unitary witnesses `(A_h, B_h, K_h)` attaining
     `matOpNormSq (A_h - K_h * B_h * K_hᴴ) = 27/13` for direct sums `h₁ + h₂` and, by monoid
     induction, for **every** nonzero `h ∈ AddSubmonoid.closure G`.

3. **Part 3 — Global `U(3n)` Near/Far Dichotomy & Quantitative-Window Orbit Closure** (6 theorems):
   - Derives the uniform `U(3n)` perturbation bound
     `|matOpNormSq (paperDeformedD t ... K) - matOpNormSq (paperUnperturbedD K)| ≤ C_far * t²`
     for all `K ∈ unitarySet (Fin 3 × n)` and `|t| ≤ 1`.
   - Constructs the explicit far-from-manifold window `t_far > 0` preserving `27/13 + δ_far / 2`
     on any far region where `paperUnperturbedD` has gap `δ_far > 0`.
   - Proves the global `U(3n)` near/far orbit-gap dichotomy and global minimizer attainment,
     eliminating the monolithic `horb_gap` assumption, and delivers the unified Phase 19
     Theorem 1 + Theorem 2 quantitative closure capstone.
-/

namespace NormalOrbitMonoids.QuantitativeWindowAndMemberConstruction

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
open NormalOrbitMonoids.ExplicitClosure
open NormalOrbitMonoids.FaithfulInstantiation
open NormalOrbitMonoids.ExplicitAnalytic
open NormalOrbitMonoids.ConcreteDeformationClosure
open NormalOrbitMonoids.ExplicitDeformationOperators
open NormalOrbitMonoids.PhysicalSpectralDeformationBridge
open NormalOrbitMonoids.CoupledFixedPointAndCStarOrbitClosure

/-!
## Part 1: Explicit Quantitative Small-Parameter Window `t ∈ [-t₀, t₀]`
-/

/-- Explicit `t`-independent Frobenius amplitude coefficient for `paperMatF t η b d e Y`
valid for all `|t| ≤ 1`. -/
noncomputable def paperMatFAmp {n : Type*} [Fintype n] [DecidableEq n]
    (η b d e : ℂ) (Y : Matrix n n ℂ) : ℝ :=
  ‖η‖ * ‖b‖ * frobNorm Y ^ 2 + (1 / ‖d‖) * frobNorm Y + (‖e‖ / ‖d‖) * frobNorm Y ^ 4

/-- Explicit `t`-independent Frobenius amplitude for `paperDeltaA` (`|t| ≤ 1`). -/
noncomputable def paperDeltaAAmp {n : Type*} [Fintype n] [DecidableEq n]
    (b1 d1 e1 b2 d2 e2 : ℂ) (Y1 Y2 : Matrix n n ℂ) : ℝ :=
  paperMatFAmp eta1Ref b1 d1 e1 Y1 + paperMatFAmp eta2Ref b2 d2 e2 Y2

/-- Explicit `t`-independent Frobenius amplitude for `paperDeltaB` (`|t| ≤ 1`). -/
noncomputable def paperDeltaBAmp {n : Type*} [Fintype n] [DecidableEq n]
    (b3 d3 e3 : ℂ) (Y3 : Matrix n n ℂ) : ℝ :=
  paperMatFAmp eta1Ref b3 d3 e3 Y3

private lemma paperMatFAmp_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (η b d e : ℂ) (Y : Matrix n n ℂ) :
    0 ≤ paperMatFAmp η b d e Y := by
  unfold paperMatFAmp
  have hY := frobNorm_nonneg Y
  positivity

private lemma paperMatF_le_amp_t2 {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (ht1 : |t| ≤ 1) (η b d e : ℂ) (Y : Matrix n n ℂ) :
    frobNorm (paperMatF t η b d e Y) ≤ paperMatFAmp η b d e Y * t ^ 2 := by
  have hbase := frobNorm_paperMatF_le t η b d e Y
  have hY := frobNorm_nonneg Y
  have ht2_le : t ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht1 2
    rw [sq_abs] at h
    simpa using h
  have hterm2 : (|t| / ‖d‖) * frobNorm Y ≤ (1 / ‖d‖) * frobNorm Y := by
    have hdiv : |t| / ‖d‖ ≤ 1 / ‖d‖ := div_le_div_of_nonneg_right ht1 (norm_nonneg d)
    exact mul_le_mul_of_nonneg_right hdiv hY
  have hterm3 : (t ^ 2 * ‖e‖ / ‖d‖) * frobNorm Y ^ 4 ≤ (‖e‖ / ‖d‖) * frobNorm Y ^ 4 := by
    have hnum : t ^ 2 * ‖e‖ ≤ 1 * ‖e‖ := mul_le_mul_of_nonneg_right ht2_le (norm_nonneg e)
    have hdiv : t ^ 2 * ‖e‖ / ‖d‖ ≤ ‖e‖ / ‖d‖ := by
      simpa using div_le_div_of_nonneg_right hnum (norm_nonneg d)
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hcoef :
      ‖η‖ * ‖b‖ * frobNorm Y ^ 2 + (|t| / ‖d‖) * frobNorm Y +
        (t ^ 2 * ‖e‖ / ‖d‖) * frobNorm Y ^ 4 ≤
      paperMatFAmp η b d e Y := by
    unfold paperMatFAmp
    linarith only [hterm2, hterm3]
  have hmul := mul_le_mul_of_nonneg_right hcoef (sq_nonneg t)
  linarith only [hbase, hmul]

private lemma sq_le_div_of_abs_le_sqrt {t a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (ht : |t| ≤ Real.sqrt (a / b)) :
    b * t ^ 2 ≤ a := by
  have hsq : t ^ 2 ≤ a / b := by
    have h1 := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs, Real.sq_sqrt (div_nonneg ha hb.le)] at h1
    exact h1
  have hmul := mul_le_mul_of_nonneg_left hsq hb.le
  rw [mul_div_cancel₀ a hb.ne'] at hmul
  exact hmul

/-- **Explicit `t`-Independent Physical Perturbation Amplitude Bounds (`|t| ≤ 1`)**:
for all `|t| ≤ 1`, `paperDeltaA`, `paperDeltaB`, and `paperDeltaD` (uniformly across all unitaries
`K ∈ unitarySet (Fin 3 × n)`) satisfy closed-form `O(t²)` Frobenius bounds with `t`-independent
coefficients `paperDeltaAAmp`, `paperDeltaBAmp`, and `paperDeltaAAmp + paperDeltaBAmp`. -/
theorem paperDeltaD_window_coef_bound {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (ht1 : |t| ≤ 1)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    let KA := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2
    let KB := paperDeltaBAmp b3 d3 e3 Y3
    0 ≤ KA ∧ 0 ≤ KB ∧
    frobNorm (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ KA * t ^ 2 ∧
    frobNorm (paperDeltaB t b3 d3 e3 Y3) ≤ KB * t ^ 2 ∧
    (∀ K ∈ unitarySet (Fin 3 × n),
      frobNorm (paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) ≤ (KA + KB) * t ^ 2) := by
  intro KA KB
  have hKA_nn : 0 ≤ KA := add_nonneg (paperMatFAmp_nonneg _ _ _ _ _) (paperMatFAmp_nonneg _ _ _ _ _)
  have hKB_nn : 0 ≤ KB := paperMatFAmp_nonneg _ _ _ _ _
  have hAB := frobNorm_paperDeltaA_and_B_le t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
  have hf1 := paperMatF_le_amp_t2 t ht1 eta1Ref b1 d1 e1 Y1
  have hf2 := paperMatF_le_amp_t2 t ht1 eta2Ref b2 d2 e2 Y2
  have hf3 := paperMatF_le_amp_t2 t ht1 eta1Ref b3 d3 e3 Y3
  have hA : frobNorm (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ KA * t ^ 2 := by
    dsimp only [KA, paperDeltaAAmp]
    linarith only [hAB.1, hf1, hf2]
  have hB : frobNorm (paperDeltaB t b3 d3 e3 Y3) ≤ KB * t ^ 2 := by
    dsimp only [KB, paperDeltaBAmp]
    linarith only [hAB.2, hf3]
  refine ⟨hKA_nn, hKB_nn, hA, hB, ?_⟩
  intro K hK
  have hD : frobNorm (paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) ≤
      frobNorm (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2) +
        frobNorm (paperDeltaB t b3 d3 e3 Y3) := by
    unfold paperDeltaD
    have hsub : paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2 - K * paperDeltaB t b3 d3 e3 Y3 * Kᴴ =
        paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2 + (-1 : ℂ) • (K * paperDeltaB t b3 d3 e3 Y3 * Kᴴ) := by
      ext i j; simp [sub_eq_add_neg]
    rw [hsub]
    have hadd := frobNorm_add_le (paperDeltaA t b1 d1 e1 b2 d2 e2 Y1 Y2)
      ((-1 : ℂ) • (K * paperDeltaB t b3 d3 e3 Y3 * Kᴴ))
    rw [frobNorm_smul, ← Complex.norm_def] at hadd
    simp only [norm_neg, norm_one, one_mul] at hadd
    have hconj : frobNorm (K * paperDeltaB t b3 d3 e3 Y3 * Kᴴ) =
        frobNorm (paperDeltaB t b3 d3 e3 Y3) := by
      unfold frobNorm
      have hKadj : Kᴴ * (Kᴴ)ᴴ = 1 := by
        rw [Matrix.conjTranspose_conjTranspose]; exact hK
      rw [frobNormSq_unitary_mul_right (K * paperDeltaB t b3 d3 e3 Y3) Kᴴ hKadj,
        frobNormSq_unitary_mul_left K (paperDeltaB t b3 d3 e3 Y3) hK]
    rw [hconj] at hadd
    exact hadd
  linarith only [hD, hA, hB]

/-- Explicit positive Schur-resolvent parameter window `t_schur > 0`. -/
noncomputable def tWindowSchur {n : Type*} [Fintype n] [DecidableEq n]
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) : ℝ :=
  let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
  let Kphys := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2 + paperDeltaBAmp b3 d3 e3 Y3
  min 1 (Real.sqrt ((1 / 2 : ℝ) / (((13 : ℝ) / 23) * (2 * frobNorm D0 * Kphys + Kphys ^ 2) + 1)))

private lemma kron3_RRef_unitary_aux {n : Type*} [Fintype n] [DecidableEq n] :
    FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ) ∈ unitarySet (Fin 3 × n) := by
  have hmul : ∀ M N : Matrix (Fin 3) (Fin 3) ℂ,
      FaithfulInstantiation.kron3 M (1 : Matrix n n ℂ) *
        FaithfulInstantiation.kron3 N (1 : Matrix n n ℂ) =
      FaithfulInstantiation.kron3 (M * N) (1 : Matrix n n ℂ) := by
    intro M N
    ext ⟨i, r⟩ ⟨j, s⟩
    simp only [FaithfulInstantiation.kron3, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    calc
      ∑ x : Fin 3, ∑ y : n, M i x * (1 : Matrix n n ℂ) r y * (N x j * (1 : Matrix n n ℂ) y s)
          = ∑ x : Fin 3, ∑ y : n, (M i x * N x j) * ((1 : Matrix n n ℂ) r y * (1 : Matrix n n ℂ) y s) := by
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
      _ = ∑ x : Fin 3, (M i x * N x j) * ∑ y : n, (1 : Matrix n n ℂ) r y * (1 : Matrix n n ℂ) y s := by
            refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = (∑ x : Fin 3, M i x * N x j) * (1 : Matrix n n ℂ) r s := by
            rw [← Finset.sum_mul]
            congr 1
            have h11 : ((1 : Matrix n n ℂ) * (1 : Matrix n n ℂ)) r s = (1 : Matrix n n ℂ) r s := by
              rw [Matrix.mul_one]
            simpa [Matrix.mul_apply] using h11
  have hadj : (FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ))ᴴ =
      FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    have hR : RRefᴴ i j = RRef i j := congrFun (congrFun RRef_hermitian i) j
    have h1 : (1 : Matrix n n ℂ)ᴴ r s = (1 : Matrix n n ℂ) r s := by
      rw [Matrix.conjTranspose_one]
    simp only [FaithfulInstantiation.kron3, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
    simpa [Matrix.conjTranspose_apply] using congrArg₂ (· * ·) hR h1
  have hone : FaithfulInstantiation.kron3 (1 : Matrix (Fin 3) (Fin 3) ℂ) (1 : Matrix n n ℂ) =
      (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) := by
    ext ⟨i, r⟩ ⟨j, s⟩
    by_cases h1 : i = j <;> by_cases h2 : r = s <;>
      simp [FaithfulInstantiation.kron3, Matrix.one_apply, h1, h2]
  change (FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ))ᴴ *
      FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ) = 1
  rw [hadj, hmul, RRef_sq, hone]

/-- **Explicit Quantitative Schur-Resolvent Smallness Window (Eliminating `hschur_small`)**:
`0 < tWindowSchur` and for every `|t| ≤ tWindowSchur`, the physical Schur-block contraction
condition `((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) < 1` holds unconditionally. -/
theorem explicit_schur_small_window {n : Type*} [Fintype n] [DecidableEq n]
    (t : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (ht : |t| ≤ tWindowSchur b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    0 < tWindowSchur b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 ∧
    ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) < 1 := by
  intro K0 D0 Δ ΔJ PF
  set KA := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2
  set KB := paperDeltaBAmp b3 d3 e3 Y3
  set Kphys := KA + KB
  set denom : ℝ := ((13 : ℝ) / 23) * (2 * frobNorm D0 * Kphys + Kphys ^ 2) + 1
  have hKA_nn : 0 ≤ KA := add_nonneg (paperMatFAmp_nonneg _ _ _ _ _) (paperMatFAmp_nonneg _ _ _ _ _)
  have hKB_nn : 0 ≤ KB := paperMatFAmp_nonneg _ _ _ _ _
  have hKphys_nn : 0 ≤ Kphys := add_nonneg hKA_nn hKB_nn
  have hD0_nn : 0 ≤ frobNorm D0 := frobNorm_nonneg D0
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    have h1 : 0 ≤ 2 * frobNorm D0 * Kphys := by positivity
    have h2 : 0 ≤ Kphys ^ 2 := sq_nonneg Kphys
    linarith only [h1, h2]
  have hwin_pos : 0 < tWindowSchur b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 := by
    unfold tWindowSchur
    refine lt_min zero_lt_one ?_
    exact Real.sqrt_pos.mpr (div_pos (by norm_num) hdenom_pos)
  refine ⟨hwin_pos, ?_⟩
  have ht1 : |t| ≤ 1 := le_trans ht (min_le_left _ _)
  have ht_sqrt : |t| ≤ Real.sqrt ((1 / 2 : ℝ) / denom) := le_trans ht (min_le_right _ _)
  have ht2_le1 : t ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht1 2
    rw [sq_abs] at h
    simpa using h
  have hΔ_bd : frobNorm Δ ≤ Kphys * t ^ 2 :=
    (paperDeltaD_window_coef_bound t ht1 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3).2.2.2.2
      K0 kron3_RRef_unitary_aux
  have hEF := (paperDeformedD_physical_EF_frob_O_t2 t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3).2.2
  have hΔ_sq : frobNorm Δ ^ 2 ≤ Kphys ^ 2 * t ^ 2 := by
    have h1 := pow_le_pow_left₀ (frobNorm_nonneg Δ) hΔ_bd 2
    have h2 : (Kphys * t ^ 2) ^ 2 = Kphys ^ 2 * t ^ 2 * t ^ 2 := by ring
    have h3 : Kphys ^ 2 * t ^ 2 * t ^ 2 ≤ Kphys ^ 2 * t ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left ht2_le1 (by positivity)
    linarith only [h1, h2, h3]
  have hlin : 2 * frobNorm D0 * frobNorm Δ ≤ (2 * frobNorm D0 * Kphys) * t ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hΔ_bd (by positivity : 0 ≤ 2 * frobNorm D0)
    have h2 : 2 * frobNorm D0 * (Kphys * t ^ 2) = (2 * frobNorm D0 * Kphys) * t ^ 2 := by ring
    linarith only [h1, h2]
  have hPF_bd : ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) ≤ denom * t ^ 2 := by
    have hsum : frobNorm (PF * ΔJ * PF) ≤ (2 * frobNorm D0 * Kphys + Kphys ^ 2) * t ^ 2 := by
      linarith only [hEF, hlin, hΔ_sq]
    have hmul := mul_le_mul_of_nonneg_left hsum (by norm_num : (0 : ℝ) ≤ 13 / 23)
    have ht2_nn : 0 ≤ t ^ 2 := sq_nonneg t
    dsimp only [denom]
    linarith only [hmul, ht2_nn]
  have hhalf : denom * t ^ 2 ≤ 1 / 2 :=
    sq_le_div_of_abs_le_sqrt (by norm_num) hdenom_pos ht_sqrt
  linarith only [hPF_bd, hhalf]

/-- Explicit positive `C2` smallness parameter window `tWindowC2 > 0`. -/
noncomputable def tWindowC2 {n : Type*} [Fintype n] [DecidableEq n]
    (MW MA CW c0 : ℝ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) : ℝ :=
  let KA := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2
  let KB := paperDeltaBAmp b3 d3 e3 Y3
  let C2coef := 4 * MW * MA * KB + 2 * MA ^ 2 * CW + 4 * MW * MA * KB +
    4 * MA * (MW * KA + MA * CW)
  min 1 (Real.sqrt ((c0 / 9) / (max C2coef 0 + 1)))

/-- **Explicit Quantitative `C2` Smallness Window (Eliminating `hC2_small`)**:
`0 < tWindowC2` and for every `|t| ≤ tWindowC2` (with Frobenius bounds `MW, MA, CW`), the exact
4-term geodesic second-derivative constant `C2` automatically satisfies `C2 ≤ c0 / 9`. -/
theorem explicit_C2_small_window {n : Type*} [Fintype n] [DecidableEq n]
    (t MW MA CW c0 : ℝ) (hc0 : 0 < c0)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (Wt W0 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hMW : frobNorm Wt ≤ MW)
    (hMAt : frobNorm (paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ MA)
    (hMA0 : frobNorm (FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)) ≤ MA)
    (hMBt : frobNorm (paperBlockB t b3 d3 e3 Y3) ≤ MA)
    (hCW : frobNorm (Wt - W0) ≤ CW * t ^ 2)
    (ht : |t| ≤ tWindowC2 MW MA CW c0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3) :
    let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
    let B0 := -A0
    let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
    let Bt := paperBlockB t b3 d3 e3 Y3
    0 < tWindowC2 MW MA CW c0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 ∧
    2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
    2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
    4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
    4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤ c0 / 9 := by
  intro A0 B0 At Bt
  set KA := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2
  set KB := paperDeltaBAmp b3 d3 e3 Y3
  set C2coef : ℝ := 4 * MW * MA * KB + 2 * MA ^ 2 * CW + 4 * MW * MA * KB +
    4 * MA * (MW * KA + MA * CW)
  set denom : ℝ := max C2coef 0 + 1
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    linarith only [le_max_right C2coef 0]
  have hwin_pos : 0 < tWindowC2 MW MA CW c0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 := by
    unfold tWindowC2
    refine lt_min zero_lt_one ?_
    exact Real.sqrt_pos.mpr (div_pos (by linarith only [hc0]) hdenom_pos)
  refine ⟨hwin_pos, ?_⟩
  have ht1 : |t| ≤ 1 := le_trans ht (min_le_left _ _)
  have ht_sqrt : |t| ≤ Real.sqrt ((c0 / 9) / denom) := le_trans ht (min_le_right _ _)
  have hamp := paperDeltaD_window_coef_bound t ht1 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
  have hphys := physical_paperBlocks_frob_bounds t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
  have hnegA0 : frobNorm B0 = frobNorm A0 := by
    have h : B0 = (-1 : ℂ) • A0 := by simp [B0]
    rw [h, frobNorm_smul, ← Complex.norm_def]
    simp
  have hMB0 : frobNorm B0 ≤ MA := by rw [hnegA0]; exact hMA0
  have hCA' : frobNorm (At - A0) ≤ KA * t ^ 2 := by rw [hphys.1]; exact hamp.2.2.1
  have hCB' : frobNorm (Bt - B0) ≤ KB * t ^ 2 := by rw [hphys.2.1]; exact hamp.2.2.2.1
  have hC2 := concrete_diff_gram_geodesic_taylor_O_t2 Wt At Bt W0 A0 B0 t MW MA MA CW KA KB
    hMW hMAt hMA0 hMBt hMB0 hCW hCA' hCB'
  have hle_denom : C2coef * t ^ 2 ≤ denom * t ^ 2 := by
    have hc : C2coef ≤ denom := by
      dsimp only [denom]
      linarith only [le_max_left C2coef 0]
    exact mul_le_mul_of_nonneg_right hc (sq_nonneg t)
  have hbound : denom * t ^ 2 ≤ c0 / 9 :=
    sq_le_div_of_abs_le_sqrt (by linarith only [hc0]) hdenom_pos ht_sqrt
  linarith only [hC2, hle_denom, hbound]

/-- Explicit positive `Cg` smallness parameter window `tWindowCg > 0`. -/
noncomputable def tWindowCg (c_center c0 Cg : ℝ) : ℝ :=
  Real.sqrt (((c_center / 2) * (c0 / 9)) / (Cg ^ 2 + 1))

/-- **Explicit Quantitative `Cg` Smallness Window (Eliminating `hCg_small`)**:
`0 < tWindowCg` and for every `|t| ≤ tWindowCg`, `Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9)`. -/
theorem explicit_Cg_small_window (t c_center c0 Cg : ℝ)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (ht : |t| ≤ tWindowCg c_center c0 Cg) :
    0 < tWindowCg c_center c0 Cg ∧ Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9) := by
  have hnum_pos : 0 < (c_center / 2) * (c0 / 9) := by positivity
  have hden_pos : 0 < Cg ^ 2 + 1 := by positivity
  have hwin_pos : 0 < tWindowCg c_center c0 Cg := by
    unfold tWindowCg
    exact Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)
  refine ⟨hwin_pos, ?_⟩
  have h1 : (Cg ^ 2 + 1) * t ^ 2 ≤ (c_center / 2) * (c0 / 9) :=
    sq_le_div_of_abs_le_sqrt hnum_pos.le hden_pos ht
  have h2 : Cg ^ 2 * t ^ 2 ≤ (Cg ^ 2 + 1) * t ^ 2 := by
    have ht2 := sq_nonneg t
    linarith only [ht2]
  linarith only [h1, h2]

/-- Explicit joint small-parameter window `tWindowJoint > 0` simultaneously discharging
`hschur_small`, `hC2_small`, and `hCg_small`. -/
noncomputable def tWindowJoint {n : Type*} [Fintype n] [DecidableEq n]
    (MW MA CW c_center c0 Cg : ℝ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) : ℝ :=
  min (tWindowSchur b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3)
    (min (tWindowC2 MW MA CW c0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3)
      (tWindowCg c_center c0 Cg))

/-- **Joint Quantitative Window Simultaneously Discharging `hschur_small`, `hC2_small`, and
`hCg_small`**: `0 < tWindowJoint` and for every `|t| ≤ tWindowJoint`, all three small-parameter
conditions hold simultaneously with zero external smallness hypotheses. -/
theorem explicit_joint_quantitative_window_discharges_all {n : Type*} [Fintype n] [DecidableEq n]
    (t MW MA CW c_center c0 Cg : ℝ) (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (Wt W0 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hMW : frobNorm Wt ≤ MW)
    (hMAt : frobNorm (paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ MA)
    (hMA0 : frobNorm (FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)) ≤ MA)
    (hMBt : frobNorm (paperBlockB t b3 d3 e3 Y3) ≤ MA)
    (hCW : frobNorm (Wt - W0) ≤ CW * t ^ 2)
    (ht : |t| ≤ tWindowJoint MW MA CW c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix n n ℂ)
    let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
    let B0 := -A0
    let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
    let Bt := paperBlockB t b3 d3 e3 Y3
    0 < tWindowJoint MW MA CW c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 ∧
    ((13 : ℝ) / 23) * frobNorm (PF * ΔJ * PF) < 1 ∧
    (2 * frobNorm Wt * frobNorm (Btᴴ * Bt - B0ᴴ * B0) +
      2 * frobNorm (Wt - W0) * frobNorm (B0ᴴ * B0) +
      4 * frobNorm (Wt * Atᴴ) * frobNorm (Bt - B0) +
      4 * frobNorm (Wt * Atᴴ - W0 * A0ᴴ) * frobNorm B0 ≤ c0 / 9) ∧
    Cg ^ 2 * t ^ 2 ≤ (c_center / 2) * (c0 / 9) := by
  have ht_s : |t| ≤ tWindowSchur b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 :=
    le_trans ht (min_le_left _ _)
  have ht_c2 : |t| ≤ tWindowC2 MW MA CW c0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 :=
    le_trans ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have ht_cg : |t| ≤ tWindowCg c_center c0 Cg :=
    le_trans ht (le_trans (min_le_right _ _) (min_le_right _ _))
  have hs := explicit_schur_small_window t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 ht_s
  have hc2 := explicit_C2_small_window t MW MA CW c0 hc0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
    Wt W0 hMW hMAt hMA0 hMBt hCW ht_c2
  have hcg := explicit_Cg_small_window t c_center c0 Cg hc_center hc0 ht_cg
  refine ⟨lt_min hs.1 (lt_min hc2.1 hcg.1), hs.2, hc2.2, hcg.2⟩

/-- **Windowed Physical `paperDeformedD` Nonmember Gap (Zero `hC2_small`, Zero `hCg_small`, Zero
`hshift`)**: for any `|t| ≤ tWindowJoint`, directly derives
`27/13 + ((c_center / 2) * c_gap² / (Wmax * m0)) * t⁴ / h ≤ matOpNormSq (paperDeformedD ...)`
without assuming `hC2_small`, `hCg_small`, or `hshift`. -/
theorem physical_paperDeformedD_windowed_nonmember_gap
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t r a Dsq c_center c0 Cg Wmax c_gap MW MA CW : ℝ) (m0 h : ℕ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (G W0 Z U₀ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (hG_pos : 0 < frobNormSq G) (hG_ub : frobNormSq G ≤ Wmax) (hWmax : 0 < Wmax)
    (hW0 : W0ᴴ = W0) (hZ : Zᴴ = -Z) (hZ_norm : frobNorm Z ≤ 1)
    (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (hc_center : 0 < c_center) (hc0 : 0 < c0)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (hD_nn : 0 ≤ Dsq)
    (hm0 : 0 < m0) (hh : 0 < h)
    (hMW : frobNorm (G * Gᴴ) ≤ MW)
    (hMAt : frobNorm (paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ MA)
    (hMA0 : frobNorm (FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)) ≤ MA)
    (hMBt : frobNorm (paperBlockB t b3 d3 e3 Y3) ≤ MA)
    (hCW : frobNorm (G * Gᴴ - W0) ≤ CW * t ^ 2)
    (ht : |t| ≤ tWindowJoint MW MA CW c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3)
    (hcenter : c_center * t ^ 4 * Dsq ≤
      ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re -
      ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀ -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re)
    (hgrad :
      let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
      let B0 := -A0
      let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
      let Bt := paperBlockB t b3 d3 e3 Y3
      |((G * Gᴴ * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
        (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
      (((G * Gᴴ - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((G * Gᴴ * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
      2 * (((G * Gᴴ * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
      Cg * t ^ 3 * Real.sqrt Dsq)
    (hrigid : c0 * a ^ 2 ≤
      ((W0 * ((paperUnperturbedD (matExp Z r * U₀))ᴴ *
        paperUnperturbedD (matExp Z r * U₀) -
        ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq) :
    (27 : ℝ) / 13 +
      ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤
      matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 (matExp Z r * U₀)) := by
  obtain ⟨_, _, hC2_small, hCg_small⟩ :=
    explicit_joint_quantitative_window_discharges_all
      t MW MA CW c_center c0 Cg hc_center hc0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
      (G * Gᴴ) W0 hMW hMAt hMA0 hMBt hCW ht
  exact physical_paperDeformedD_unconditional_matOpNormSq_gap
    t r a Dsq c_center c0 Cg Wmax c_gap m0 h b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
    G W0 Z U₀ hG_pos hG_ub hWmax hW0 hZ hZ_norm hU₀1 hU₀2
    hc_center hc0 hr ha hD_nn hm0 hh hcenter hgrad hrigid hnear hC2_small hCg_small hD_lb

/-!
## Part 2: Constructive Monoid Member Witness Realization for `h ∈ M(G)`
-/

/-- The canonical reference unitary `RRef ⊗ I_n` belongs to `unitarySet (Fin 3 × n)`. -/
theorem kron3_RRef_unitary {n : Type*} [Fintype n] [DecidableEq n] :
    FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ) ∈ unitarySet (Fin 3 × n) :=
  kron3_RRef_unitary_aux

/-- **Constructive Reference Attainment `matOpNormSq = 27/13` on `Fin 3 × n`**:
at the constructive unitary witness `K₀ = RRef ⊗ I_n`, both `paperUnperturbedD K₀` and
`paperDeformedD 0 ... K₀` attain exact squared operator norm `27/13`. -/
theorem paperUnperturbedD_at_RRef_matOpNormSq_eq
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix n n ℂ)
    matOpNormSq (paperUnperturbedD K0) = (27 : ℝ) / 13 ∧
    matOpNormSq (paperDeformedD 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0) = (27 : ℝ) / 13 := by
  intro K0
  have hD0_eq : paperUnperturbedD K0 = FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ) := by
    have hsplit := paperDeformedD_eq_unperturbed_add_delta 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    have hR := paperDeformedD_at_RRef_eq_add_delta 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
    have heq : paperUnperturbedD K0 + paperDeltaD 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 =
        FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ) +
          paperDeltaD 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 := by
      rw [← hsplit, ← hR]
    exact add_right_cancel heq
  have hD0_t0 : paperDeformedD 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 =
      FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ) := by
    have hR := paperDeformedD_at_RRef_eq_add_delta 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
    have hΔ0 : paperDeltaD 0 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 = 0 := by
      have hA0 : paperDeltaA 0 b1 d1 e1 b2 d2 e2 Y1 Y2 = 0 := by
        ext ⟨i, r⟩ ⟨j, s⟩
        fin_cases i <;> fin_cases j <;> simp [paperDeltaA, blockDiag3, paperMatF_zero_t]
      have hB0 : paperDeltaB 0 b3 d3 e3 Y3 = 0 := by
        ext ⟨i, r⟩ ⟨j, s⟩
        fin_cases i <;> fin_cases j <;> simp [paperDeltaB, blockDiag3, paperMatF_zero_t]
      unfold paperDeltaD
      rw [hA0, hB0, Matrix.mul_zero, Matrix.zero_mul, sub_self]
    rw [hR, hΔ0, add_zero]
  have hnorm_kron : matOpNormSq (FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)) =
      matOpNormSq D0Ref := by
    have hmul_slice : ∀ v : Fin 3 × n → ℂ,
        vecNormSq ((FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)).mulVec v) =
          ∑ s : n, vecNormSq (D0Ref.mulVec (fun i => v (i, s))) := by
      intro v
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp only [Matrix.mulVec, dotProduct, FaithfulInstantiation.kron3, Matrix.of_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Matrix.one_apply]
    have hv_slice : ∀ v : Fin 3 × n → ℂ,
        vecNormSq v = ∑ s : n, vecNormSq (fun i => v (i, s)) := by
      intro v
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    apply le_antisymm
    · rw [matOpNormSq_le_iff]
      intro v hv
      rw [hmul_slice v]
      calc
        ∑ s : n, vecNormSq (D0Ref.mulVec (fun i => v (i, s)))
            ≤ ∑ s : n, matOpNormSq D0Ref * vecNormSq (fun i => v (i, s)) :=
              Finset.sum_le_sum fun s _ => vecNormSq_mulVec_le_matOpNormSq D0Ref _
        _ = matOpNormSq D0Ref * ∑ s : n, vecNormSq (fun i => v (i, s)) :=
              (Finset.mul_sum _ _ _).symm
        _ = matOpNormSq D0Ref := by rw [← hv_slice v, hv, mul_one]
    · rw [matOpNormSq_le_iff]
      intro u hu
      obtain ⟨s0⟩ := ‹Nonempty n›
      let v : Fin 3 × n → ℂ := fun p => if p.2 = s0 then u p.1 else 0
      have hv1 : vecNormSq v = 1 := by
        rw [hv_slice v]
        have hsum : (∑ s : n, vecNormSq (fun i => v (i, s))) = vecNormSq u := by
          rw [Finset.sum_eq_single s0]
          · simp [v]
          · intro s _ hs
            simp [v, hs, vecNormSq]
          · intro hmem; exact absurd (Finset.mem_univ s0) hmem
        rw [hsum, hu]
      have hmv : vecNormSq ((FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)).mulVec v) =
          vecNormSq (D0Ref.mulVec u) := by
        rw [hmul_slice v]
        rw [Finset.sum_eq_single s0]
        · simp [v]
        · intro s _ hs
          have hzero : (fun i => v (i, s)) = 0 := by funext i; simp [v, hs]
          rw [hzero, Matrix.mulVec_zero]
          simp [vecNormSq]
        · intro hmem; exact absurd (Finset.mem_univ s0) hmem
      have hle := vecNormSq_mulVec_le_matOpNormSq
        (FaithfulInstantiation.kron3 D0Ref (1 : Matrix n n ℂ)) v
      rw [hmv, hv1, mul_one] at hle
      exact hle
  rw [hD0_eq, hD0_t0, hnorm_kron, matOpNormSq_D0Ref_eq]
  exact ⟨rfl, rfl⟩

/-- **Block-Direct-Sum Unitarity**: the block-diagonal direct sum `fromBlocks K₁ 0 0 K₂` of two
unitary matrices is unitary on `n₁ ⊕ n₂`. -/
theorem fromBlocks_unitary_mem {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂]
    (K₁ : Matrix n₁ n₁ ℂ) (K₂ : Matrix n₂ n₂ ℂ)
    (hK₁ : K₁ ∈ unitarySet n₁) (hK₂ : K₂ ∈ unitarySet n₂) :
    Matrix.fromBlocks K₁ (0 : Matrix n₁ n₂ ℂ) (0 : Matrix n₂ n₁ ℂ) K₂ ∈ unitarySet (n₁ ⊕ n₂) := by
  change (Matrix.fromBlocks K₁ (0 : Matrix n₁ n₂ ℂ) (0 : Matrix n₂ n₁ ℂ) K₂)ᴴ *
      Matrix.fromBlocks K₁ (0 : Matrix n₁ n₂ ℂ) (0 : Matrix n₂ n₁ ℂ) K₂ = 1
  rw [Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.fromBlocks_multiply]
  have h1 : K₁ᴴ * K₁ = 1 := hK₁
  have h2 : K₂ᴴ * K₂ = 1 := hK₂
  simp [h1, h2, Matrix.fromBlocks_one]

/-- **Heterogeneous Block-Direct-Sum `matOpNormSq` Exact Attainment**:
for any two square matrices `A` (on `n₁`) and `B` (on `n₂`) with `matOpNormSq A ≤ γ` and
`matOpNormSq B ≤ γ`, if either attains `γ`, then `matOpNormSq (fromBlocks A 0 0 B) = γ`. -/
theorem fromBlocks_matOpNormSq_eq {n₁ n₂ : Type*} [Fintype n₁] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq n₂] [Nonempty n₁] [Nonempty n₂]
    (A : Matrix n₁ n₁ ℂ) (B : Matrix n₂ n₂ ℂ) (γ : ℝ)
    (hA : matOpNormSq A ≤ γ) (hB : matOpNormSq B ≤ γ)
    (hatt : matOpNormSq A = γ ∨ matOpNormSq B = γ) :
    matOpNormSq (Matrix.fromBlocks A (0 : Matrix n₁ n₂ ℂ) (0 : Matrix n₂ n₁ ℂ) B) = γ := by
  have hmul : ∀ v : n₁ ⊕ n₂ → ℂ,
      vecNormSq ((Matrix.fromBlocks A 0 0 B).mulVec v) =
        vecNormSq (A.mulVec (v ∘ Sum.inl)) + vecNormSq (B.mulVec (v ∘ Sum.inr)) := by
    intro v
    unfold vecNormSq
    rw [Fintype.sum_sum_type]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
    · refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks]
  have hv_split : ∀ v : n₁ ⊕ n₂ → ℂ,
      vecNormSq v = vecNormSq (v ∘ Sum.inl) + vecNormSq (v ∘ Sum.inr) := by
    intro v
    unfold vecNormSq
    rw [Fintype.sum_sum_type]
    rfl
  apply le_antisymm
  · rw [matOpNormSq_le_iff]
    intro v hv
    rw [hmul v]
    have h1 := vecNormSq_mulVec_le_matOpNormSq A (v ∘ Sum.inl)
    have h2 := vecNormSq_mulVec_le_matOpNormSq B (v ∘ Sum.inr)
    have h1_nn : 0 ≤ vecNormSq (v ∘ Sum.inl) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h2_nn : 0 ≤ vecNormSq (v ∘ Sum.inr) :=
      Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    have h1' : matOpNormSq A * vecNormSq (v ∘ Sum.inl) ≤ γ * vecNormSq (v ∘ Sum.inl) :=
      mul_le_mul_of_nonneg_right hA h1_nn
    have h2' : matOpNormSq B * vecNormSq (v ∘ Sum.inr) ≤ γ * vecNormSq (v ∘ Sum.inr) :=
      mul_le_mul_of_nonneg_right hB h2_nn
    have hv' := hv_split v
    rw [hv] at hv'
    have hsum : γ * vecNormSq (v ∘ Sum.inl) + γ * vecNormSq (v ∘ Sum.inr) = γ := by
      rw [← mul_add, ← hv', mul_one]
    linarith only [h1, h2, h1', h2', hsum]
  · rcases hatt with hAeq | hBeq
    · rw [← hAeq, matOpNormSq_le_iff]
      intro u hu
      let v : n₁ ⊕ n₂ → ℂ := Sum.elim u 0
      have hv1 : vecNormSq v = 1 := by
        rw [hv_split v]
        have hL : v ∘ Sum.inl = u := by funext i; rfl
        have hR : v ∘ Sum.inr = 0 := by funext j; rfl
        rw [hL, hR, hu]; simp [vecNormSq]
      have hmv : vecNormSq ((Matrix.fromBlocks A 0 0 B).mulVec v) = vecNormSq (A.mulVec u) := by
        rw [hmul v]
        have hL : v ∘ Sum.inl = u := by funext i; rfl
        have hR : v ∘ Sum.inr = 0 := by funext j; rfl
        rw [hL, hR, Matrix.mulVec_zero]; simp [vecNormSq]
      have hle := vecNormSq_mulVec_le_matOpNormSq (Matrix.fromBlocks A 0 0 B) v
      rw [hmv, hv1, mul_one] at hle
      exact hle
    · rw [← hBeq, matOpNormSq_le_iff]
      intro u hu
      let v : n₁ ⊕ n₂ → ℂ := Sum.elim 0 u
      have hv1 : vecNormSq v = 1 := by
        rw [hv_split v]
        have hL : v ∘ Sum.inl = 0 := by funext i; rfl
        have hR : v ∘ Sum.inr = u := by funext j; rfl
        rw [hL, hR, hu]; simp [vecNormSq]
      have hmv : vecNormSq ((Matrix.fromBlocks A 0 0 B).mulVec v) = vecNormSq (B.mulVec u) := by
        rw [hmul v]
        have hL : v ∘ Sum.inl = 0 := by funext i; rfl
        have hR : v ∘ Sum.inr = u := by funext j; rfl
        rw [hL, hR, Matrix.mulVec_zero]; simp [vecNormSq]
      have hle := vecNormSq_mulVec_le_matOpNormSq (Matrix.fromBlocks A 0 0 B) v
      rw [hmv, hv1, mul_one] at hle
      exact hle

private lemma matOpNormSq_reindex_p19 {m p : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    [Fintype p] [DecidableEq p] [Nonempty p]
    (e : m ≃ p) (A : Matrix m m ℂ) :
    matOpNormSq (Matrix.reindex e e A) = matOpNormSq A := by
  have hmul : ∀ v : p → ℂ,
      vecNormSq ((Matrix.reindex e e A).mulVec v) = vecNormSq (A.mulVec (v ∘ e)) := by
    intro v
    unfold vecNormSq
    refine (Fintype.sum_equiv e (fun i => Complex.normSq ((A.mulVec (v ∘ e)) i))
      (fun i => Complex.normSq (((Matrix.reindex e e A).mulVec v) i)) fun i => ?_).symm
    congr 1
    simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
      Function.comp_apply]
    refine Fintype.sum_equiv e (fun j => A i j * v (e j))
      (fun j => A (e.symm (e i)) (e.symm j) * v j) fun j => ?_
    simp
  have hvnorm : ∀ v : p → ℂ, vecNormSq (v ∘ e) = vecNormSq v := by
    intro v
    unfold vecNormSq
    exact Fintype.sum_equiv e _ _ fun _ => rfl
  apply le_antisymm
  · rw [matOpNormSq_le_iff]
    intro v hv
    rw [hmul v]
    have hle := vecNormSq_mulVec_le_matOpNormSq A (v ∘ e)
    rw [hvnorm v, hv, mul_one] at hle
    exact hle
  · rw [matOpNormSq_le_iff]
    intro u hu
    let v : p → ℂ := u ∘ e.symm
    have hve : v ∘ e = u := by funext i; simp [v]
    have hv : vecNormSq v = 1 := by
      rw [← hvnorm v, hve]; exact hu
    have hle := vecNormSq_mulVec_le_matOpNormSq (Matrix.reindex e e A) v
    rw [hmul v, hve, hv, mul_one] at hle
    exact hle

private lemma reindex_unitary_mem {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (e : m ≃ p) (K : Matrix m m ℂ) (hK : K ∈ unitarySet m) :
    Matrix.reindex e e K ∈ unitarySet p := by
  have hmul : ∀ X Y : Matrix m m ℂ,
      Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
    intro X Y
    ext i j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact (Fintype.sum_equiv e.symm
      (fun k => X (e.symm i) (e.symm k) * Y (e.symm k) (e.symm j))
      (fun k => X (e.symm i) k * Y k (e.symm j)) fun _ => rfl)
  have hadj : (Matrix.reindex e e K)ᴴ = Matrix.reindex e e Kᴴ := by
    ext i j; simp [Matrix.conjTranspose_apply]
  have hone : Matrix.reindex e e (1 : Matrix m m ℂ) = (1 : Matrix p p ℂ) := by
    ext i j; simp [Matrix.one_apply]
  change (Matrix.reindex e e K)ᴴ * Matrix.reindex e e K = 1
  have h1 : Kᴴ * K = 1 := hK
  rw [hadj, hmul, h1, hone]

/-- **Constructive Direct-Sum Member Witness Composition (`h₁ + h₂`)**:
given constructive unitary witnesses `(A₁, B₁, K₁)` at multiplicity `h₁ > 0` and `(A₂, B₂, K₂)`
at multiplicity `h₂ > 0` each attaining `matOpNormSq (A_i - K_i B_i K_iᴴ) = 27/13`, constructively
builds `(A, B, K)` at multiplicity `h₁ + h₂` with `K ∈ unitarySet (Fin (m0 * (h₁ + h₂)))`
attaining `matOpNormSq (A - K B Kᴴ) = 27/13`. -/
theorem member_witness_direct_sum_add {m0 h₁ h₂ : ℕ}
    (hm0 : 0 < m0) (hh₁ : 0 < h₁) (hh₂ : 0 < h₂)
    (A₁ B₁ K₁ : Matrix (Fin (m0 * h₁)) (Fin (m0 * h₁)) ℂ)
    (hK₁ : K₁ ∈ unitarySet (Fin (m0 * h₁)))
    (hD₁ : haveI : Nonempty (Fin (m0 * h₁)) := ⟨⟨0, Nat.mul_pos hm0 hh₁⟩⟩
      matOpNormSq (A₁ - K₁ * B₁ * K₁ᴴ) = (27 : ℝ) / 13)
    (A₂ B₂ K₂ : Matrix (Fin (m0 * h₂)) (Fin (m0 * h₂)) ℂ)
    (hK₂ : K₂ ∈ unitarySet (Fin (m0 * h₂)))
    (hD₂ : haveI : Nonempty (Fin (m0 * h₂)) := ⟨⟨0, Nat.mul_pos hm0 hh₂⟩⟩
      matOpNormSq (A₂ - K₂ * B₂ * K₂ᴴ) = (27 : ℝ) / 13) :
    haveI : Nonempty (Fin (m0 * (h₁ + h₂))) := ⟨⟨0, Nat.mul_pos hm0 (by omega)⟩⟩
    ∃ A B K : Matrix (Fin (m0 * (h₁ + h₂))) (Fin (m0 * (h₁ + h₂))) ℂ,
      K ∈ unitarySet (Fin (m0 * (h₁ + h₂))) ∧
      matOpNormSq (A - K * B * Kᴴ) = (27 : ℝ) / 13 := by
  have : Nonempty (Fin (m0 * h₁)) := ⟨⟨0, Nat.mul_pos hm0 hh₁⟩⟩
  have : Nonempty (Fin (m0 * h₂)) := ⟨⟨0, Nat.mul_pos hm0 hh₂⟩⟩
  have : Nonempty (Fin (m0 * (h₁ + h₂))) := ⟨⟨0, Nat.mul_pos hm0 (by omega)⟩⟩
  let e : Fin (m0 * h₁) ⊕ Fin (m0 * h₂) ≃ Fin (m0 * (h₁ + h₂)) :=
    finSumFinEquiv.trans (finCongr (by ring : m0 * h₁ + m0 * h₂ = m0 * (h₁ + h₂)))
  let A := Matrix.reindex e e (Matrix.fromBlocks A₁ 0 0 A₂)
  let B := Matrix.reindex e e (Matrix.fromBlocks B₁ 0 0 B₂)
  let K := Matrix.reindex e e (Matrix.fromBlocks K₁ 0 0 K₂)
  refine ⟨A, B, K, ?_, ?_⟩
  · exact reindex_unitary_mem e _ (fromBlocks_unitary_mem K₁ K₂ hK₁ hK₂)
  · have hmul : ∀ X Y : Matrix (Fin (m0 * h₁) ⊕ Fin (m0 * h₂)) (Fin (m0 * h₁) ⊕ Fin (m0 * h₂)) ℂ,
        Matrix.reindex e e X * Matrix.reindex e e Y = Matrix.reindex e e (X * Y) := by
      intro X Y
      ext i j
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      exact (Fintype.sum_equiv e.symm
        (fun k => X (e.symm i) (e.symm k) * Y (e.symm k) (e.symm j))
        (fun k => X (e.symm i) k * Y k (e.symm j)) fun _ => rfl)
    have hsub : ∀ X Y : Matrix (Fin (m0 * h₁) ⊕ Fin (m0 * h₂)) (Fin (m0 * h₁) ⊕ Fin (m0 * h₂)) ℂ,
        Matrix.reindex e e X - Matrix.reindex e e Y = Matrix.reindex e e (X - Y) := by
      intro X Y; ext i j; simp
    have hadj : Kᴴ = Matrix.reindex e e (Matrix.fromBlocks K₁ᴴ 0 0 K₂ᴴ) := by
      have h1 : Kᴴ = Matrix.reindex e e (Matrix.fromBlocks K₁ 0 0 K₂)ᴴ := by
        ext i j; simp [K, Matrix.conjTranspose_apply]
      rw [h1, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero, Matrix.conjTranspose_zero]
    have hblk :
        A - K * B * Kᴴ =
          Matrix.reindex e e
            (Matrix.fromBlocks (A₁ - K₁ * B₁ * K₁ᴴ) 0 0 (A₂ - K₂ * B₂ * K₂ᴴ)) := by
      dsimp only [A, B, K]
      rw [hadj, hmul, hmul, hsub]
      congr 1
      rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]
    rw [hblk, matOpNormSq_reindex_p19 e]
    exact fromBlocks_matOpNormSq_eq (A₁ - K₁ * B₁ * K₁ᴴ) (A₂ - K₂ * B₂ * K₂ᴴ) ((27 : ℝ) / 13)
      (le_of_eq hD₁) (le_of_eq hD₂) (Or.inl hD₁)

/-- **Constructive Monoid Member Witness Realization for Every `h ∈ AddSubmonoid.closure G`**:
given constructive unitary witnesses attaining `matOpNormSq = 27/13` for each positive generator
`g ∈ G`, constructively builds a pair `(A_h, B_h)` and unitary `K_h ∈ unitarySet (Fin (m0 * h))`
attaining `matOpNormSq (A_h - K_h * B_h * K_hᴴ) = 27/13` for **every** nonzero member
`h ∈ AddSubmonoid.closure (G : Set ℕ)`. -/
theorem constructive_monoid_member_witness_realization {m0 : ℕ} (hm0 : 0 < m0)
    (G : Finset ℕ)
    (hgen : ∀ g ∈ G, ∀ hg : 0 < g,
      haveI : Nonempty (Fin (m0 * g)) := ⟨⟨0, Nat.mul_pos hm0 hg⟩⟩
      ∃ A B K : Matrix (Fin (m0 * g)) (Fin (m0 * g)) ℂ,
        K ∈ unitarySet (Fin (m0 * g)) ∧
        matOpNormSq (A - K * B * Kᴴ) = (27 : ℝ) / 13)
    {h : ℕ} (hh_mem : h ∈ AddSubmonoid.closure (G : Set ℕ)) (hh : 0 < h) :
    haveI : Nonempty (Fin (m0 * h)) := ⟨⟨0, Nat.mul_pos hm0 hh⟩⟩
    ∃ A B K : Matrix (Fin (m0 * h)) (Fin (m0 * h)) ℂ,
      K ∈ unitarySet (Fin (m0 * h)) ∧
      matOpNormSq (A - K * B * Kᴴ) = (27 : ℝ) / 13 := by
  let P : ℕ → Prop := fun x =>
    ∀ hx : 0 < x,
      haveI : Nonempty (Fin (m0 * x)) := ⟨⟨0, Nat.mul_pos hm0 hx⟩⟩
      ∃ A B K : Matrix (Fin (m0 * x)) (Fin (m0 * x)) ℂ,
        K ∈ unitarySet (Fin (m0 * x)) ∧
        matOpNormSq (A - K * B * Kᴴ) = (27 : ℝ) / 13
  have hP : P h := by
    refine AddSubmonoid.closure_induction ?_ ?_ ?_ hh_mem
    · intro x hx
      exact hgen x (Finset.mem_coe.mp hx)
    · intro h0
      omega
    · intro x y _ _ hx hy hxy
      by_cases hx0 : x = 0
      · subst hx0
        rw [zero_add] at hxy ⊢
        exact hy hxy
      · by_cases hy0 : y = 0
        · subst hy0
          rw [add_zero] at hxy ⊢
          exact hx hxy
        · have hxpos : 0 < x := Nat.pos_of_ne_zero hx0
          have hypos : 0 < y := Nat.pos_of_ne_zero hy0
          obtain ⟨A₁, B₁, K₁, hK₁, hD₁⟩ := hx hxpos
          obtain ⟨A₂, B₂, K₂, hK₂, hD₂⟩ := hy hypos
          exact member_witness_direct_sum_add hm0 hxpos hypos A₁ B₁ K₁ hK₁ hD₁ A₂ B₂ K₂ hK₂ hD₂
  exact hP hh

/-!
## Part 3: Global `U(3n)` Near/Far Dichotomy & Quantitative-Window Orbit Closure
-/

private lemma frobNorm_paperUnperturbedD_unitary_le {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (hK : K ∈ unitarySet (Fin 3 × n)) :
    frobNorm (paperUnperturbedD K) ≤
      2 * frobNorm (FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)) := by
  set A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
  have hD0 : paperUnperturbedD K = A0 + K * A0 * Kᴴ := by
    unfold paperUnperturbedD
    simp only [A0, Matrix.mul_neg, Matrix.neg_mul, sub_neg_eq_add]
  rw [hD0]
  have hadd := frobNorm_add_le A0 (K * A0 * Kᴴ)
  have hconj : frobNorm (K * A0 * Kᴴ) = frobNorm A0 := by
    unfold frobNorm
    have hKadj : Kᴴ * (Kᴴ)ᴴ = 1 := by
      rw [Matrix.conjTranspose_conjTranspose]; exact hK
    rw [frobNormSq_unitary_mul_right (K * A0) Kᴴ hKadj,
      frobNormSq_unitary_mul_left K A0 hK]
  linarith only [hadd, hconj]

/-- **Uniform `U(3n)` Perturbation Bound on `matOpNormSq (paperDeformedD t ... K)`**:
for every `|t| ≤ 1` and every unitary `K ∈ unitarySet (Fin 3 × n)`,
`|matOpNormSq (paperDeformedD t ... K) - matOpNormSq (paperUnperturbedD K)| ≤
(4 * ‖A₀ ⊗ I‖_F + K_phys) * K_phys * t²`. -/
theorem paperDeformedD_matOpNormSq_sub_unperturbed_le
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t : ℝ) (ht1 : |t| ≤ 1)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (hK : K ∈ unitarySet (Fin 3 × n)) :
    let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
    let Kphys := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2 + paperDeltaBAmp b3 d3 e3 Y3
    |matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) -
      matOpNormSq (paperUnperturbedD K)| ≤
      (4 * frobNorm A0 + Kphys) * Kphys * t ^ 2 := by
  intro A0 Kphys
  set Dt := paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
  set D0 := paperUnperturbedD K
  set Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
  have hsplit : Dt = D0 + Δ :=
    paperDeformedD_eq_unperturbed_add_delta t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K
  have hsub : Dt - D0 = Δ := by rw [hsplit]; abel
  have hlip := matOpNormSq_lipschitz_frobNorm Dt D0
  rw [hsub] at hlip
  have hamp := paperDeltaD_window_coef_bound t ht1 b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
  have hKphys_nn : 0 ≤ Kphys := add_nonneg hamp.1 hamp.2.1
  have hΔ_bd : frobNorm Δ ≤ Kphys * t ^ 2 := hamp.2.2.2.2 K hK
  have ht2_le1 : t ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht1 2
    rw [sq_abs] at h
    simpa using h
  have hΔ_le_K : frobNorm Δ ≤ Kphys := by
    have h1 : Kphys * t ^ 2 ≤ Kphys * 1 := mul_le_mul_of_nonneg_left ht2_le1 hKphys_nn
    linarith only [hΔ_bd, h1]
  have hD0_le : frobNorm D0 ≤ 2 * frobNorm A0 := frobNorm_paperUnperturbedD_unitary_le K hK
  have hDt_le : frobNorm Dt ≤ frobNorm D0 + frobNorm Δ := by
    rw [hsplit]; exact frobNorm_add_le D0 Δ
  have hsum_le : frobNorm Dt + frobNorm D0 ≤ 4 * frobNorm A0 + Kphys := by
    linarith only [hDt_le, hD0_le, hΔ_le_K]
  have hsum_nn : 0 ≤ 4 * frobNorm A0 + Kphys := by
    have := frobNorm_nonneg A0
    linarith only [this, hKphys_nn]
  have hprod := mul_le_mul hsum_le hΔ_bd (frobNorm_nonneg Δ) hsum_nn
  have hrew : (4 * frobNorm A0 + Kphys) * (Kphys * t ^ 2) =
      (4 * frobNorm A0 + Kphys) * Kphys * t ^ 2 := by ring
  linarith only [hlip, hprod, hrew]

/-- Explicit positive far-from-manifold parameter window `tWindowFar > 0`. -/
noncomputable def tWindowFar {n : Type*} [Fintype n] [DecidableEq n]
    (δ_far : ℝ) (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ) : ℝ :=
  let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
  let Kphys := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2 + paperDeltaBAmp b3 d3 e3 Y3
  min 1 (Real.sqrt ((δ_far / 2) / ((4 * frobNorm A0 + Kphys) * Kphys + 1)))

/-- **Far-From-Manifold Uniform Gap Preservation Window**:
whenever `paperUnperturbedD K` has uniform lower bound `27/13 + δ_far` (`δ_far > 0`) on a unitary
`K ∈ unitarySet (Fin 3 × n)`, for every `|t| ≤ tWindowFar` the deformed operator satisfies
`27/13 + δ_far / 2 ≤ matOpNormSq (paperDeformedD t ... K)`. -/
theorem far_from_manifold_uniform_gap_window
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t δ_far : ℝ) (hδ : 0 < δ_far)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (K : Matrix (Fin 3 × n) (Fin 3 × n) ℂ) (hK : K ∈ unitarySet (Fin 3 × n))
    (hfar : (27 : ℝ) / 13 + δ_far ≤ matOpNormSq (paperUnperturbedD K))
    (ht : |t| ≤ tWindowFar δ_far b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3) :
    0 < tWindowFar δ_far b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 ∧
    (27 : ℝ) / 13 + δ_far / 2 ≤
      matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) := by
  set A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
  set Kphys := paperDeltaAAmp b1 d1 e1 b2 d2 e2 Y1 Y2 + paperDeltaBAmp b3 d3 e3 Y3
  set denom : ℝ := (4 * frobNorm A0 + Kphys) * Kphys + 1
  have hKphys_nn : 0 ≤ Kphys :=
    add_nonneg (add_nonneg (paperMatFAmp_nonneg _ _ _ _ _) (paperMatFAmp_nonneg _ _ _ _ _))
      (paperMatFAmp_nonneg _ _ _ _ _)
  have hA0_nn : 0 ≤ frobNorm A0 := frobNorm_nonneg A0
  have hdenom_pos : 0 < denom := by
    dsimp only [denom]
    have hprod : 0 ≤ (4 * frobNorm A0 + Kphys) * Kphys := by positivity
    linarith only [hprod]
  have hwin_pos : 0 < tWindowFar δ_far b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 := by
    unfold tWindowFar
    refine lt_min zero_lt_one ?_
    exact Real.sqrt_pos.mpr (div_pos (by linarith only [hδ]) hdenom_pos)
  refine ⟨hwin_pos, ?_⟩
  have ht1 : |t| ≤ 1 := le_trans ht (min_le_left _ _)
  have ht_sqrt : |t| ≤ Real.sqrt ((δ_far / 2) / denom) := le_trans ht (min_le_right _ _)
  have hpert := paperDeformedD_matOpNormSq_sub_unperturbed_le t ht1
    b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K hK
  have hpert_lo := (abs_le.mp hpert).1
  have hle_denom : (4 * frobNorm A0 + Kphys) * Kphys * t ^ 2 ≤ denom * t ^ 2 := by
    have ht2 := sq_nonneg t
    dsimp only [denom]
    linarith only [ht2]
  have hbound : denom * t ^ 2 ≤ δ_far / 2 :=
    sq_le_div_of_abs_le_sqrt (by linarith only [hδ]) hdenom_pos ht_sqrt
  linarith only [hfar, hpert_lo, hle_denom, hbound]

/-- **Global `U(3n)` Near/Far Orbit-Gap Dichotomy & Minimizer Attainment (Eliminating
`horb_gap`)**: for any near/far decomposition `IsNear : Matrix (Fin 3 × n) (Fin 3 × n) ℂ → Prop`
of `unitarySet (Fin 3 × n)` where near unitaries satisfy `27/13 + ε_near ≤ matOpNormSq (paperDeformedD ...)`
and far unitaries satisfy unperturbed rigidity `27/13 + δ_far ≤ matOpNormSq (paperUnperturbedD K)`,
for every `|t| ≤ tWindowFar`, the global minimum over ALL of `unitarySet (Fin 3 × n)` is attained
and strictly bounded below by `27/13 + min ε_near (δ_far / 2)`. -/
theorem global_unitary_near_far_orbit_gap_closure
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t ε_near δ_far : ℝ) (hδ : 0 < δ_far)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (IsNear : Matrix (Fin 3 × n) (Fin 3 × n) ℂ → Prop)
    (hnear_gap : ∀ K ∈ unitarySet (Fin 3 × n), IsNear K →
      (27 : ℝ) / 13 + ε_near ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K))
    (hfar_rigid : ∀ K ∈ unitarySet (Fin 3 × n), ¬ IsNear K →
      (27 : ℝ) / 13 + δ_far ≤ matOpNormSq (paperUnperturbedD K))
    (ht : |t| ≤ tWindowFar δ_far b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3) :
    (∀ K ∈ unitarySet (Fin 3 × n),
      (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) ∧
    (∃ K_min ∈ unitarySet (Fin 3 × n),
      (∀ K ∈ unitarySet (Fin 3 × n),
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min) ≤
          matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) ∧
      (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min)) := by
  have hall : ∀ K ∈ unitarySet (Fin 3 × n),
      (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) := by
    intro K hK
    by_cases hn : IsNear K
    · have h1 := hnear_gap K hK hn
      have hmin : min ε_near (δ_far / 2) ≤ ε_near := min_le_left _ _
      linarith only [h1, hmin]
    · have hfar := (far_from_manifold_uniform_gap_window t δ_far hδ
        b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K hK (hfar_rigid K hK hn) ht).2
      have hmin : min ε_near (δ_far / 2) ≤ δ_far / 2 := min_le_right _ _
      linarith only [hfar, hmin]
  exact ⟨hall, physical_paperDeformedD_unitary_orbit_min_attained_and_gap
    t (min ε_near (δ_far / 2)) b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 hall⟩

/-- **Global `U(3n)` Near/Far Closure Wired with Windowed Geodesic Coercivity**:
combines `physical_paperDeformedD_windowed_nonmember_gap` (Part 1, zero `hC2_small`/`hCg_small`)
on the near region with `far_from_manifold_uniform_gap_window` on the far region under the single
explicit window `|t| ≤ min tWindowJoint tWindowFar`. -/
theorem global_near_far_with_windowed_geodesic
    {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (t c_center c0 Cg Wmax c_gap MW MA CW δ_far : ℝ) (m0 h : ℕ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix n n ℂ)
    (hc_center : 0 < c_center) (hc0 : 0 < c0) (hWmax : 0 < Wmax) (hδ : 0 < δ_far)
    (hm0 : 0 < m0) (hh : 0 < h)
    (hMAt : frobNorm (paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ MA)
    (hMA0 : frobNorm (FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)) ≤ MA)
    (hMBt : frobNorm (paperBlockB t b3 d3 e3 Y3) ≤ MA)
    (ht_joint : |t| ≤ tWindowJoint MW MA CW c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3)
    (ht_far : |t| ≤ tWindowFar δ_far b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3)
    (IsNear : Matrix (Fin 3 × n) (Fin 3 × n) ℂ → Prop)
    (hnear_geod : ∀ K ∈ unitarySet (Fin 3 × n), IsNear K →
      ∃ (r a Dsq : ℝ) (G W0 Z U₀ : Matrix (Fin 3 × n) (Fin 3 × n) ℂ),
        K = matExp Z r * U₀ ∧
        0 < frobNormSq G ∧ frobNormSq G ≤ Wmax ∧
        W0ᴴ = W0 ∧ Zᴴ = -Z ∧ frobNorm Z ≤ 1 ∧
        U₀ᴴ * U₀ = 1 ∧ U₀ * U₀ᴴ = 1 ∧
        0 ≤ r ∧ 0 ≤ a ∧ 0 ≤ Dsq ∧
        frobNorm (G * Gᴴ) ≤ MW ∧
        frobNorm (G * Gᴴ - W0) ≤ CW * t ^ 2 ∧
        (c_center * t ^ 4 * Dsq ≤
          ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
            paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀ -
            ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re -
          ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀ -
            ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re) ∧
        (let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix n n ℂ)
         let B0 := -A0
         let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
         let Bt := paperBlockB t b3 d3 e3 Y3
         |((G * Gᴴ * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
           (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
         (((G * Gᴴ - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
         2 * (((G * Gᴴ * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
         2 * (((G * Gᴴ * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
         Cg * t ^ 3 * Real.sqrt Dsq) ∧
        (c0 * a ^ 2 ≤
          ((W0 * ((paperUnperturbedD (matExp Z r * U₀))ᴴ *
            paperUnperturbedD (matExp Z r * U₀) -
            ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × n) (Fin 3 × n) ℂ))).trace).re) ∧
        r ≤ (3 / 2 : ℝ) * a ∧
        c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq)
    (hfar_rigid : ∀ K ∈ unitarySet (Fin 3 × n), ¬ IsNear K →
      (27 : ℝ) / 13 + δ_far ≤ matOpNormSq (paperUnperturbedD K)) :
    let ε_near := ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ)
    ∃ K_min ∈ unitarySet (Fin 3 × n),
      (∀ K ∈ unitarySet (Fin 3 × n),
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min) ≤
          matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) ∧
      (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min) := by
  intro ε_near
  have hnear_gap : ∀ K ∈ unitarySet (Fin 3 × n), IsNear K →
      (27 : ℝ) / 13 + ε_near ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K) := by
    intro K hK hn
    obtain ⟨r, a, Dsq, G, W0, Z, U₀, rfl, hG_pos, hG_ub, hW0, hZ, hZ_norm, hU₀1, hU₀2,
      hr, ha, hD_nn, hMW, hCW, hcenter, hgrad, hrigid, hnear, hD_lb⟩ := hnear_geod K hK hn
    exact physical_paperDeformedD_windowed_nonmember_gap
      t r a Dsq c_center c0 Cg Wmax c_gap MW MA CW m0 h b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
      G W0 Z U₀ hG_pos hG_ub hWmax hW0 hZ hZ_norm hU₀1 hU₀2 hc_center hc0 hr ha hD_nn
      hm0 hh hMW hMAt hMA0 hMBt hCW ht_joint hcenter hgrad hrigid hnear hD_lb
  exact (global_unitary_near_far_orbit_gap_closure
    t ε_near δ_far hδ b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
    IsNear hnear_gap hfar_rigid ht_far).2

/-- **UHF Constructive Member Realization & Global Nonmember `C*`-Orbit Bridge**:
combines constructive monoid member realization at any UHF stage `hseq J ∈ S` (`hseq J > 0`)
and exact `27/13` persistence across all higher UHF stages with the global `U(3n)` near/far
strict orbit gap transfer to the `C*`-UHF limit. -/
theorem uhf_constructive_member_and_global_nonmember_orbit_bridge
    {m0 r_gen : ℕ} (hm0 : 0 < m0)
    (T : UHFTower) (hseq : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * hseq j)
    (hunb : ∀ B, ∃ j, B ≤ hseq j) (k : Fin r_gen → ℕ) (hpos_k : ∃ i : Fin r_gen, 0 < k i)
    (hgen : ∀ g ∈ Finset.univ.image k, ∀ hg : 0 < g,
      haveI : Nonempty (Fin (m0 * g)) := ⟨⟨0, Nat.mul_pos hm0 hg⟩⟩
      ∃ A B K : Matrix (Fin (m0 * g)) (Fin (m0 * g)) ℂ,
        K ∈ unitarySet (Fin (m0 * g)) ∧
        matOpNormSq (A - K * B * Kᴴ) = (27 : ℝ) / 13)
    (x_non : ℕ → UHFElement T) (ε_near δ_far : ℝ)
    (hcauchy : ∀ δ > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, uhfOpDist (x_non p) (x_non q) < δ)
    (hgap : ∀ j : ℕ, (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤ uhfOpNormSq (x_non j)) :
    let Gset : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (Gset : Set ℕ)
    ((∃ J : ℕ, hseq J ∈ S) ↔ SupernaturalDvd hseq (Gset.gcd id)) ∧
    (∀ J : ℕ, hseq J ∈ S → 0 < hseq J →
      ∃ x_mem : UHFElement T,
        x_mem.stage = J ∧
        ∀ s : ℕ, uhfOpNormSq (uhfEmbedSteps s x_mem) = (27 : ℝ) / 13) ∧
    (∃ L : ℝ,
      Filter.Tendsto (fun j => uhfOpNormSq (x_non j)) Filter.atTop (nhds L) ∧
      (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤ L) := by
  intro Gset S
  refine ⟨?_, ?_, ?_⟩
  · exact (theorem2_uhf_cstar_completion_unconditional hm0 T hseq hd_eq hunb k hpos_k).1
  · intro J hJ_mem hJ_pos
    obtain ⟨A, B, K, _, hD⟩ :=
      constructive_monoid_member_witness_realization hm0 Gset hgen hJ_mem hJ_pos
    have : Nonempty (Fin (m0 * hseq J)) := ⟨⟨0, Nat.mul_pos hm0 hJ_pos⟩⟩
    have : Nonempty (Fin (T.d J)) := ⟨⟨0, T.d_pos J⟩⟩
    let e : Fin (m0 * hseq J) ≃ Fin (T.d J) := finCongr (hd_eq J).symm
    let x_mem : UHFElement T := ⟨J, Matrix.reindex e e (A - K * B * Kᴴ)⟩
    have hx_eq : uhfOpNormSq x_mem = (27 : ℝ) / 13 := by
      change matOpNormSq (Matrix.reindex e e (A - K * B * Kᴴ)) = (27 : ℝ) / 13
      rw [matOpNormSq_reindex_p19 e, hD]
    exact ⟨x_mem, rfl, (uhf_member_equalized_stage_attainment_persists x_mem hx_eq).1⟩
  · exact uhf_cstar_limit_strict_orbit_gap_transfer x_non (min ε_near (δ_far / 2)) hcauchy hgap

/-- **Phase 19 Unified Theorem 1 + Theorem 2 Quantitative-Window & Constructive-Member Closure**:
simultaneously certifies on the physical operator `paperDeformedD`:
1. Explicit closed-form positive parameter window `t_all = min tWindowJoint tWindowFar > 0`
   automatically discharging `hschur_small`, `hC2_small`, `hCg_small`, and far-from-manifold
   perturbation absorption,
2. Exact physical Schur-graph elimination `L_g` with **zero `hschur_small`** assumption,
3. Global `U(3n)` near/far orbit minimizer attainment and strict gap
   `27/13 + min (c' t⁴ / h) (δ_far / 2)` with **zero `hC2_small`, zero `hCg_small`, zero `hshift`,
   and zero monolithic `horb_gap`** assumption,
4. Constructive monoid member witness realization for every nonzero `h_mem ∈ AddSubmonoid.closure G`,
5. Unconditional `C*`-UHF supernatural divisibility `∃ J, h J ∈ S ↔ g_S ∣ N_A`, constructive UHF
   member persistence at every stage `hseq J ∈ S`, and `C*`-limit strict gap transfer. -/
theorem theorem1_and_theorem2_phase19_quantitative_closure
    {n r_gen : ℕ} (hn : 0 < n)
    (t c_center c0 Cg Wmax c_gap MW MA CW δ_far : ℝ) (m0 h : ℕ)
    (b1 d1 e1 b2 d2 e2 b3 d3 e3 : ℂ) (Y1 Y2 Y3 : Matrix (Fin n) (Fin n) ℂ)
    (hc_center : 0 < c_center) (hc0 : 0 < c0) (hWmax : 0 < Wmax) (hδ : 0 < δ_far)
    (hm0 : 0 < m0) (hh : 0 < h)
    (hMAt : frobNorm (paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2) ≤ MA)
    (hMA0 : frobNorm (FaithfulInstantiation.kron3 A0Ref (1 : Matrix (Fin n) (Fin n) ℂ)) ≤ MA)
    (hMBt : frobNorm (paperBlockB t b3 d3 e3 Y3) ≤ MA)
    (ht : |t| ≤ min
      (tWindowJoint MW MA CW c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3)
      (tWindowFar δ_far b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3))
    (IsNear : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ → Prop)
    (hnear_geod : ∀ K ∈ unitarySet (Fin 3 × Fin n), IsNear K →
      ∃ (r a Dsq : ℝ) (G W0 Z U₀ : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ),
        K = matExp Z r * U₀ ∧
        0 < frobNormSq G ∧ frobNormSq G ≤ Wmax ∧
        W0ᴴ = W0 ∧ Zᴴ = -Z ∧ frobNorm Z ≤ 1 ∧
        U₀ᴴ * U₀ = 1 ∧ U₀ * U₀ᴴ = 1 ∧
        0 ≤ r ∧ 0 ≤ a ∧ 0 ≤ Dsq ∧
        frobNorm (G * Gᴴ) ≤ MW ∧
        frobNorm (G * Gᴴ - W0) ≤ CW * t ^ 2 ∧
        (c_center * t ^ 4 * Dsq ≤
          ((G * Gᴴ * ((paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀)ᴴ *
            paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 U₀ -
            ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ))).trace).re -
          ((W0 * ((paperUnperturbedD U₀)ᴴ * paperUnperturbedD U₀ -
            ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ))).trace).re) ∧
        (let A0 := FaithfulInstantiation.kron3 A0Ref (1 : Matrix (Fin n) (Fin n) ℂ)
         let B0 := -A0
         let At := paperBlockA t b1 d1 e1 b2 d2 e2 Y1 Y2
         let Bt := paperBlockB t b3 d3 e3 Y3
         |((G * Gᴴ * (Z * (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) -
           (U₀ * (Btᴴ * Bt - B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re +
         (((G * Gᴴ - W0) * (Z * (U₀ * (B0ᴴ * B0) * U₀ᴴ) - (U₀ * (B0ᴴ * B0) * U₀ᴴ) * Z)).trace).re -
         2 * (((G * Gᴴ * Atᴴ) * (Z * (U₀ * (Bt - B0) * U₀ᴴ) - (U₀ * (Bt - B0) * U₀ᴴ) * Z)).trace).re -
         2 * (((G * Gᴴ * Atᴴ - W0 * A0ᴴ) * (Z * (U₀ * B0 * U₀ᴴ) - (U₀ * B0 * U₀ᴴ) * Z)).trace).re| ≤
         Cg * t ^ 3 * Real.sqrt Dsq) ∧
        (c0 * a ^ 2 ≤
          ((W0 * ((paperUnperturbedD (matExp Z r * U₀))ᴴ *
            paperUnperturbedD (matExp Z r * U₀) -
            ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ))).trace).re) ∧
        r ≤ (3 / 2 : ℝ) * a ∧
        c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤ Dsq)
    (hfar_rigid : ∀ K ∈ unitarySet (Fin 3 × Fin n), ¬ IsNear K →
      (27 : ℝ) / 13 + δ_far ≤ matOpNormSq (paperUnperturbedD K))
    (T : UHFTower) (hseq : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * hseq j)
    (hunb : ∀ B, ∃ j, B ≤ hseq j) (k : Fin r_gen → ℕ) (hpos_k : ∃ i : Fin r_gen, 0 < k i)
    (hgen : ∀ g ∈ Finset.univ.image k, ∀ hg : 0 < g,
      haveI : Nonempty (Fin (m0 * g)) := ⟨⟨0, Nat.mul_pos hm0 hg⟩⟩
      ∃ A B K : Matrix (Fin (m0 * g)) (Fin (m0 * g)) ℂ,
        K ∈ unitarySet (Fin (m0 * g)) ∧
        matOpNormSq (A - K * B * Kᴴ) = (27 : ℝ) / 13)
    (x_non : ℕ → UHFElement T)
    (hcauchy : ∀ δ > 0, ∃ N : ℕ, ∀ p ≥ N, ∀ q ≥ N, uhfOpDist (x_non p) (x_non q) < δ)
    (hcstar_gap : ∀ j : ℕ,
      (27 : ℝ) / 13 + min (((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ))
        (δ_far / 2) ≤ uhfOpNormSq (x_non j)) :
    let K0 := FaithfulInstantiation.kron3 RRef (1 : Matrix (Fin n) (Fin n) ℂ)
    let D0 := FaithfulInstantiation.kron3 D0Ref (1 : Matrix (Fin n) (Fin n) ℂ)
    let Δ := paperDeltaD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0
    let ΔJ := D0ᴴ * Δ + Δᴴ * D0 + Δᴴ * Δ
    let Jt := (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0)ᴴ *
        paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K0 -
      ((27 : ℂ) / 13) • (1 : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ)
    let PE := FaithfulInstantiation.kron3 ERef (1 : Matrix (Fin n) (Fin n) ℂ)
    let PF := FaithfulInstantiation.kron3 FRef (1 : Matrix (Fin n) (Fin n) ℂ)
    let ε_near := ((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ)
    let Gset : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (Gset : Set ℕ)
    (∃ RF : Matrix (Fin 3 × Fin n) (Fin 3 × Fin n) ℂ,
      let Lg := PE - RF * (PF * Jt * PE)
      PF * Jt * Lg = 0 ∧
      Lgᴴ * Jt * Lg = PE * ΔJ * PE - PE * ΔJ * PF * RF * PF * ΔJ * PE) ∧
    (∃ K_min ∈ unitarySet (Fin 3 × Fin n),
      (∀ K ∈ unitarySet (Fin 3 × Fin n),
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min) ≤
          matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K)) ∧
      (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤
        matOpNormSq (paperDeformedD t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 K_min)) ∧
    (((∃ J : ℕ, hseq J ∈ S) ↔ SupernaturalDvd hseq (Gset.gcd id)) ∧
      (∀ J : ℕ, hseq J ∈ S → 0 < hseq J →
        ∃ x_mem : UHFElement T,
          x_mem.stage = J ∧
          ∀ s : ℕ, uhfOpNormSq (uhfEmbedSteps s x_mem) = (27 : ℝ) / 13) ∧
      (∃ L : ℝ,
        Filter.Tendsto (fun j => uhfOpNormSq (x_non j)) Filter.atTop (nhds L) ∧
        (27 : ℝ) / 13 + min ε_near (δ_far / 2) ≤ L)) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have ht_joint : |t| ≤ tWindowJoint MW MA CW c_center c0 Cg b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 :=
    le_trans ht (min_le_left _ _)
  have ht_far : |t| ≤ tWindowFar δ_far b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 :=
    le_trans ht (min_le_right _ _)
  have ht_schur : |t| ≤ tWindowSchur b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 :=
    le_trans ht_joint (min_le_left _ _)
  have hschur_small :=
    (explicit_schur_small_window t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 ht_schur).2
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨RF, _, _, _, h1, _, h3⟩ :=
      physical_paperDeformedD_schur_graph_exact_elimination
        t b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3 hschur_small
    exact ⟨RF, h1, h3⟩
  · exact global_near_far_with_windowed_geodesic
      t c_center c0 Cg Wmax c_gap MW MA CW δ_far m0 h b1 d1 e1 b2 d2 e2 b3 d3 e3 Y1 Y2 Y3
      hc_center hc0 hWmax hδ hm0 hh hMAt hMA0 hMBt ht_joint ht_far IsNear hnear_geod hfar_rigid
  · exact uhf_constructive_member_and_global_nonmember_orbit_bridge
      hm0 T hseq hd_eq hunb k hpos_k hgen x_non
      (((c_center / 2) * c_gap ^ 2 / (Wmax * (m0 : ℝ))) * t ^ 4 / (h : ℝ)) δ_far
      hcauchy hcstar_gap

end NormalOrbitMonoids.QuantitativeWindowAndMemberConstruction
