import Mathlib
import PN6_Three_Copy_SLD
import PN6_Lift
import PN6_Necessity


/-!
# PN6 end-to-end bridge (Lean 4.36.0 / Mathlib)

This module extends the integer certificate file in three directions:
* the Choi witness polynomial is proved nonnegative over Real, not only Int;
* the actual 12-by-12 model Gram matrix is proved positive definite from an
  explicit seven-vector Gram certificate;
* the Douglas-lift identity is connected to the locally-unbiased estimator
  and the exact three-copy covariance, with the rescaling convention from the
  corrected manuscript encoded explicitly.

The remaining construction of the concrete three-copy product-factor matrix
and the corresponding Douglas lift is kept as a separate obligation; the
bridge theorem below states exactly the finite-dimensional data it needs.
-/

open Matrix
open scoped BigOperators Kronecker

namespace PN6ThreeCopySLD

noncomputable section

/-! ## 1. Choi witness over the real field -/

def choiFormReal (a0 a1 a2 b0 b1 b2 : ℝ) : ℝ :=
  a0^2 * b0^2 + a1^2 * b1^2 + a2^2 * b2^2 +
  a0^2 * b1^2 + a1^2 * b2^2 + a2^2 * b0^2 -
  2 * (a0 * a1 * b0 * b1 + a1 * a2 * b1 * b2 + a2 * a0 * b2 * b0)

theorem choi_four_square_identity_real (a0 a1 a2 b0 b1 b2 : ℝ) :
    (b0^2 + b1^2) * choiFormReal a0 a1 a2 b0 b1 b2 =
      ((b0^2 + b1^2) * a0 - b0 * (a1 * b1 + a2 * b2))^2 +
      (a2 * b0^2 - a1 * b1 * b2)^2 +
      (b0 * (a1 * b2 - a2 * b1))^2 +
      (b1 * (a1 * b1 - a2 * b2))^2 := by
  unfold choiFormReal
  ring

theorem choi_biquadratic_nonneg_real (a0 a1 a2 b0 b1 b2 : ℝ) :
    0 ≤ choiFormReal a0 a1 a2 b0 b1 b2 := by
  by_cases hzero : b0 = 0 ∧ b1 = 0
  · rcases hzero with ⟨rfl, rfl⟩
    unfold choiFormReal
    nlinarith [sq_nonneg (a2 * b2), sq_nonneg (a1 * b2)]
  · have hsum : 0 < b0^2 + b1^2 := by
      have h0 : 0 ≤ b0^2 := sq_nonneg b0
      have h1 : 0 ≤ b1^2 := sq_nonneg b1
      by_contra hnot
      have hz : b0^2 + b1^2 = 0 := by linarith
      have hb0 : b0 = 0 := by nlinarith [sq_nonneg b0, sq_nonneg b1]
      have hb1 : b1 = 0 := by nlinarith [sq_nonneg b0, sq_nonneg b1]
      exact hzero ⟨hb0, hb1⟩
    have hid := choi_four_square_identity_real a0 a1 a2 b0 b1 b2
    have hsq : 0 ≤
        ((b0^2 + b1^2) * a0 - b0 * (a1 * b1 + a2 * b2))^2 +
        (a2 * b0^2 - a1 * b1 * b2)^2 +
        (b0 * (a1 * b2 - a2 * b1))^2 +
        (b1 * (a1 * b1 - a2 * b2))^2 := by positivity
    have hprod : 0 ≤ (b0^2 + b1^2) * choiFormReal a0 a1 a2 b0 b1 b2 := by
      rw [hid]
      exact hsq
    exact (mul_nonneg_iff_of_pos_left hsum).mp hprod

/-! ## 2. Strict positivity of the actual model Gram matrix -/

/-- The seven rows whose weighted Gram matrix is exactly 20 H minus I. -/
def h20GapFactor : Matrix (Fin 7) (Fin 12) ℝ :=
  fun k r =>
    match k.val with
    | 0 => if r.val = 0 ∨ r.val = 5 ∨ r.val = 10 then 1 else 0
    | 1 => if r.val = 1 then 1 else if r.val = 4 then 2 else 0
    | 2 => if r.val = 6 then 1 else if r.val = 9 then 2 else 0
    | 3 => if r.val = 8 then 1 else if r.val = 2 then 2 else 0
    | 4 => if r.val = 3 then 1 else 0
    | 5 => if r.val = 7 then 1 else 0
    | _ => if r.val = 11 then 1 else 0

def h20GapWeight : Fin 7 → ℝ
  | ⟨0, _⟩ => 20
  | ⟨1, _⟩ => 10
  | ⟨2, _⟩ => 10
  | ⟨3, _⟩ => 10
  | ⟨4, _⟩ => 2
  | ⟨5, _⟩ => 2
  | ⟨6, _⟩ => 2

def h20GapGram : Matrix (Fin 12) (Fin 12) ℝ :=
  Matrix.conjTranspose h20GapFactor * Matrix.diagonal h20GapWeight * h20GapFactor

/-- Entrywise expansion of the weighted Gram matrix. -/
theorem h20GapGram_apply (r c : Fin 12) :
    h20GapGram r c =
      ∑ k : Fin 7, h20GapWeight k * h20GapFactor k r * h20GapFactor k c := by
  simp [h20GapGram, Matrix.mul_apply, Matrix.diagonal]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- The original integer matrix, interpreted over Real. -/
def h20Explicit : Matrix (Fin 12) (Fin 12) ℝ :=
  fun r c => (PN6ThreeCopySLD.H20 r.val c.val : ℝ)

set_option maxHeartbeats 0 in
/-- Entrywise equality: the exact matrix is I plus the seven-square Gram term. -/
theorem h20Explicit_eq_identity_add_gapGram :
    h20Explicit = (1 : Matrix (Fin 12) (Fin 12) ℝ) + h20GapGram := by
  ext r c
  change (PN6ThreeCopySLD.H20 r.val c.val : ℝ) =
    (if r = c then 1 else 0) + h20GapGram r c
  rw [h20GapGram_apply]
  fin_cases r <;> fin_cases c <;>
    norm_num [h20GapFactor, h20GapWeight, PN6ThreeCopySLD.H20,
      Fin.sum_univ_succ]

theorem h20GapWeight_posSemidef :
    (Matrix.diagonal h20GapWeight : Matrix (Fin 7) (Fin 7) ℝ).PosSemidef := by
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  fin_cases i <;> norm_num [h20GapWeight]

theorem h20GapGram_posSemidef : h20GapGram.PosSemidef := by
  change (Matrix.conjTranspose h20GapFactor * Matrix.diagonal h20GapWeight * h20GapFactor).PosSemidef
  exact h20GapWeight_posSemidef.conjTranspose_mul_mul_same h20GapFactor

/-- The actual matrix 20 H is strictly positive definite, with the explicit
    seven-square lower-bound certificate 20 H = I + A-transpose D A. -/
theorem h20Explicit_posDef : h20Explicit.PosDef := by
  rw [h20Explicit_eq_identity_add_gapGram]
  exact Matrix.PosDef.add_posSemidef Matrix.PosDef.one h20GapGram_posSemidef

/-! ## 3. Douglas lift to estimator derivatives and exact covariance -/

namespace MeasurementBridge

def supportNormSq {M : ℕ} (v : Fin M → Fin 64 → ℝ) (m : Fin M) : ℝ :=
  ∑ a : Fin 64, (v m a)^2

/-- The support probability of either sign outcome at the maximally mixed
    rank-four state on three copies. -/
def outcomeProbability {M : ℕ} (v : Fin M → Fin 64 → ℝ) (m : Fin M) : ℝ :=
  (1 / (2 * 64 : ℝ)) * supportNormSq v m

/-- The SLD derivative for the positive-sign outcome before applying the
    Douglas-lift identity. -/
def rawPositiveDerivative {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (v : Fin M → Fin 64 → ℝ) (k : Fin M → Fin 4032 → ℝ)
    (m : Fin M) (j : Fin 3) : ℝ :=
  (1 / (2 * 64 : ℝ)) *
    ∑ a : Fin 64, v m a * (∑ l : Fin 4032, B j a l * k m l)

/-- The negative-sign derivative is the negative of the positive-sign one. -/
def rawNegativeDerivative {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (v : Fin M → Fin 64 → ℝ) (k : Fin M → Fin 4032 → ℝ)
    (m : Fin M) (j : Fin 3) : ℝ :=
  -rawPositiveDerivative B v k m j

def estimatorPositive {M : ℕ} (u : Fin M → Fin 3 → ℝ)
    (m : Fin M) (i : Fin 3) : ℝ :=
  (20 / 57 : ℝ) * u m i

def estimatorNegative {M : ℕ} (u : Fin M → Fin 3 → ℝ)
    (m : Fin M) (i : Fin 3) : ℝ :=
  -(20 / 57 : ℝ) * u m i

/-- Douglas-lift identity B_j k_m = (u_m)_j v_m, coordinatewise. -/
def IsDouglasLift {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ) : Prop :=
  ∀ m j a, (∑ l : Fin 4032, B j a l * k m l) = u m j * v m a

theorem rawPositiveDerivative_eq {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ)
    (hLift : IsDouglasLift B u v k) (m : Fin M) (j : Fin 3) :
    rawPositiveDerivative B v k m j =
      (1 / (2 * 64 : ℝ)) * u m j * supportNormSq v m := by
  change (∀ m j a, (∑ l : Fin 4032, B j a l * k m l) = u m j * v m a) at hLift
  unfold rawPositiveDerivative supportNormSq
  have hsum :
      (∑ a : Fin 64, v m a * (∑ l : Fin 4032, B j a l * k m l)) =
        u m j * (∑ a : Fin 64, (v m a)^2) := by
    calc
      _ = ∑ a : Fin 64, u m j * (v m a)^2 := by
        apply Finset.sum_congr rfl
        intro a ha
        rw [hLift m j a]
        ring
      _ = u m j * ∑ a : Fin 64, (v m a)^2 := by
        rw [← Finset.mul_sum]
  rw [hsum]
  ring

/-- Matrix whose columns are the product vectors u_m ⊗ v_m. -/
def productFactorMatrix {M : ℕ}
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ) :
    Matrix (Fin 3 × Fin 64) (Fin M) ℝ :=
  fun r m => u m r.1 * v m r.2

/-- The exact Gram-trace identity supplied by the three-copy separability
    decomposition: Tr(H^(3)_{ij}) = 3·4^3·J_ij. -/
def HasPN6GramTrace {M : ℕ} (u : Fin M → Fin 3 → ℝ)
    (v : Fin M → Fin 64 → ℝ) : Prop :=
  ∀ i j,
    (∑ m : Fin M, u m i * u m j * supportNormSq v m) =
      (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0)

/-- The trace identity follows from an exact Gram factorization and the
    partial-trace diagonal of the three-copy Gram operator. -/
theorem hasPN6GramTrace_of_factorization {M : ℕ}
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (H : Matrix (Fin 3 × Fin 64) (Fin 3 × Fin 64) ℝ)
    (hGram : productFactorMatrix u v * (productFactorMatrix u v)ᴴ = H)
    (hTrace : ∀ i j,
      (∑ a : Fin 64, H (i,a) (j,a)) =
        (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0)) :
    HasPN6GramTrace u v := by
  intro i j
  calc
    (∑ m : Fin M, u m i * u m j * supportNormSq v m) =
        ∑ m : Fin M, ∑ a : Fin 64,
          (u m i * v m a) * (u m j * v m a) := by
      apply Finset.sum_congr rfl
      intro m hm
      unfold supportNormSq
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a ha
      ring
    _ = ∑ a : Fin 64, ∑ m : Fin M,
          (u m i * v m a) * (u m j * v m a) := by
      exact Finset.sum_comm
    _ = ∑ a : Fin 64, H (i,a) (j,a) := by
      apply Finset.sum_congr rfl
      intro a ha
      have hentry := congrArg
        (fun Q : Matrix (Fin 3 × Fin 64) (Fin 3 × Fin 64) ℝ => Q (i,a) (j,a))
        hGram
      simpa [productFactorMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        hentry
    _ = (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) :=
      hTrace i j

/-- The symmetric plus/minus outcomes have zero expectation at the reference point. -/
theorem estimator_centered {M : ℕ}
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ) :
    ∀ i,
      (∑ m : Fin M, (
        estimatorPositive u m i * (@outcomeProbability M v m) +
        estimatorNegative u m i * (@outcomeProbability M v m))) = 0 := by
  intro i
  classical
  refine Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin M))) ?_
  intro m hm
  simp [estimatorPositive, estimatorNegative]

theorem rawNegativeDerivative_eq {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ)
    (hLift : IsDouglasLift B u v k) (m : Fin M) (j : Fin 3) :
    (@rawNegativeDerivative M B v k m j) =
      -(1 / (2 * 64 : ℝ)) * u m j * supportNormSq v m := by
  simp [rawNegativeDerivative, rawPositiveDerivative_eq B u v k hLift m j]

/-- Local unbiasedness: the derivative of the estimator mean is exactly I₃. -/
theorem locally_unbiased {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ)
    (hLift : IsDouglasLift B u v k)
    (hGram : HasPN6GramTrace u v) :
    ∀ i j,
      (∑ m : Fin M, (
        estimatorPositive u m i * rawPositiveDerivative B v k m j +
        estimatorNegative u m i * (@rawNegativeDerivative M B v k m j))) =
        if i = j then 1 else 0 := by
  intro i j
  have hterm : ∀ m : Fin M,
      estimatorPositive u m i * rawPositiveDerivative B v k m j +
      estimatorNegative u m i * (@rawNegativeDerivative M B v k m j) =
        (20 / 57 : ℝ) * (1 / 64 : ℝ) *
          (u m i * u m j * supportNormSq v m) := by
    intro m
    rw [rawPositiveDerivative_eq B u v k hLift m j,
        rawNegativeDerivative_eq B u v k hLift m j]
    simp [estimatorPositive, estimatorNegative] <;> ring
  change ∀ i j, (∑ m : Fin M, u m i * u m j * supportNormSq v m) =
    (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) at hGram
  rw [Finset.sum_congr rfl (fun m hm => hterm m), ← Finset.mul_sum]
  rw [hGram i j]
  by_cases hij : i = j
  · norm_num [hij]
  · simp [hij]

/-- Exact covariance of the symmetric plus/minus estimator. -/
theorem covariance_eq_bound {M : ℕ}
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (hGram : HasPN6GramTrace u v) :
    ∀ i j,
      (∑ m : Fin M, (
        estimatorPositive u m i * estimatorPositive u m j *
          (@outcomeProbability M v m) +
        estimatorNegative u m i * estimatorNegative u m j *
          (@outcomeProbability M v m))) =
        (20 / 57 : ℝ) * (if i = j then 1 else 0) := by
  intro i j
  have hterm : ∀ m : Fin M,
      estimatorPositive u m i * estimatorPositive u m j *
          (@outcomeProbability M v m) +
        estimatorNegative u m i * estimatorNegative u m j *
          (@outcomeProbability M v m) =
        (20 / 57 : ℝ)^2 * (1 / 64 : ℝ) *
          (u m i * u m j * supportNormSq v m) := by
    intro m
    simp [estimatorPositive, estimatorNegative, outcomeProbability] ; ring
  change ∀ i j, (∑ m : Fin M, u m i * u m j * supportNormSq v m) =
    (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) at hGram
  rw [Finset.sum_congr rfl (fun m hm => hterm m), ← Finset.mul_sum]
  rw [hGram i j]
  by_cases hij : i = j
  · norm_num [hij]
  · simp [hij]

/-- Corrected rescaling: v_m ↦ t v_m, u_m ↦ u_m/t, with k_m fixed. -/
def rescaleU {M : ℕ} (t : ℝ) (u : Fin M → Fin 3 → ℝ) :=
  fun m i => u m i / t

def rescaleV {M : ℕ} (t : ℝ) (v : Fin M → Fin 64 → ℝ) :=
  fun m a => t * v m a

theorem rescaling_preserves_lift {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (k : Fin M → Fin 4032 → ℝ) (t : ℝ) (ht : t ≠ 0)
    (hLift : IsDouglasLift B u v k) :
    IsDouglasLift B (rescaleU t u) (rescaleV t v) k := by
  change ∀ m j a, (∑ l : Fin 4032, B j a l * k m l) = u m j * v m a at hLift
  intro m j a
  rw [hLift m j a]
  unfold rescaleU rescaleV
  field_simp [ht]

theorem rescaling_preserves_gram_trace {M : ℕ}
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ) (t : ℝ) (ht : t ≠ 0) :
    HasPN6GramTrace u v ↔ HasPN6GramTrace (rescaleU t u) (rescaleV t v) := by
  have hnorm : ∀ m : Fin M,
      supportNormSq (rescaleV t v) m = t^2 * supportNormSq v m := by
    intro m
    unfold supportNormSq rescaleV
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
  constructor
  · intro h
    change ∀ i j, (∑ m : Fin M, u m i * u m j * supportNormSq v m) =
      (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) at h
    intro i j
    have hterm : ∀ m : Fin M,
        rescaleU t u m i * rescaleU t u m j *
          supportNormSq (rescaleV t v) m =
        u m i * u m j * supportNormSq v m := by
      intro m
      unfold rescaleU
      rw [hnorm m]
      field_simp [ht]
    calc
      (∑ m : Fin M, rescaleU t u m i * rescaleU t u m j *
          supportNormSq (rescaleV t v) m)
          = ∑ m : Fin M, u m i * u m j * supportNormSq v m := by
              apply Finset.sum_congr rfl
              intro m hm
              exact hterm m
      _ = (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) := h i j
  · intro h
    change ∀ i j, (∑ m : Fin M, rescaleU t u m i * rescaleU t u m j *
      supportNormSq (rescaleV t v) m) =
      (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) at h
    intro i j
    have hterm : ∀ m : Fin M,
        rescaleU t u m i * rescaleU t u m j *
          supportNormSq (rescaleV t v) m =
        u m i * u m j * supportNormSq v m := by
      intro m
      unfold rescaleU
      rw [hnorm m]
      field_simp [ht]
    calc
      (∑ m : Fin M, u m i * u m j * supportNormSq v m)
          = ∑ m : Fin M, rescaleU t u m i * rescaleU t u m j *
              supportNormSq (rescaleV t v) m := by
              apply Finset.sum_congr rfl
              intro m hm
              symm
              exact hterm m
      _ = (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) := h i j


/-- Three-copy Gram entries, scaled by 20, in the actual 64-dimensional
tensor support. The three base-four digits label the three support factors. -/
def threeCopyH20 (i j : Fin 3) (a b : Fin 64) : Int :=
  let a0 := a.val / 16
  let a1 := a.val / 4 % 4
  let a2 := a.val % 4
  let b0 := b.val / 16
  let b1 := b.val / 4 % 4
  let b2 := b.val % 4
  (if a1 = b1 ∧ a2 = b2 then H20 (4*i.val+a0) (4*j.val+b0) else 0) +
  (if a0 = b0 ∧ a2 = b2 then H20 (4*i.val+a1) (4*j.val+b1) else 0) +
  (if a0 = b0 ∧ a1 = b1 then H20 (4*i.val+a2) (4*j.val+b2) else 0)

def threeCopyGram : Matrix (Fin 3 × Fin 64) (Fin 3 × Fin 64) ℝ :=
  fun r c => (threeCopyH20 r.1 c.1 r.2 c.2 : ℝ) / 20

set_option trace.profiler true in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem threeCopyH20_partialTrace :
    ∀ i j : Fin 3,
      (∑ a : Fin 64, threeCopyH20 i j a a) =
        if i = j then (3648 : Int) else 0 := by
  decide

theorem threeCopyGram_partialTrace (i j : Fin 3) :
    (∑ a : Fin 64, threeCopyGram (i,a) (j,a)) =
      (3 * 64 * (19 / 20 : ℝ)) * (if i = j then 1 else 0) := by
  change (∑ a : Fin 64, (threeCopyH20 i j a a : ℝ) / 20) = _
  rw [← Finset.sum_div]
  have h := threeCopyH20_partialTrace i j
  by_cases hij : i = j
  · subst j
    simp at h
    have hc : (∑ a : Fin 64, (threeCopyH20 i i a a : ℝ)) = 3648 := by
      exact_mod_cast h
    rw [hc]
    norm_num
  · simp [hij] at h ⊢
    have hc : (∑ a : Fin 64, (threeCopyH20 i j a a : ℝ)) = 0 := by
      exact_mod_cast h
    rw [hc] <;> norm_num


/-- Select one tensor digit and encode the other two as a Fin 16 index. -/
def copyDigit (k : Fin 3) (a : Fin 64) : Nat :=
  match k.val with
  | 0 => a.val / 16
  | 1 => a.val / 4 % 4
  | _ => a.val % 4

def copyRest (k : Fin 3) (a : Fin 64) : Nat :=
  match k.val with
  | 0 => a.val % 16
  | 1 => 4 * (a.val / 16) + a.val % 4
  | _ => a.val / 4

def copyIndex (k : Fin 3) (r : Fin 3 × Fin 64) : Fin 12 × Fin 16 :=
  (⟨4*r.1.val + copyDigit k r.2, by
      have hi := r.1.isLt
      have ha := r.2.isLt
      fin_cases k <;> simp [copyDigit] <;> omega⟩,
   ⟨copyRest k r.2, by
      have ha := r.2.isLt
      fin_cases k <;> simp [copyRest] <;> omega⟩)

theorem copyIndex_injective (k : Fin 3) : Function.Injective (copyIndex k) := by
  intro r c h
  rcases r with ⟨i,a⟩
  rcases c with ⟨j,b⟩
  have h1 := congrArg (fun x : Fin 12 × Fin 16 => x.1.val) h
  have h2 := congrArg (fun x : Fin 12 × Fin 16 => x.2.val) h
  have ha := a.isLt
  have hb := b.isLt
  have hi := i.isLt
  have hj := j.isLt
  change 4*i.val + copyDigit k a = 4*j.val + copyDigit k b at h1
  change copyRest k a = copyRest k b at h2
  fin_cases k <;> simp [copyDigit, copyRest] at h1 h2
  all_goals
    apply Prod.ext
    · apply Fin.ext
      change i.val = j.val
      omega
    · apply Fin.ext
      change a.val = b.val
      omega

def copyBlock (k : Fin 3) : Matrix (Fin 3 × Fin 64) (Fin 3 × Fin 64) ℝ :=
  (h20Explicit ⊗ₖ (1 : Matrix (Fin 16) (Fin 16) ℝ)).submatrix
    (copyIndex k) (copyIndex k)

theorem copyBlock_posDef (k : Fin 3) : (copyBlock k).PosDef := by
  unfold copyBlock
  exact (h20Explicit_posDef.kronecker Matrix.PosDef.one).submatrix
    (copyIndex_injective k)

theorem copyRest_zero_eq (a b : Fin 64) :
    a.val % 16 = b.val % 16 ↔
      a.val / 4 % 4 = b.val / 4 % 4 ∧ a.val % 4 = b.val % 4 := by
  omega

theorem copyRest_one_eq (a b : Fin 64) :
    4*(a.val/16)+a.val%4 = 4*(b.val/16)+b.val%4 ↔
      a.val/16 = b.val/16 ∧ a.val%4 = b.val%4 := by
  omega

theorem copyRest_two_eq (a b : Fin 64) :
    a.val/4 = b.val/4 ↔
      a.val/16 = b.val/16 ∧ a.val/4%4 = b.val/4%4 := by
  omega

/-- The actual three-copy Gram is a positive multiple of the sum of
three reindexed Kronecker products. -/
theorem threeCopyGram_eq_sum_copyBlocks :
    threeCopyGram = (1 / 20 : ℝ) •
      (copyBlock 0 + copyBlock 1 + copyBlock 2) := by
  ext r c
  rcases r with ⟨i,a⟩
  rcases c with ⟨j,b⟩
  simp [threeCopyGram, threeCopyH20, copyBlock, Matrix.submatrix,
    Matrix.kronecker_apply, copyIndex, copyDigit, copyRest, h20Explicit,
    Matrix.one_apply, Fin.ext_iff, copyRest_zero_eq, copyRest_one_eq,
    copyRest_two_eq]
  split_ifs <;> ring

theorem threeCopyGram_posDef : threeCopyGram.PosDef := by
  rw [threeCopyGram_eq_sum_copyBlocks]
  exact (((copyBlock_posDef 0).add (copyBlock_posDef 1)).add
    (copyBlock_posDef 2)).smul (by norm_num : (0 : ℝ) < 1/20)

/-- The stacked support-complement SLD block. -/
def stackedSLDBlock (B : Fin 3 → Fin 64 → Fin 4032 → ℝ) :
    Matrix (Fin 3 × Fin 64) (Fin 4032) ℝ :=
  fun r l => B r.1 r.2 l

/-- Composition of the finite-dimensional construction: from a concrete
product factorization of the PN6 Gram and a full-row-rank SLD block matrix,
obtain the same scaled vectors in a normalized positive POVM and a locally
unbiased estimator with the exact three-copy covariance. The factorization
and SLD block hypotheses are explicit outstanding model obligations. -/
theorem exists_saturating_paired_measurement_of_gram {M : ℕ}
    (B : Fin 3 → Fin 64 → Fin 4032 → ℝ)
    (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
    (hX : productFactorMatrix u v * (productFactorMatrix u v)ᴴ = threeCopyGram)
    (hB : stackedSLDBlock B * (stackedSLDBlock B)ᴴ = threeCopyGram) :
    ∃ (u' : Fin M → Fin 3 → ℝ) (v' : Fin M → Fin 64 → ℝ)
      (k : Fin M → Fin 4032 → ℝ),
      IsDouglasLift B u' v' k ∧
      HasPN6GramTrace u' v' ∧
      (∀ m sign, (FiniteMeasurement.pairedEffect
        (FiniteMeasurement.supportEmbed v')
        (FiniteMeasurement.complementEmbed k) m sign).PosSemidef) ∧
      (FiniteMeasurement.residualEffect (FiniteMeasurement.supportEmbed v')
        (FiniteMeasurement.complementEmbed k)).PosSemidef ∧
      FiniteMeasurement.pairedTotal (FiniteMeasurement.supportEmbed v')
        (FiniteMeasurement.complementEmbed k) +
      FiniteMeasurement.residualEffect (FiniteMeasurement.supportEmbed v')
        (FiniteMeasurement.complementEmbed k) = 1 ∧
      (∀ i j, (∑ m : Fin M,
        (estimatorPositive u' m i * rawPositiveDerivative B v' k m j +
         estimatorNegative u' m i * rawNegativeDerivative B v' k m j)) =
        if i = j then 1 else 0) ∧
      (∀ i j, (∑ m : Fin M,
        (estimatorPositive u' m i * estimatorPositive u' m j * outcomeProbability v' m +
         estimatorNegative u' m i * estimatorNegative u' m j * outcomeProbability v' m)) =
        (20 / 57 : ℝ) * (if i = j then 1 else 0)) := by
  let BM := stackedSLDBlock B
  have hBM : BM * BMᴴ = threeCopyGram := hB
  have hPos : (BM * BMᴴ).PosDef := by rw [hBM]; exact threeCopyGram_posDef
  have hEq : FiniteMeasurement.productFactorMatrix u v *
      (FiniteMeasurement.productFactorMatrix u v)ᴴ = BM * BMᴴ := by
    change productFactorMatrix u v * (productFactorMatrix u v)ᴴ = _
    rw [hX, hBM]
  obtain ⟨K, hK, hcoord⟩ := FiniteMeasurement.lift_coordinate BM u v hPos hEq
  let k : Fin M → Fin 4032 → ℝ := fun m l => K l m
  have hLift : IsDouglasLift B u v k := hcoord
  have hKK : (∑ m : Fin M, Matrix.vecMulVec (k m) (k m)) = K * Kᴴ := by
    ext x y
    simp [k, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec]
  have hContract : (1 - ∑ m : Fin M, Matrix.vecMulVec (k m) (k m) :
      Matrix (Fin 4032) (Fin 4032) ℝ).PosSemidef := by
    rw [hKK]
    exact hK
  obtain ⟨t, ht, hEffects, hResidual, hComplete⟩ :=
    FiniteMeasurement.exists_paired_POVM_from_complement_contraction v k hContract
  have hTrace := hasPN6GramTrace_of_factorization u v threeCopyGram hX
    threeCopyGram_partialTrace
  have hLift' := rescaling_preserves_lift B u v k t (ne_of_gt ht) hLift
  have hTrace' := (rescaling_preserves_gram_trace u v t (ne_of_gt ht)).mp hTrace
  exact ⟨rescaleU t u, rescaleV t v, k, hLift', hTrace',
    hEffects, hResidual, hComplete,
    locally_unbiased B (rescaleU t u) (rescaleV t v) k hLift' hTrace',
    covariance_eq_bound (rescaleU t u) (rescaleV t v) hTrace'⟩


/-! A real product-vector realization of the 9-by-9 certificate A. -/

abbrev AOrbitIndex := Fin 4 × Fin 3 × Fin 8

def aWeight (g : AOrbitIndex) : Int :=
  match g.1.val with
  | 0 => 55
  | 1 => 180
  | 2 => 30
  | _ => 27

def aSign (s : Fin 8) (i : Fin 3) : Int :=
  if s.val / (2 ^ i.val) % 2 = 0 then 1 else -1

def aBaseU (n : Fin 4) : Nat → Int :=
  match n.val with
  | 0 => vecAt3 1 1 1
  | 1 => vecAt3 1 0 0
  | 2 => vecAt3 1 2 0
  | _ => vecAt3 1 1 1

def aBaseV (n : Fin 4) : Nat → Int :=
  match n.val with
  | 0 => vecAt3 1 1 1
  | 1 => vecAt3 0 0 1
  | 2 => vecAt3 2 1 0
  | _ => vecAt3 2 1 1

def aU (g : AOrbitIndex) (i : Fin 3) : Int :=
  aSign g.2.2 i * aBaseU g.1 ((i.val + 3 - g.2.1.val) % 3)

def aV (g : AOrbitIndex) (a : Fin 3) : Int :=
  aSign g.2.2 a * aBaseV g.1 ((a.val + 3 - g.2.1.val) % 3)

set_option trace.profiler true in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem aOrbitExpanded :
    ∀ i a j b : Fin 3,
      (∑ g : AOrbitIndex,
        aWeight g * (aU g i * aV g a) * (aU g j * aV g b)) =
      168 * targetA (3*i.val+a.val) (3*j.val+b.val) := by
  decide

def aRealU (g : AOrbitIndex) (i : Fin 3) : ℝ :=
  Real.sqrt ((aWeight g : ℝ) / (168 * 20)) * (aU g i : ℝ)

def aRealV (g : AOrbitIndex) (a : Fin 3) : ℝ := (aV g a : ℝ)

/-- Certificate A, expressed as an actual sum of real product-vector
outer products with no separability hypothesis. -/
theorem aRealFactorization (i a j b : Fin 3) :
    (∑ g : AOrbitIndex,
      (aRealU g i * aRealV g a) * (aRealU g j * aRealV g b)) =
      (targetA (3*i.val+a.val) (3*j.val+b.val) : ℝ) / 20 := by
  have hc : (∑ g : AOrbitIndex,
        (aWeight g : ℝ) * ((aU g i : ℝ) * (aV g a : ℝ)) *
          ((aU g j : ℝ) * (aV g b : ℝ))) =
      168 * (targetA (3*i.val+a.val) (3*j.val+b.val) : ℝ) := by
    exact_mod_cast aOrbitExpanded i a j b
  have hterm (g : AOrbitIndex) :
      (aRealU g i * aRealV g a) * (aRealU g j * aRealV g b) =
        ((aWeight g : ℝ) * ((aU g i : ℝ) * (aV g a : ℝ)) *
          ((aU g j : ℝ) * (aV g b : ℝ))) / (168 * 20) := by
    have hw : 0 ≤ (aWeight g : ℝ) / (168 * 20) := by
      rcases g with ⟨n, sh, sg⟩
      fin_cases n <;> norm_num [aWeight]
    unfold aRealU aRealV
    calc
      _ = (Real.sqrt ((aWeight g : ℝ) / (168 * 20)))^2 *
          ((aU g i : ℝ) * (aV g a : ℝ)) *
          ((aU g j : ℝ) * (aV g b : ℝ)) := by ring
      _ = _ := by rw [Real.sq_sqrt hw]; ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.sum_div, hc]
  ring


/-! Certificate B as a finite family of actual product vectors. -/
abbrev BOrbitIndex := Fin 17 × Fin 3 × Fin 2 × Fin 8

def bBaseWeight (n : Fin 17) : Int :=
  match n.val with
  | 0 => 55330387200
  | 1 => 437812000
  | 2 => 1496662200
  | 3 => 305551600
  | 4 => 3238559550
  | 5 => 2126304
  | 6 => 970398675
  | 7 => 1793114400
  | 8 => 768477600
  | 9 => 176747400
  | 10 => 795528000
  | 11 => 387343800
  | 12 => 13832596800
  | 13 => 2485938600
  | 14 => 1038770784
  | 15 => 4923288000
  | _ => 874355850

def bBaseU (n : Fin 17) : Nat → Int :=
  match n.val with
  | 0 => get3 (-2) 1 (-1)
  | 1 => get3 3 0 0
  | 2 => get3 2 (-2) 2
  | 3 => get3 3 (-3) 3
  | 4 => get3 3 0 0
  | 5 => get3 5 0 0
  | 6 => get3 0 4 0
  | 7 => get3 3 0 (-3)
  | 8 => get3 0 3 0
  | 9 => get3 3 2 2
  | 10 => get3 4 2 3
  | 11 => get3 0 (-3) 3
  | 12 => get3 3 (-2) 0
  | 13 => get3 4 2 3
  | 14 => get3 5 0 0
  | 15 => get3 (-1) 2 (-3)
  | _ => get3 (-2) 2 (-4)

def bBaseV (n : Fin 17) : Nat → Int :=
  match n.val with
  | 0 => get9 0 1 0 (-1) 0 0 1 (-1) 1
  | 1 => get9 1 0 0 0 0 0 0 0 (-3)
  | 2 => get9 1 (-1) 1 (-1) 1 (-1) 1 (-1) 1
  | 3 => get9 1 (-2) 2 (-2) 1 (-2) 2 (-2) 1
  | 4 => get9 0 0 0 0 0 (-2) 0 (-2) 0
  | 5 => get9 (-2) 0 0 0 1 0 0 0 4
  | 6 => get9 (-3) 0 0 0 2 0 0 0 0
  | 7 => get9 0 (-2) 0 2 0 (-2) 0 2 0
  | 8 => get9 0 (-2) 0 2 0 0 0 0 0
  | 9 => get9 1 0 2 0 (-1) 1 2 1 2
  | 10 => get9 2 0 2 0 (-1) 1 2 1 3
  | 11 => get9 (-2) 0 0 0 1 (-2) 0 (-2) 2
  | 12 => get9 0 0 (-2) 0 0 1 2 (-1) 0
  | 13 => get9 (-1) 0 (-2) 0 0 (-2) (-2) (-2) (-3)
  | 14 => get9 2 0 0 0 (-1) 0 0 0 (-5)
  | 15 => get9 1 1 0 1 (-2) 2 0 2 (-2)
  | _ => get9 1 2 0 2 (-2) 2 0 2 (-2)

def bSign (s : Fin 8) (i : Nat) : Int :=
  if s.val / (2 ^ i) % 2 = 0 then 1 else -1

def bU (g : BOrbitIndex) (i : Fin 3) : Int :=
  bSign g.2.2.2 i.val * bBaseU g.1 ((i.val + g.2.1.val) % 3)

def bV (g : BOrbitIndex) (a : Fin 9) : Int :=
  let a0 := a.val / 3
  let a1 := a.val % 3
  let x0 := (a0 + g.2.1.val) % 3
  let x1 := (a1 + g.2.1.val) % 3
  let idx := if g.2.2.1.val = 0 then 3*x0+x1 else 3*x1+x0
  bSign g.2.2.2 a0 * bSign g.2.2.2 a1 * bBaseV g.1 idx

-- Split the finite computation by the two parameter indices; this keeps
-- the individual kernel certificates substantially smaller than a single
-- decision over all 729 entries.
set_option trace.profiler true in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem bOrbitExpanded (i j : Fin 3) :
    ∀ a b : Fin 9,
      (∑ g : BOrbitIndex,
        bBaseWeight g.1 * (bU g i * bV g a) * (bU g j * bV g b)) =
      denomB * targetB (9*i.val+a.val) (9*j.val+b.val) := by
  fin_cases i <;> fin_cases j <;> decide

def bRealU (g : BOrbitIndex) (i : Fin 3) : ℝ :=
  Real.sqrt ((bBaseWeight g.1 : ℝ) / ((denomB : ℝ) * 10)) * (bU g i : ℝ)

def bRealV (g : BOrbitIndex) (a : Fin 9) : ℝ := (bV g a : ℝ)

theorem bRealFactorization (i j : Fin 3) (a b : Fin 9) :
    (∑ g : BOrbitIndex,
      (bRealU g i * bRealV g a) * (bRealU g j * bRealV g b)) =
      (targetB (9*i.val+a.val) (9*j.val+b.val) : ℝ) / 10 := by
  have hc : (∑ g : BOrbitIndex,
        (bBaseWeight g.1 : ℝ) * ((bU g i : ℝ) * (bV g a : ℝ)) *
          ((bU g j : ℝ) * (bV g b : ℝ))) =
      (denomB : ℝ) * (targetB (9*i.val+a.val) (9*j.val+b.val) : ℝ) := by
    exact_mod_cast bOrbitExpanded i j a b
  have hterm (g : BOrbitIndex) :
      (bRealU g i * bRealV g a) * (bRealU g j * bRealV g b) =
        ((bBaseWeight g.1 : ℝ) * ((bU g i : ℝ) * (bV g a : ℝ)) *
          ((bU g j : ℝ) * (bV g b : ℝ))) / ((denomB : ℝ) * 10) := by
    have hw : 0 ≤ (bBaseWeight g.1 : ℝ) / ((denomB : ℝ) * 10) := by
      rcases g with ⟨n, sh, sw, sg⟩
      fin_cases n <;> norm_num [bBaseWeight, denomB]
    unfold bRealU bRealV
    calc
      _ = (Real.sqrt ((bBaseWeight g.1 : ℝ) / ((denomB : ℝ) * 10)))^2 *
          ((bU g i : ℝ) * (bV g a : ℝ)) *
          ((bU g j : ℝ) * (bV g b : ℝ)) := by ring
      _ = _ := by rw [Real.sq_sqrt hw]; ring
  rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.sum_div, hc]
  norm_num [denomB]
  <;> ring


/-! ## 4. Assembly of all eight orthogonal support sectors

A pair component is embedded with the spectator digit fixed. Its weight is
one when the spectator is 3, and one half otherwise. Consequently the
all-active sector is the half-sum of the three embedded pair certificates.
-/

def aLocal (k : Fin 3) (a : Fin 64) : Fin 3 :=
  ⟨copyDigit k a % 3, Nat.mod_lt _ (by decide)⟩

def bLocal (k : Fin 3) (a : Fin 64) : Fin 9 :=
  ⟨3 * (copyRest k a / 4 % 3) + copyRest k a % 4 % 3, by omega⟩

def inSingle (k : Fin 3) (a : Fin 64) : Prop :=
  copyDigit k a < 3 ∧ copyRest k a = 15

def inPair (k : Fin 3) (s : Fin 4) (a : Fin 64) : Prop :=
  copyDigit k a = s.val ∧ copyRest k a / 4 < 3 ∧ copyRest k a % 4 < 3

instance (k : Fin 3) (a : Fin 64) : Decidable (inSingle k a) :=
  by unfold inSingle; infer_instance

instance (k : Fin 3) (s : Fin 4) (a : Fin 64) : Decidable (inPair k s a) :=
  by unfold inPair; infer_instance

def sectorA20 (k : Fin 3) (i j : Fin 3) (a b : Fin 64) : Int :=
  if inSingle k a ∧ inSingle k b then
    targetA (3*i.val+(aLocal k a).val) (3*j.val+(aLocal k b).val)
  else 0

def sectorB20 (k : Fin 3) (s : Fin 4) (i j : Fin 3) (a b : Fin 64) : Int :=
  if inPair k s a ∧ inPair k s b then
    (if s.val = 3 then 2 else 1) *
    targetB (9*i.val+(bLocal k a).val) (9*j.val+(bLocal k b).val)
  else 0

/-- Remaining scalar identity: the all-inactive sector has weight 9,
and each two-active sector has an additional weight 3. -/
def diagonalWeight20 (a : Fin 64) : Int :=
  if a.val = 63 then 9
  else if (∃ k : Fin 3, inPair k 3 a) then 3 else 0

def sectorZero20 (i j : Fin 3) (a b : Fin 64) : Int :=
  if i = j ∧ a = b then diagonalWeight20 a else 0

set_option trace.profiler true in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Entrywise sector assembly checked over integers, before taking square
roots of any weights. No separability or positivity premise is needed. -/
theorem threeCopy_sector_assembly (i j : Fin 3) :
    ∀ a b : Fin 64,
      threeCopyH20 i j a b =
      sectorZero20 i j a b + (∑ k : Fin 3, sectorA20 k i j a b) +
        ∑ k : Fin 3, ∑ s : Fin 4, sectorB20 k s i j a b := by
  fin_cases i <;> fin_cases j <;> decide

abbrev FullOrbitIndex :=
  (Fin 3 × Fin 64) ⊕ ((Fin 3 × AOrbitIndex) ⊕ (Fin 3 × Fin 4 × BOrbitIndex))

def zeroU (g : Fin 3 × Fin 64) (i : Fin 3) : ℝ :=
  if g.1 = i then Real.sqrt ((diagonalWeight20 g.2 : ℝ) / 20) else 0

def zeroV (g : Fin 3 × Fin 64) (a : Fin 64) : ℝ := if g.2 = a then 1 else 0

def embeddedAV (k : Fin 3) (g : AOrbitIndex) (a : Fin 64) : ℝ :=
  if inSingle k a then aRealV g (aLocal k a) else 0

def pairWeight (s : Fin 4) : ℝ := if s.val = 3 then 1 else 1/2

def embeddedBU (s : Fin 4) (g : BOrbitIndex) (i : Fin 3) : ℝ :=
  Real.sqrt (pairWeight s) * bRealU g i

def embeddedBV (k : Fin 3) (s : Fin 4) (g : BOrbitIndex) (a : Fin 64) : ℝ :=
  if inPair k s a then bRealV g (bLocal k a) else 0

def fullU (g : FullOrbitIndex) (i : Fin 3) : ℝ :=
  match g with
  | Sum.inl n => zeroU n i
  | Sum.inr (Sum.inl (_, h)) => aRealU h i
  | Sum.inr (Sum.inr (_, s, h)) => embeddedBU s h i

def fullV (g : FullOrbitIndex) (a : Fin 64) : ℝ :=
  match g with
  | Sum.inl n => zeroV n a
  | Sum.inr (Sum.inl (k, h)) => embeddedAV k h a
  | Sum.inr (Sum.inr (k, s, h)) => embeddedBV k s h a

theorem zeroSectorFactorization (i j : Fin 3) (a b : Fin 64) :
    (∑ g : Fin 3 × Fin 64, (zeroU g i * zeroV g a) *
      (zeroU g j * zeroV g b)) =
      (sectorZero20 i j a b : ℝ) / 20 := by
  have hw : 0 ≤ (diagonalWeight20 a : ℝ) / 20 := by
    unfold diagonalWeight20
    split_ifs <;> norm_num
  rw [Finset.sum_eq_single (i,a)]
  · by_cases hij : i = j
    · subst j
      by_cases hab : a = b
      · subst b
        simp only [zeroU, zeroV, sectorZero20, if_pos rfl, one_mul, mul_one]
        rw [← pow_two, Real.sq_sqrt hw]
      · simp [zeroU, zeroV, sectorZero20, hab]
    · simp [zeroU, zeroV, sectorZero20, hij]
  · intro g _ hne
    by_cases hi : g.1 = i
    · have ha : g.2 ≠ a := by
        intro ha
        exact hne (Prod.ext hi ha)
      simp [zeroV, ha]
    · simp [zeroU, hi]
  · simp

theorem embeddedAFactorization (k : Fin 3) (i j : Fin 3) (a b : Fin 64) :
    (∑ g : AOrbitIndex,
      (aRealU g i * embeddedAV k g a) * (aRealU g j * embeddedAV k g b)) =
      (sectorA20 k i j a b : ℝ) / 20 := by
  by_cases ha : inSingle k a <;> by_cases hb : inSingle k b
  · simpa [embeddedAV, sectorA20, ha, hb] using
      aRealFactorization i (aLocal k a) j (aLocal k b)
  · simp [embeddedAV, sectorA20, ha, hb]
  · simp [embeddedAV, sectorA20, ha, hb]
  · simp [embeddedAV, sectorA20, ha, hb]

theorem embeddedBFactorization (k : Fin 3) (s : Fin 4)
    (i j : Fin 3) (a b : Fin 64) :
    (∑ g : BOrbitIndex,
      (embeddedBU s g i * embeddedBV k s g a) *
      (embeddedBU s g j * embeddedBV k s g b)) =
      (sectorB20 k s i j a b : ℝ) / 20 := by
  by_cases ha : inPair k s a <;> by_cases hb : inPair k s b
  · have hw : 0 ≤ pairWeight s := by
      unfold pairWeight
      split_ifs <;> norm_num
    have hterm (g : BOrbitIndex) :
        (embeddedBU s g i * embeddedBV k s g a) *
        (embeddedBU s g j * embeddedBV k s g b) =
        pairWeight s * ((bRealU g i * bRealV g (bLocal k a)) *
          (bRealU g j * bRealV g (bLocal k b))) := by
      simp only [embeddedBU, embeddedBV, ha, hb, if_true]
      calc
        _ = (Real.sqrt (pairWeight s))^2 *
          ((bRealU g i * bRealV g (bLocal k a)) *
            (bRealU g j * bRealV g (bLocal k b))) := by ring
        _ = _ := by rw [Real.sq_sqrt hw]
    rw [Finset.sum_congr rfl (fun g _ => hterm g), ← Finset.mul_sum,
      bRealFactorization]
    by_cases h : s.val = 3 <;>
      simp [pairWeight, sectorB20, ha, hb, h] <;> ring
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]
  · simp [embeddedBU, embeddedBV, sectorB20, ha, hb]

/-- The complete three-copy Gram admits an explicit real product
decomposition on the parameter/support bipartition. -/
theorem fullSectorFactorization (i j : Fin 3) (a b : Fin 64) :
    (∑ g : FullOrbitIndex, (fullU g i * fullV g a) * (fullU g j * fullV g b)) =
      threeCopyGram (i,a) (j,b) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  change (∑ g : Fin 3 × Fin 64, (zeroU g i * zeroV g a) * (zeroU g j * zeroV g b)) +
      ((∑ g : Fin 3 × AOrbitIndex,
        (aRealU g.2 i * embeddedAV g.1 g.2 a) *
        (aRealU g.2 j * embeddedAV g.1 g.2 b)) +
       (∑ g : Fin 3 × Fin 4 × BOrbitIndex,
        (embeddedBU g.2.1 g.2.2 i * embeddedBV g.1 g.2.1 g.2.2 a) *
        (embeddedBU g.2.1 g.2.2 j * embeddedBV g.1 g.2.1 g.2.2 b))) = _
  rw [zeroSectorFactorization, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have ha : (∑ k : Fin 3, ∑ g : AOrbitIndex,
      (aRealU g i * embeddedAV k g a) * (aRealU g j * embeddedAV k g b)) =
      ∑ k : Fin 3, (sectorA20 k i j a b : ℝ) / 20 := by
    apply Finset.sum_congr rfl
    intro k _
    exact embeddedAFactorization k i j a b
  have hb : (∑ k : Fin 3, ∑ g : Fin 4 × BOrbitIndex,
      (embeddedBU g.1 g.2 i * embeddedBV k g.1 g.2 a) *
      (embeddedBU g.1 g.2 j * embeddedBV k g.1 g.2 b)) =
      ∑ k : Fin 3, ∑ s : Fin 4, (sectorB20 k s i j a b : ℝ) / 20 := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro s _
    exact embeddedBFactorization k s i j a b
  rw [ha, hb]
  simp_rw [← Finset.sum_div]
  have h := threeCopy_sector_assembly i j a b
  change _ = (threeCopyH20 i j a b : ℝ) / 20
  rw [h]
  push_cast
  ring

/-- Reindex the finite explicit factor family by Fin M, as required by
the measurement-construction theorem. -/
theorem exists_threeCopy_productFactorization :
    ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ),
      productFactorMatrix u v * (productFactorMatrix u v)ᴴ = threeCopyGram := by
  let e := (Fintype.equivFin FullOrbitIndex).symm
  refine ⟨Fintype.card FullOrbitIndex, fun g => fullU (e g),
    fun g => fullV (e g), ?_⟩
  ext r c
  rcases r with ⟨i,a⟩
  rcases c with ⟨j,b⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, productFactorMatrix,
    star_trivial]
  calc
    (∑ g : Fin (Fintype.card FullOrbitIndex),
        (fullU (e g) i * fullV (e g) a) * (fullU (e g) j * fullV (e g) b)) =
      ∑ g : FullOrbitIndex,
        (fullU g i * fullV g a) * (fullU g j * fullV g b) :=
      Equiv.sum_comp e (fun g =>
        (fullU g i * fullV g a) * (fullU g j * fullV g b))
    _ = threeCopyGram (i,a) (j,b) := fullSectorFactorization i j a b




/-! ## 5. Concrete one-copy factor and three-copy single-excitation block -/

section
open scoped MatrixOrder

/-- A real square factor of the single-copy Gram, supplied by the
positive square-root theorem for finite real matrices. -/
theorem exists_baseSLDFactor :
    ∃ C : Matrix (Fin 12) (Fin 12) ℝ,
      C * Cᴴ = (1 / 20 : ℝ) • h20Explicit := by
  have hp : ((1 / 20 : ℝ) • h20Explicit).PosDef :=
    h20Explicit_posDef.smul (by norm_num : (0 : ℝ) < 1/20)
  obtain ⟨X, hX⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hp.posSemidef.nonneg
  refine ⟨Xᴴ, ?_⟩
  simpa [star_eq_conjTranspose] using hX.symm
end

/-- The one-complement-excitation columns of the three-copy SLD block.
The other two tensor factors stay in their support spaces. -/
abbrev ExcitationIndex := Fin 3 × Fin 12 × Fin 16

abbrev ComplementIndex := ExcitationIndex ⊕ Fin 3456

def excitationEntry (C : Matrix (Fin 12) (Fin 12) ℝ)
    (k : Fin 3) (r : Fin 3 × Fin 64) (q : Fin 12) (d : Fin 16) : ℝ :=
  C (copyIndex k r).1 q * (if d = (copyIndex k r).2 then 1 else 0)

def physicalBlockEntry (C : Matrix (Fin 12) (Fin 12) ℝ)
    (r : Fin 3 × Fin 64) (l : ComplementIndex) : ℝ :=
  match l with
  | Sum.inl (k,q,d) => excitationEntry C k r q d
  | Sum.inr _ => 0

def complementIndexEquiv : Fin 4032 ≃ ComplementIndex :=
  (Fintype.equivFinOfCardEq (show Fintype.card ComplementIndex = 4032 by decide)).symm

def threeCopySLDBlock (C : Matrix (Fin 12) (Fin 12) ℝ) :
    Fin 3 → Fin 64 → Fin 4032 → ℝ :=
  fun i a l => physicalBlockEntry C (i,a) (complementIndexEquiv l)

theorem excitation_inner_sum (C : Matrix (Fin 12) (Fin 12) ℝ)
    (k : Fin 3) (r c : Fin 3 × Fin 64) (q : Fin 12) :
    (∑ d : Fin 16, excitationEntry C k r q d * excitationEntry C k c q d) =
      C (copyIndex k r).1 q * C (copyIndex k c).1 q *
        (if (copyIndex k r).2 = (copyIndex k c).2 then 1 else 0) := by
  rw [Finset.sum_eq_single (copyIndex k r).2]
  · simp [excitationEntry]
  · intro d _ hd
    simp [excitationEntry, hd]
  · simp

theorem excitation_copy_gram (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit)
    (k : Fin 3) (r c : Fin 3 × Fin 64) :
    (∑ q : Fin 12, ∑ d : Fin 16,
      excitationEntry C k r q d * excitationEntry C k c q d) =
      (1 / 20 : ℝ) * copyBlock k r c := by
  simp_rw [excitation_inner_sum]
  rw [← Finset.sum_mul]
  have h := congrArg (fun A : Matrix (Fin 12) (Fin 12) ℝ =>
    A (copyIndex k r).1 (copyIndex k c).1) hC
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    Matrix.smul_apply, smul_eq_mul] at h
  rw [h]
  simp [copyBlock, Matrix.submatrix, Matrix.kronecker_apply, Matrix.one_apply]
  <;> ring

set_option trace.profiler true in
/-- The physical three-copy block uses one-complement excitations of the
same one-copy block C. Its Gram is exactly the already-certified operator. -/
theorem threeCopySLDBlock_gram (C : Matrix (Fin 12) (Fin 12) ℝ)
    (hC : C * Cᴴ = (1 / 20 : ℝ) • h20Explicit) :
    stackedSLDBlock (threeCopySLDBlock C) *
      (stackedSLDBlock (threeCopySLDBlock C))ᴴ = threeCopyGram := by
  ext r c
  rw [threeCopyGram_eq_sum_copyBlocks]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial,
    stackedSLDBlock, threeCopySLDBlock]
  rw [Equiv.sum_comp complementIndexEquiv, Fintype.sum_sum_type]
  simp only [physicalBlockEntry, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Fintype.sum_prod_type]
  have hsum : (∑ k : Fin 3, ∑ qd : Fin 12 × Fin 16,
      excitationEntry C k r qd.1 qd.2 *
      excitationEntry C k c qd.1 qd.2) =
      ∑ k : Fin 3, (1 / 20 : ℝ) * copyBlock k r c := by
    apply Finset.sum_congr rfl
    intro k _
    rw [Fintype.sum_prod_type]
    exact excitation_copy_gram C hC k r c
  rw [hsum]
  norm_num [Fin.sum_univ_succ, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply]
  <;> ring


set_option trace.profiler true in
/-- Unconditional existence of the real finite-dimensional three-copy
construction with a common one-copy SLD factor. This states the positive
normalized measurement and the exact local derivative/covariance identities.
The connection to a smooth complex density-matrix model and the smaller-copy
unattainability argument are separate statistical-model obligations. -/
theorem exists_concrete_threeCopy_saturation :
    ∃ (C : Matrix (Fin 12) (Fin 12) ℝ) (M : ℕ)
      (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 64 → ℝ)
      (k : Fin M → Fin 4032 → ℝ),
      C * Cᴴ = (1 / 20 : ℝ) • h20Explicit ∧
      IsDouglasLift (threeCopySLDBlock C) u v k ∧
      HasPN6GramTrace u v ∧
      (∀ m sign, (FiniteMeasurement.pairedEffect
        (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k) m sign).PosSemidef) ∧
      (FiniteMeasurement.residualEffect (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k)).PosSemidef ∧
      FiniteMeasurement.pairedTotal (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k) +
      FiniteMeasurement.residualEffect (FiniteMeasurement.supportEmbed v)
        (FiniteMeasurement.complementEmbed k) = 1 ∧
      (∀ i, (∑ m : Fin M,
        (estimatorPositive u m i * outcomeProbability v m +
         estimatorNegative u m i * outcomeProbability v m)) = 0) ∧
      (∀ i j, (∑ m : Fin M,
        (estimatorPositive u m i * rawPositiveDerivative (threeCopySLDBlock C) v k m j +
         estimatorNegative u m i * rawNegativeDerivative (threeCopySLDBlock C) v k m j)) =
        if i = j then 1 else 0) ∧
      (∀ i j, (∑ m : Fin M,
        (estimatorPositive u m i * estimatorPositive u m j * outcomeProbability v m +
         estimatorNegative u m i * estimatorNegative u m j * outcomeProbability v m)) =
        (20 / 57 : ℝ) * (if i = j then 1 else 0)) := by
  obtain ⟨C, hC⟩ := exists_baseSLDFactor
  obtain ⟨M, u, v, hX⟩ := exists_threeCopy_productFactorization
  obtain ⟨u', v', k, hLift, hTrace, hEffects, hResidual, hComplete, hLocal, hCov⟩ :=
    exists_saturating_paired_measurement_of_gram (threeCopySLDBlock C) u v hX
      (threeCopySLDBlock_gram C hC)
  exact ⟨C, M, u', v', k, hC, hLift, hTrace, hEffects, hResidual,
    hComplete, estimator_centered u' v', hLocal, hCov⟩


/-! ## 6. Witness obstruction for the two compressed smaller-copy Grams

The parameter factor is real, while the support factor is allowed to be
complex, as in the SLD equality/separability characterization.
-/

def compressedW (r c : Fin 3 × Fin 3) : Int :=
  choiW (3*r.1.val+r.2.val) (3*c.1.val+c.2.val)

def witnessFunctional (H : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) : ℝ :=
  ∑ r, ∑ c, (compressedW r c : ℝ) * H r c

def realProduct (u v : Fin 3 → ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => (u r.1 * v r.2) * (u c.1 * v c.2)

theorem witnessFunctional_realProduct (u v : Fin 3 → ℝ) :
    witnessFunctional (realProduct u v) =
      choiFormReal (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  unfold witnessFunctional realProduct
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Finset.sum_empty]
  norm_num [compressedW, choiW, choiFormReal]
  ring

theorem witnessFunctional_realProduct_nonneg (u v : Fin 3 → ℝ) :
    0 ≤ witnessFunctional (realProduct u v) := by
  rw [witnessFunctional_realProduct]
  exact choi_biquadratic_nonneg_real (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

theorem witnessFunctional_add (H K : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    witnessFunctional (H+K) = witnessFunctional H + witnessFunctional K := by
  simp [witnessFunctional, mul_add, Finset.sum_add_distrib]

theorem witnessFunctional_sum {M : ℕ}
    (H : Fin M → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    witnessFunctional (∑ m, H m) = ∑ m, witnessFunctional (H m) := by
  unfold witnessFunctional
  simp only [Matrix.sum_apply, Finset.mul_sum]
  calc
    _ = ∑ r : Fin 3 × Fin 3, ∑ m : Fin M, ∑ c : Fin 3 × Fin 3,
        (compressedW r c : ℝ) * H m r c := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

def complexProductRealPart (u : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => u r.1 * u c.1 * (v r.2 * star (v c.2)).re

theorem complexProductRealPart_eq (u : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    complexProductRealPart u v =
      realProduct u (fun a => (v a).re) + realProduct u (fun a => (v a).im) := by
  ext r c
  simp [complexProductRealPart, realProduct, Complex.mul_re, Complex.star_def]
  ring

theorem witnessFunctional_complexProduct_nonneg (u : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    0 ≤ witnessFunctional (complexProductRealPart u v) := by
  rw [complexProductRealPart_eq, witnessFunctional_add]
  exact add_nonneg (witnessFunctional_realProduct_nonneg u (fun a => (v a).re))
    (witnessFunctional_realProduct_nonneg u (fun a => (v a).im))

def compressedH1Int (r c : Fin 3 × Fin 3) : Int :=
  H20 (4*r.1.val+r.2.val) (4*c.1.val+c.2.val)

def compressedH2Int (r c : Fin 3 × Fin 3) : Int :=
  compressedH1Int r c +
    (if r.2 = c.2 then H20 (4*r.1.val+3) (4*c.1.val+3) else 0)

def compressedH1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => (compressedH1Int r c : ℝ) / 20

def compressedH2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => (compressedH2Int r c : ℝ) / 20

theorem compressed_witness_integer_values :
    (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      compressedW r c * compressedH1Int r c) = -24 ∧
    (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      compressedW r c * compressedH2Int r c) = -6 := by
  decide

theorem compressed_witness_values :
    witnessFunctional compressedH1 = -6/5 ∧
    witnessFunctional compressedH2 = -3/10 := by
  have h1 : (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      (compressedW r c : ℝ) * (compressedH1Int r c : ℝ)) = -24 := by
    exact_mod_cast compressed_witness_integer_values.1
  have h2 : (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      (compressedW r c : ℝ) * (compressedH2Int r c : ℝ)) = -6 := by
    exact_mod_cast compressed_witness_integer_values.2
  constructor
  · unfold witnessFunctional compressedH1
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [h1]
    norm_num
  · unfold witnessFunctional compressedH2
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [h2]
    norm_num

/-- No finite real-parameter/complex-support separable decomposition can
represent either compressed smaller-copy Gram. The positive weights can be
absorbed into the real parameter vectors. -/
theorem compressed_smaller_copy_not_separable :
    (¬ ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 3 → ℂ),
      compressedH1 = ∑ m, complexProductRealPart (u m) (v m)) ∧
    (¬ ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 3 → ℂ),
      compressedH2 = ∑ m, complexProductRealPart (u m) (v m)) := by
  constructor
  · rintro ⟨M, u, v, h⟩
    have hw : 0 ≤ witnessFunctional compressedH1 := by
      rw [h, witnessFunctional_sum]
      exact Finset.sum_nonneg fun m _ =>
        witnessFunctional_complexProduct_nonneg (u m) (v m)
    rw [compressed_witness_values.1] at hw
    norm_num at hw
  · rintro ⟨M, u, v, h⟩
    have hw : 0 ≤ witnessFunctional compressedH2 := by
      rw [h, witnessFunctional_sum]
      exact Finset.sum_nonneg fun m _ =>
        witnessFunctional_complexProduct_nonneg (u m) (v m)
    rw [compressed_witness_values.2] at hw
    norm_num at hw


/-- Apply the direct rank-one equality proof to either of the two PN6
compressed Grams. The two cases correspond to the one-copy and two-copy
support projections. This eliminates the external separability theorem
from the finite rank-one obstruction. -/
theorem smallerCopy_rankOne_trace_saturation_impossible
    {s c : Type*} [Fintype s] [Fintype c] [DecidableEq c] {M : ℕ}
    (B : Matrix (Fin 3 × s) c ℂ) (W : Matrix c (Fin M) ℂ)
    (theta : Fin M → Fin 3 → ℝ) (v : Fin M → s → ℂ)
    (d lam : ℝ) (hlam : 0 < lam)
    (hContract : (1 - W * Wᴴ).PosSemidef)
    (hTrace : (∑ r : Fin 3 × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card (Fin 3) : ℝ))
    (hLocal : Necessity.crossEnergy theta v (B * W) =
      d * (Fintype.card (Fin 3) : ℝ))
    (f : Fin 3 → s)
    (hCompressed :
      (fun (r a : Fin 3 × Fin 3) =>
        ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re :
          Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH1 ∨
      (fun (r a : Fin 3 × Fin 3) =>
        ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re :
          Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH2) :
    Necessity.estimatorEnergy theta v ≠ d * (Fintype.card (Fin 3) : ℝ) / lam := by
  let Q : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
    fun r a => (compressedW r a : ℝ)
  apply Necessity.trace_saturation_excluded_by_witness_of_contraction B W theta v d lam
    hlam hContract hTrace hLocal f Q
  · intro u z
    exact witnessFunctional_complexProduct_nonneg u z
  · change witnessFunctional (fun r a =>
      ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re) < 0
    rcases hCompressed with h | h
    · rw [h, compressed_witness_values.1]
      norm_num
    · rw [h, compressed_witness_values.2]
      norm_num

end MeasurementBridge

end

end PN6ThreeCopySLD
