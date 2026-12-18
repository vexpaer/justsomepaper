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

The bridge theorem below states the finite-dimensional data needed for the
concrete three-copy product-factor matrix and Douglas lift. The construction
is supplied downstream in `PN6_Physical.lean`, with the smooth statistical-model
connection proved in `PN6_StatisticalBridge.lean`.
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
    simp [estimatorPositive, estimatorNegative]; ring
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
    rw [hc]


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
    copyIndex, copyDigit, copyRest, h20Explicit,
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
and SLD block hypotheses are explicit inputs to this bridge; downstream
constructions in `PN6_Physical.lean` and `PN6_StatisticalBridge.lean` establish
the concrete measurement and its statistical-model connection. -/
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
    simp [k, Matrix.mul_apply, Matrix.vecMulVec]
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

end MeasurementBridge

end

end PN6ThreeCopySLD
