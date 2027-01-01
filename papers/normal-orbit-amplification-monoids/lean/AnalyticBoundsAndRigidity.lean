import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic
import TraceEstimatesAndPinching

namespace NormalOrbitMonoids.AnalyticBounds

open Matrix NormalOrbitMonoids.TraceEstimates

private lemma conjTranspose_finset_sum {n ι : Type*} [Fintype n] (s : Finset ι)
    (f : ι → Matrix n n ℂ) :
    (∑ i ∈ s, f i)ᴴ = ∑ i ∈ s, (f i)ᴴ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.conjTranspose_add, ih]

private lemma frobNormSq_neg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNormSq (-A) = frobNormSq A := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_neg]

/-- Conjugation-transpose invariance of the Frobenius squared norm: `‖Aᴴ‖_F^2 = ‖A‖_F^2`. -/\ntheorem frobNormSq_conjTranspose {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNormSq (Aᴴ) = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.normSq_apply]

/-- Scalar homogeneity of the Frobenius squared norm: `‖c • A‖_F^2 = |c|^2 ‖A‖_F^2`. -/\ntheorem frobNormSq_smul {n : Type*} [Fintype n] (c : ℂ) (A : Matrix n n ℂ) :
    frobNormSq (c • A) = Complex.normSq c * frobNormSq A := by
  unfold frobNormSq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_mul]

/-- Exact Frobenius parallelogram identity: `‖A + B‖_F^2 + ‖A - B‖_F^2 = 2‖A‖_F^2 + 2‖B‖_F^2`. -/\ntheorem frobNormSq_parallelogram {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNormSq (A + B) + frobNormSq (A - B) = 2 * frobNormSq A + 2 * frobNormSq B := by
  unfold frobNormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply]
  ring

/-- Quadratic triangle bound `‖A + B‖_F^2 ≤ 2‖A‖_F^2 + 2‖B‖_F^2`. -/\ntheorem frobNormSq_add_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNormSq (A + B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  linarith [frobNormSq_parallelogram A B, frobNormSq_nonneg (A - B)]

private lemma frobNormSq_sub_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNormSq (A - B) ≤ 2 * frobNormSq A + 2 * frobNormSq B := by
  linarith [frobNormSq_parallelogram A B, frobNormSq_nonneg (A + B)]

/-- Left unitary invariance of the Frobenius squared norm: `Uᴴ U = I → ‖U A‖_F^2 = ‖A‖_F^2`. -/\ntheorem frobNormSq_unitary_mul_left {n : Type*} [Fintype n] [DecidableEq n]
    (U A : Matrix n n ℂ) (hU : Uᴴ * U = 1) :
    frobNormSq (U * A) = frobNormSq A := by
  rw [← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace]
  have h : (U * A)ᴴ * (U * A) = Aᴴ * A := by
    calc (U * A)ᴴ * (U * A)
        = Aᴴ * (Uᴴ * U) * A := by rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = Aᴴ * A := by rw [hU, Matrix.mul_one]
  rw [h]

/-- Right unitary invariance of the Frobenius squared norm: `U Uᴴ = I → ‖A U‖_F^2 = ‖A‖_F^2`. -/\ntheorem frobNormSq_unitary_mul_right {n : Type*} [Fintype n] [DecidableEq n]
    (A U : Matrix n n ℂ) (hU : U * Uᴴ = 1) :
    frobNormSq (A * U) = frobNormSq A := by
  rw [← frobNormSq_conjTranspose (A * U), Matrix.conjTranspose_mul,
    frobNormSq_unitary_mul_left Uᴴ Aᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hU),
    frobNormSq_conjTranspose]

private lemma frobNormSq_add_of_left_orth {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (hAB : Aᴴ * B = 0) :
    frobNormSq (A + B) = frobNormSq A + frobNormSq B := by
  have hBA : Bᴴ * A = 0 := by
    have h := congrArg Matrix.conjTranspose hAB
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero] at h
    exact h
  rw [← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace]
  have hmul : (A + B)ᴴ * (A + B) = Aᴴ * A + Bᴴ * B := by
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hAB, hBA]
    simp
  rw [hmul, Matrix.trace_add, Complex.add_re]

private lemma frobNormSq_sum_of_left_orth {n ι : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix n n ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (f i)ᴴ * f j = 0) :
    frobNormSq (∑ i ∈ s, f i) = ∑ i ∈ s, frobNormSq (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNormSq]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have hcross : (f a)ᴴ * (∑ i ∈ s, f i) = 0 := by
        rw [Matrix.mul_sum]
        refine Finset.sum_eq_zero fun i hi => ?_
        have hne : a ≠ i := fun h => ha (h ▸ hi)
        exact horth a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) hne
      rw [frobNormSq_add_of_left_orth (f a) (∑ i ∈ s, f i) hcross]
      rw [ih fun i hi j hj hne =>
        horth i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne]

private lemma frobNormSq_sum_of_right_orth {n ι : Type*} [Fintype n]
    (s : Finset ι) (f : ι → Matrix n n ℂ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → f i * (f j)ᴴ = 0) :
    frobNormSq (∑ i ∈ s, f i) = ∑ i ∈ s, frobNormSq (f i) := by
  rw [← frobNormSq_conjTranspose, conjTranspose_finset_sum]
  rw [frobNormSq_sum_of_left_orth s (fun i => (f i)ᴴ)]
  · refine Finset.sum_congr rfl fun i _ => frobNormSq_conjTranspose (f i)
  · intro i hi j hj hne
    rw [Matrix.conjTranspose_conjTranspose]
    exact horth i hi j hj hne

/-- Pythagorean left projection split: for any orthogonal projection `P`,
`‖A‖_F^2 = ‖P A‖_F^2 + ‖(I - P) A‖_F^2`. -/\ntheorem frobNormSq_proj_mul_left_split {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℂ) (hP_herm : Pᴴ = P) (hP_idem : P * P = P) :
    frobNormSq A = frobNormSq (P * A) + frobNormSq ((1 - P) * A) := by
  have hsum : A = P * A + (1 - P) * A := by
    rw [← Matrix.add_mul, add_sub_cancel, Matrix.one_mul]
  have horth : (P * A)ᴴ * ((1 - P) * A) = 0 := by
    have hP1P : P * (1 - P) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hP_idem, sub_self]
    calc (P * A)ᴴ * ((1 - P) * A)
        = Aᴴ * (P * (1 - P)) * A := by
            rw [Matrix.conjTranspose_mul, hP_herm]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hP1P, Matrix.mul_zero, Matrix.zero_mul]
  conv_lhs => rw [hsum]
  exact frobNormSq_add_of_left_orth (P * A) ((1 - P) * A) horth

/-- Pythagorean right projection split: for any orthogonal projection `P`,
`‖A‖_F^2 = ‖A P‖_F^2 + ‖A (I - P)‖_F^2`. -/\ntheorem frobNormSq_mul_proj_right_split {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℂ) (hP_herm : Pᴴ = P) (hP_idem : P * P = P) :
    frobNormSq A = frobNormSq (A * P) + frobNormSq (A * (1 - P)) := by
  have h := frobNormSq_proj_mul_left_split P Aᴴ hP_herm hP_idem
  have h1 : (P * Aᴴ)ᴴ = A * P := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hP_herm]
  have h2 : ((1 - P) * Aᴴ)ᴴ = A * (1 - P) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
  rw [frobNormSq_conjTranspose, ← frobNormSq_conjTranspose (P * Aᴴ),
    ← frobNormSq_conjTranspose ((1 - P) * Aᴴ), h1, h2] at h
  exact h

private lemma frobNormSq_proj_mul_left_le {n : Type*} [Fintype n] [DecidableEq n]
    (P A : Matrix n n ℂ) (hP_herm : Pᴴ = P) (hP_idem : P * P = P) :
    frobNormSq (P * A) ≤ frobNormSq A := by
  linarith [frobNormSq_proj_mul_left_split P A hP_herm hP_idem, frobNormSq_nonneg ((1 - P) * A)]

private lemma frobNormSq_mul_proj_right_le {n : Type*} [Fintype n] [DecidableEq n]
    (A P : Matrix n n ℂ) (hP_herm : Pᴴ = P) (hP_idem : P * P = P) :
    frobNormSq (A * P) ≤ frobNormSq A := by
  linarith [frobNormSq_mul_proj_right_split A P hP_herm hP_idem, frobNormSq_nonneg (A * (1 - P))]

private lemma frobNormSq_left_partition_sum {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (P : α → Matrix n n ℂ) (W : Matrix n n ℂ)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1) :
    frobNormSq W = ∑ a : α, frobNormSq (P a * W) := by
  have hW : W = ∑ a : α, P a * W := by
    rw [← Matrix.sum_mul, hP_sum, Matrix.one_mul]
  conv_lhs => rw [hW]
  refine frobNormSq_sum_of_left_orth Finset.univ (fun a => P a * W) ?_
  intro a _ b _ hab
  calc (P a * W)ᴴ * (P b * W)
      = Wᴴ * (P a * P b) * W := by
          rw [Matrix.conjTranspose_mul, hP_herm a]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hP_orth a b, if_neg hab, Matrix.mul_zero, Matrix.zero_mul]

private lemma frobNormSq_right_partition_sum {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (P : α → Matrix n n ℂ) (W : Matrix n n ℂ)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1) :
    frobNormSq W = ∑ b : α, frobNormSq (W * P b) := by
  have hW : W = ∑ b : α, W * P b := by
    rw [← Matrix.mul_sum, hP_sum, Matrix.mul_one]
  conv_lhs => rw [hW]
  refine frobNormSq_sum_of_right_orth Finset.univ (fun b => W * P b) ?_
  intro a _ b _ hab
  calc (W * P a) * (W * P b)ᴴ
      = W * (P a * P b) * Wᴴ := by
          rw [Matrix.conjTranspose_mul, hP_herm b]
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hP_orth a b, if_neg hab, Matrix.mul_zero, Matrix.zero_mul]

/-- Exact block-wise Pythagorean decomposition of the Frobenius squared norm under any
complete orthogonal spectral partition: `‖W‖_F^2 = ∑_{a,b} ‖P_a W P_b‖_F^2`. -/\ntheorem frobNormSq_block_sum {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (P : α → Matrix n n ℂ) (W : Matrix n n ℂ)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1) :
    frobNormSq W = ∑ a : α, ∑ b : α, frobNormSq (P a * W * P b) := by
  rw [frobNormSq_left_partition_sum P W hP_herm hP_orth hP_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact frobNormSq_right_partition_sum P (P a * W) hP_herm hP_orth hP_sum

private lemma block_of_pinch {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (P : α → Matrix n n ℂ) (V : Matrix n n ℂ)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0) (a b : α) :
    P a * pinch P V * P b = if a = b then P a * V * P a else 0 := by
  unfold pinch
  rw [Matrix.mul_sum, Matrix.sum_mul]
  have hterm : ∀ c : α, P a * (P c * V * P c) * P b =
      if c = a ∧ c = b then P a * V * P a else 0 := by
    intro c
    calc P a * (P c * V * P c) * P b
        = (P a * P c) * V * (P c * P b) := by simp only [Matrix.mul_assoc]
      _ = (if a = c then P a else 0) * V * (if c = b then P c else 0) := by
            rw [hP_orth a c, hP_orth c b]
      _ = if c = a ∧ c = b then P a * V * P a else 0 := by
            by_cases hca : c = a <;> by_cases hcb : c = b
            · subst hca; subst hcb; simp
            · subst hca; simp [hcb]
            · subst hcb; have hac : a ≠ c := fun h => hca h.symm; simp [hca, hac]
            · have hac : a ≠ c := fun h => hca h.symm; simp [hca, hcb, hac]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  by_cases hab : a = b
  · subst hab
    simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hnot : ¬ (c = a ∧ c = b) := fun ⟨h1, h2⟩ => hab (h1.symm.trans h2)
    simp [hnot]

private lemma block_of_sub_pinch {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (P : α → Matrix n n ℂ) (V : Matrix n n ℂ)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0) (a b : α) :
    P a * (V - pinch P V) * P b = if a = b then 0 else P a * V * P b := by
  rw [Matrix.mul_sub, Matrix.sub_mul, block_of_pinch P V hP_orth a b]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

/-- Exact Pythagorean splitting for spectral pinching:
`‖𝒫_P(V)‖_F^2 + ‖V - 𝒫_P(V)‖_F^2 = ‖V‖_F^2`. -/\ntheorem frobNormSq_pinch_split {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (P : α → Matrix n n ℂ) (V : Matrix n n ℂ)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1) :
    frobNormSq (pinch P V) + frobNormSq (V - pinch P V) = frobNormSq V := by
  rw [frobNormSq_block_sum P (pinch P V) hP_herm hP_orth hP_sum,
    frobNormSq_block_sum P (V - pinch P V) hP_herm hP_orth hP_sum,
    frobNormSq_block_sum P V hP_herm hP_orth hP_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [block_of_pinch P V hP_orth a b, block_of_sub_pinch P V hP_orth a b]
  by_cases hab : a = b
  · subst hab; simp [frobNormSq]
  · simp [hab, frobNormSq]

private lemma spectral_comm_block {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X V : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0) (a b : α) :
    P a * (X * V - V * X) * P b = (lam a - lam b) • (P a * V * P b) := by
  have hL : P a * X = lam a • P a := by
    rw [hX, Matrix.mul_sum]; simp [hP_orth]
  have hR : X * P b = lam b • P b := by
    rw [hX, Matrix.sum_mul]; simp [hP_orth]
  calc P a * (X * V - V * X) * P b
      = (P a * X) * V * P b - P a * V * (X * P b) := by
          rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    _ = (lam a • P a) * V * P b - P a * V * (lam b • P b) := by rw [hL, hR]
    _ = (lam a - lam b) • (P a * V * P b) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, sub_smul]

/-- Unconditional dimension-uniform spectral-gap pinching bound (Lemma 1 & Section 5.3):
if the distinct eigenvalues of `X = ∑_a λ_a P_a` satisfy `|λ_a - λ_b|^2 ≥ δ^2`, then
`δ^2 ‖V - 𝒫_X(V)‖_F^2 ≤ ‖[X, V]‖_F^2`. -/\ntheorem spectral_gap_pinching_frob_bound {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X V : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ) (δ : ℝ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1)
    (hgap : ∀ a b, a ≠ b → δ ^ 2 ≤ Complex.normSq (lam a - lam b)) :
    δ ^ 2 * frobNormSq (V - pinch P V) ≤ frobNormSq (X * V - V * X) := by
  rw [frobNormSq_block_sum P (V - pinch P V) hP_herm hP_orth hP_sum,
    frobNormSq_block_sum P (X * V - V * X) hP_herm hP_orth hP_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [block_of_sub_pinch P V hP_orth a b, spectral_comm_block X V lam P hX hP_orth a b]
  by_cases hab : a = b
  · subst hab
    simp [frobNormSq]
  · simp only [hab, ↓reduceIte, frobNormSq_smul]
    exact mul_le_mul_of_nonneg_right (hgap a b hab) (frobNormSq_nonneg (P a * V * P b))

/-- Quantitative Lemma 1 transposition trace error bound (Section 2):
`δ^2 |tr([X, Z] V)|^2 ≤ ‖[X, Z]‖_F^2 · ‖[X, V]‖_F^2` for spectral gap `δ`. -/\ntheorem trace_comm_mul_sq_bound {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X Z V : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ) (δ : ℝ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1)
    (hgap : ∀ a b, a ≠ b → δ ^ 2 ≤ Complex.normSq (lam a - lam b)) :
    δ ^ 2 * Complex.normSq (Matrix.trace ((X * Z - Z * X) * V)) ≤
      frobNormSq (X * Z - Z * X) * frobNormSq (X * V - V * X) := by
  rw [trace_comm_mul_eq_sub_pinch X Z V lam P hX hP_orth]
  have hcs := hilbert_schmidt_cauchy_schwarz (X * Z - Z * X)ᴴ (V - pinch P V)
  rw [Matrix.conjTranspose_conjTranspose, frobNormSq_conjTranspose] at hcs
  have h1 : δ ^ 2 * Complex.normSq (Matrix.trace ((X * Z - Z * X) * (V - pinch P V))) ≤
      frobNormSq (X * Z - Z * X) * (δ ^ 2 * frobNormSq (V - pinch P V)) := by
    have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg δ)
    linarith
  have h2 := mul_le_mul_of_nonneg_left
    (spectral_gap_pinching_frob_bound X V lam P δ hX hP_herm hP_orth hP_sum hgap)
    (frobNormSq_nonneg (X * Z - Z * X))
  exact le_trans h1 h2

/-- Quantitative Lemma 1 spectral-triple symmetrization error bound (Section 2):
`|tr(P Q R) - tr(P Q R Q)|^2 ≤ ‖[P, Q]‖_F^2 · ‖[Q, R]‖_F^2` for any orthogonal projection `Q`. -/\ntheorem trace_proj_triple_symm_error_sq_bound {n : Type*} [Fintype n] [DecidableEq n]
    (P Q R : Matrix n n ℂ) (hQ_herm : Qᴴ = Q) (hQ_idem : Q * Q = Q) :
    Complex.normSq (Matrix.trace (P * Q * R) - Matrix.trace (P * Q * R * Q)) ≤
      frobNormSq (P * Q - Q * P) * frobNormSq (Q * R - R * Q) := by
  rw [trace_proj_triple_error_two_commutators P Q R hQ_idem]
  have h1Q_herm : (1 - Q)ᴴ = 1 - Q := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQ_herm]
  have h1Q_idem : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ_idem]
    abel
  have hcs := hilbert_schmidt_cauchy_schwarz
    ((1 - Q) * (P * Q - Q * P))ᴴ ((Q * R - R * Q) * (1 - Q))
  rw [Matrix.conjTranspose_conjTranspose, frobNormSq_conjTranspose] at hcs
  have hL : frobNormSq ((1 - Q) * (P * Q - Q * P)) ≤ frobNormSq (P * Q - Q * P) :=
    frobNormSq_proj_mul_left_le (1 - Q) (P * Q - Q * P) h1Q_herm h1Q_idem
  have hR : frobNormSq ((Q * R - R * Q) * (1 - Q)) ≤ frobNormSq (Q * R - R * Q) :=
    frobNormSq_mul_proj_right_le (Q * R - R * Q) (1 - Q) h1Q_herm h1Q_idem
  have hmul : frobNormSq ((1 - Q) * (P * Q - Q * P)) * frobNormSq ((Q * R - R * Q) * (1 - Q)) ≤
      frobNormSq (P * Q - Q * P) * frobNormSq (Q * R - R * Q) :=
    mul_le_mul hL hR (frobNormSq_nonneg _) (frobNormSq_nonneg _)
  exact le_trans hcs hmul

/-- Spectral operator-norm bound on Frobenius norm (left multiplication):
if `Y = ∑_a λ_a P_a` with `|λ_a|^2 ≤ M^2`, then `‖Y S‖_F^2 ≤ M^2 ‖S‖_F^2`. -/\ntheorem frobNormSq_spectral_mul_left_le {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (Y S : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ) (M : ℝ)
    (hY : Y = ∑ a : α, lam a • P a)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1)
    (hM : ∀ a, Complex.normSq (lam a) ≤ M ^ 2) :
    frobNormSq (Y * S) ≤ M ^ 2 * frobNormSq S := by
  rw [frobNormSq_left_partition_sum P (Y * S) hP_herm hP_orth hP_sum,
    frobNormSq_left_partition_sum P S hP_herm hP_orth hP_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hPaY : P a * Y = lam a • P a := by
    rw [hY, Matrix.mul_sum]; simp [hP_orth]
  rw [← Matrix.mul_assoc, hPaY, Matrix.smul_mul, frobNormSq_smul]
  exact mul_le_mul_of_nonneg_right (hM a) (frobNormSq_nonneg (P a * S))

/-- Spectral operator-norm bound on Frobenius norm (right multiplication):
if `Y = ∑_a λ_a P_a` with `|λ_a|^2 ≤ M^2`, then `‖S Y‖_F^2 ≤ M^2 ‖S‖_F^2`. -/\ntheorem frobNormSq_spectral_mul_right_le {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (S Y : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ) (M : ℝ)
    (hY : Y = ∑ a : α, lam a • P a)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1)
    (hM : ∀ a, Complex.normSq (lam a) ≤ M ^ 2) :
    frobNormSq (S * Y) ≤ M ^ 2 * frobNormSq S := by
  rw [frobNormSq_right_partition_sum P (S * Y) hP_herm hP_orth hP_sum,
    frobNormSq_right_partition_sum P S hP_herm hP_orth hP_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hYPb : Y * P b = lam b • P b := by
    rw [hY, Matrix.sum_mul]; simp [hP_orth]
  rw [Matrix.mul_assoc, hYPb, Matrix.mul_smul, frobNormSq_smul]
  exact mul_le_mul_of_nonneg_right (hM b) (frobNormSq_nonneg (S * P b))

/-- Quantitative Section 2 comparison `e^2 ≤ max(16 M^2, 5) D^2`:
the aggregate commutator energy `‖[Y₁, Y₂]‖_F^2 + ‖[Y₁, Y₃]‖_F^2 + ‖[Y₂, Y₃]‖_F^2`
is controlled uniformly by `‖S₀‖_F^2 + ‖[Y₁, Y₂]‖_F^2` where `S₀ = Y₁ + Y₂ + Y₃`. -/\ntheorem commutator_energy_le_defect_sq {n α β : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (Y₁ Y₂ Y₃ : Matrix n n ℂ)
    (lam₁ : α → ℂ) (P : α → Matrix n n ℂ)
    (lam₂ : β → ℂ) (Q : β → Matrix n n ℂ) (M : ℝ)
    (hY₁ : Y₁ = ∑ a : α, lam₁ a • P a)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1)
    (hM₁ : ∀ a, Complex.normSq (lam₁ a) ≤ M ^ 2)
    (hY₂ : Y₂ = ∑ b : β, lam₂ b • Q b)
    (hQ_herm : ∀ b, (Q b)ᴴ = Q b)
    (hQ_orth : ∀ b c, Q b * Q c = if b = c then Q b else 0)
    (hQ_sum : ∑ b : β, Q b = 1)
    (hM₂ : ∀ b, Complex.normSq (lam₂ b) ≤ M ^ 2) :
    let S₀ := Y₁ + Y₂ + Y₃
    frobNormSq (Y₁ * Y₂ - Y₂ * Y₁) + frobNormSq (Y₁ * Y₃ - Y₃ * Y₁) +
      frobNormSq (Y₂ * Y₃ - Y₃ * Y₂) ≤
      max (16 * M ^ 2) 5 * (frobNormSq S₀ + frobNormSq (Y₁ * Y₂ - Y₂ * Y₁)) := by
  intro S₀
  have hcomm := commutators_with_Y3_from_S0 Y₁ Y₂ Y₃
  have hY1S : frobNormSq (Y₁ * S₀ - S₀ * Y₁) ≤ 4 * M ^ 2 * frobNormSq S₀ := by
    have h1 := frobNormSq_sub_le (Y₁ * S₀) (S₀ * Y₁)
    have hL := frobNormSq_spectral_mul_left_le Y₁ S₀ lam₁ P M hY₁ hP_herm hP_orth hP_sum hM₁
    have hR := frobNormSq_spectral_mul_right_le S₀ Y₁ lam₁ P M hY₁ hP_herm hP_orth hP_sum hM₁
    linarith
  have hY2S : frobNormSq (Y₂ * S₀ - S₀ * Y₂) ≤ 4 * M ^ 2 * frobNormSq S₀ := by
    have h1 := frobNormSq_sub_le (Y₂ * S₀) (S₀ * Y₂)
    have hL := frobNormSq_spectral_mul_left_le Y₂ S₀ lam₂ Q M hY₂ hQ_herm hQ_orth hQ_sum hM₂
    have hR := frobNormSq_spectral_mul_right_le S₀ Y₂ lam₂ Q M hY₂ hQ_herm hQ_orth hQ_sum hM₂
    linarith
  have h13 : frobNormSq (Y₁ * Y₃ - Y₃ * Y₁) ≤
      8 * M ^ 2 * frobNormSq S₀ + 2 * frobNormSq (Y₁ * Y₂ - Y₂ * Y₁) := by
    rw [hcomm.1]
    linarith [frobNormSq_sub_le (Y₁ * S₀ - S₀ * Y₁) (Y₁ * Y₂ - Y₂ * Y₁)]
  have h23 : frobNormSq (Y₂ * Y₃ - Y₃ * Y₂) ≤
      8 * M ^ 2 * frobNormSq S₀ + 2 * frobNormSq (Y₁ * Y₂ - Y₂ * Y₁) := by
    rw [hcomm.2]
    linarith [frobNormSq_add_le (Y₂ * S₀ - S₀ * Y₂) (Y₁ * Y₂ - Y₂ * Y₁)]
  have hmax1 : 16 * M ^ 2 * frobNormSq S₀ ≤ max (16 * M ^ 2) 5 * frobNormSq S₀ :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (frobNormSq_nonneg S₀)
  have hmax2 : 5 * frobNormSq (Y₁ * Y₂ - Y₂ * Y₁) ≤
      max (16 * M ^ 2) 5 * frobNormSq (Y₁ * Y₂ - Y₂ * Y₁) :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (frobNormSq_nonneg _)
  linarith

/-- Quantitative Lemma 1 Part 3 bound (Section 2):
for spectral projections `P, Q, R` of `Y₁, Y₂, Y₃` with eigenvalues `λ₁, λ₂, λ₃`,
`|λ₁ + λ₂ + λ₃|^2 ‖P Q R‖_F^2 ≤ 4 (‖S₀‖_F^2 + ‖[Y₂, P]‖_F^2 + ‖[Y₃, P]‖_F^2 + ‖[Y₃, Q]‖_F^2)`. -/\ntheorem spectral_triple_nonzero_sum_frob_bound {n : Type*} [Fintype n] [DecidableEq n]
    (Y₁ Y₂ Y₃ P Q R : Matrix n n ℂ) (lam₁ lam₂ lam₃ : ℂ)
    (hP_herm : Pᴴ = P) (hP_idem : P * P = P)
    (hQ_herm : Qᴴ = Q) (hQ_idem : Q * Q = Q)
    (hR_herm : Rᴴ = R) (hR_idem : R * R = R)
    (h1 : Y₁ * P = lam₁ • P) (h2 : Y₂ * Q = lam₂ • Q) (h3 : Y₃ * R = lam₃ • R) :
    Complex.normSq (lam₁ + lam₂ + lam₃) * frobNormSq (P * Q * R) ≤
      4 * (frobNormSq (Y₁ + Y₂ + Y₃) +
           frobNormSq (Y₂ * P - P * Y₂) +
           frobNormSq (Y₃ * P - P * Y₃) +
           frobNormSq (Y₃ * Q - Q * Y₃)) := by
  have hid := spectral_sum_S0_commutator_identity Y₁ Y₂ Y₃ P Q R lam₁ lam₂ lam₃ h1 h2 h3
  set A := (Y₁ + Y₂ + Y₃) * (P * Q * R)
  set B := (Y₂ * P - P * Y₂) * Q * R
  set C := (Y₃ * P - P * Y₃) * Q * R
  set D := P * (Y₃ * Q - Q * Y₃) * R
  have hnorm : Complex.normSq (lam₁ + lam₂ + lam₃) * frobNormSq (P * Q * R) =
      frobNormSq ((A - B) - (C + D)) := by
    rw [← frobNormSq_smul, hid]
    congr 1
    abel
  have h4 : frobNormSq ((A - B) - (C + D)) ≤
      4 * (frobNormSq A + frobNormSq B + frobNormSq C + frobNormSq D) := by
    have h1 := frobNormSq_sub_le (A - B) (C + D)
    have h2 := frobNormSq_sub_le A B
    have h3 := frobNormSq_add_le C D
    linarith
  have hA : frobNormSq A ≤ frobNormSq (Y₁ + Y₂ + Y₃) := by
    calc frobNormSq ((Y₁ + Y₂ + Y₃) * (P * Q * R))
        = frobNormSq (((Y₁ + Y₂ + Y₃) * P * Q) * R) := by simp only [Matrix.mul_assoc]
      _ ≤ frobNormSq ((Y₁ + Y₂ + Y₃) * P * Q) :=
            frobNormSq_mul_proj_right_le _ R hR_herm hR_idem
      _ ≤ frobNormSq ((Y₁ + Y₂ + Y₃) * P) :=
            frobNormSq_mul_proj_right_le _ Q hQ_herm hQ_idem
      _ ≤ frobNormSq (Y₁ + Y₂ + Y₃) :=
            frobNormSq_mul_proj_right_le _ P hP_herm hP_idem
  have hB : frobNormSq B ≤ frobNormSq (Y₂ * P - P * Y₂) :=
    le_trans (frobNormSq_mul_proj_right_le _ R hR_herm hR_idem)
      (frobNormSq_mul_proj_right_le _ Q hQ_herm hQ_idem)
  have hC : frobNormSq C ≤ frobNormSq (Y₃ * P - P * Y₃) :=
    le_trans (frobNormSq_mul_proj_right_le _ R hR_herm hR_idem)
      (frobNormSq_mul_proj_right_le _ Q hQ_herm hQ_idem)
  have hD : frobNormSq D ≤ frobNormSq (Y₃ * Q - Q * Y₃) :=
    le_trans (frobNormSq_mul_proj_right_le _ R hR_herm hR_idem)
      (frobNormSq_proj_mul_left_le P _ hP_herm hP_idem)
  rw [hnorm]
  linarith

/-- Exact Section 5.1 off-diagonal rigidity identity: for any unitary `W` and complete
orthogonal partition `P`, twice the off-diagonal Frobenius squared norm of `W` equals
the sum of squared partition conjugation distances:
`2 ‖W - 𝒫_P(W)‖_F^2 = ∑_a ‖W P_a Wᴴ - P_a‖_F^2`. -/\ntheorem unitary_offdiag_frobNormSq_eq_half_partition_dist {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (W : Matrix n n ℂ) (P : α → Matrix n n ℂ)
    (hW_left : Wᴴ * W = 1) (hW_right : W * Wᴴ = 1)
    (hP_herm : ∀ a, (P a)ᴴ = P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1) :
    2 * frobNormSq (W - pinch P W) = ∑ a : α, frobNormSq (W * P a * Wᴴ - P a) := by
  have hconj : ∀ a : α, frobNormSq (W * P a * Wᴴ - P a) = frobNormSq (W * P a - P a * W) := by
    intro a
    have hfac : W * P a * Wᴴ - P a = (W * P a - P a * W) * Wᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc (P a) W Wᴴ, hW_right, Matrix.mul_one]
    rw [hfac, frobNormSq_unitary_mul_right _ Wᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hW_left)]
  have hblock : ∀ a b c : α,
      frobNormSq (P b * (W * P a - P a * W) * P c) =
        if b = c then 0
        else if c = a then frobNormSq (P b * W * P c)
        else if b = a then frobNormSq (P b * W * P c)
        else 0 := by
    intro a b c
    have hmat : P b * (W * P a - P a * W) * P c =
        P b * W * (P a * P c) - (P b * P a) * W * P c := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; simp only [Matrix.mul_assoc]
    rw [hmat, hP_orth a c, hP_orth b a]
    by_cases hbc : b = c
    · subst hbc
      by_cases hba : b = a
      · subst hba; simp [frobNormSq]
      · have hab : a ≠ b := fun h => hba h.symm
        simp [hba, hab, frobNormSq]
    · simp only [hbc, ↓reduceIte]
      by_cases hca : c = a
      · subst hca
        simp only [↓reduceIte, hbc, Matrix.zero_mul, sub_zero]
      · have hac : a ≠ c := fun h => hca h.symm
        simp only [hca, hac, ↓reduceIte, Matrix.mul_zero, zero_sub]
        by_cases hba : b = a
        · subst hba; simp [frobNormSq_neg]
        · simp [hba, frobNormSq]
  have hrhs :
      (∑ a : α, frobNormSq (W * P a * Wᴴ - P a)) =
        ∑ b : α, ∑ c : α, ∑ a : α, frobNormSq (P b * (W * P a - P a * W) * P c) := by
    calc (∑ a : α, frobNormSq (W * P a * Wᴴ - P a))
        = ∑ a : α, frobNormSq (W * P a - P a * W) :=
            Finset.sum_congr rfl fun a _ => hconj a
      _ = ∑ a : α, ∑ b : α, ∑ c : α, frobNormSq (P b * (W * P a - P a * W) * P c) :=
            Finset.sum_congr rfl fun a _ =>
              frobNormSq_block_sum P (W * P a - P a * W) hP_herm hP_orth hP_sum
      _ = ∑ b : α, ∑ a : α, ∑ c : α, frobNormSq (P b * (W * P a - P a * W) * P c) :=
            Finset.sum_comm
      _ = ∑ b : α, ∑ c : α, ∑ a : α, frobNormSq (P b * (W * P a - P a * W) * P c) :=
            Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hrhs, frobNormSq_block_sum P (W - pinch P W) hP_herm hP_orth hP_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [block_of_sub_pinch P W hP_orth b c]
  rw [Finset.sum_congr rfl fun a _ => hblock a b c]
  by_cases hbc : b = c
  · subst hbc; simp [frobNormSq]
  · simp only [hbc, ↓reduceIte]
    have hsplit :
        (∑ a : α, if c = a then frobNormSq (P b * W * P c)
          else if b = a then frobNormSq (P b * W * P c) else 0) =
        (∑ a : α, if c = a then frobNormSq (P b * W * P c) else 0) +
        (∑ a : α, if b = a then frobNormSq (P b * W * P c) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases hca : c = a
      · have hba : b ≠ a := fun h => hbc (h.trans hca.symm)
        simp [hca, hba]
      · by_cases hba : b = a <;> simp [hca, hba]
    rw [hsplit]
    simp [two_mul]

/-- Section 5.3 positive-weight Loewner upper bound: if `H ≤ (γ + ε) I` witnessed by
`((γ + ε) I - H) = Rᴴ R`, then for every positive-semidefinite weight `Bᴴ B`,
`Re tr(Bᴴ B (H - γ I)) ≤ ε ‖B‖_F^2`. -/\ntheorem pos_weight_trace_le_of_loewner_bound {n : Type*} [Fintype n] [DecidableEq n]
    (B H R : Matrix n n ℂ) (γ ε : ℝ)
    (hloewner : ((γ + ε : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H = Rᴴ * R) :
    (Matrix.trace (Bᴴ * B * (H - (γ : ℂ) • (1 : Matrix n n ℂ)))).re ≤ ε * frobNormSq B := by
  have hnonneg : 0 ≤ (Matrix.trace (Bᴴ * B * (Rᴴ * R))).re := by
    have htr : Matrix.trace (Bᴴ * B * (Rᴴ * R)) = Matrix.trace ((R * Bᴴ)ᴴ * (R * Bᴴ)) := by
      calc Matrix.trace (Bᴴ * B * (Rᴴ * R))
          = Matrix.trace (Bᴴ * (B * Rᴴ * R)) := by simp only [Matrix.mul_assoc]
        _ = Matrix.trace ((B * Rᴴ * R) * Bᴴ) := Matrix.trace_mul_comm Bᴴ (B * Rᴴ * R)
        _ = Matrix.trace ((R * Bᴴ)ᴴ * (R * Bᴴ)) := by
              rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
              simp only [Matrix.mul_assoc]
    rw [htr, frobNormSq_eq_re_trace]
    exact frobNormSq_nonneg (R * Bᴴ)
  have hid : Bᴴ * B * (Rᴴ * R) =
      (ε : ℂ) • (Bᴴ * B) - Bᴴ * B * (H - (γ : ℂ) • (1 : Matrix n n ℂ)) := by
    rw [← hloewner]
    have hsub : ((γ + ε : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H =
        (ε : ℂ) • (1 : Matrix n n ℂ) - (H - (γ : ℂ) • (1 : Matrix n n ℂ)) := by
      push_cast
      rw [add_smul]
      abel
    rw [hsub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [hid, Matrix.trace_sub, Matrix.trace_smul, Complex.sub_re,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, frobNormSq_eq_re_trace] at hnonneg
  linarith

/-- Section 5.3 strict impossibility of squared norm `< γ`:
if `B ≠ 0` and `H ≤ (γ - δ) I` (`δ > 0`) witnessed by `((γ - δ) I - H) = Rᴴ R`,
then `Re tr(Bᴴ B (H - γ I)) < 0`. -/\ntheorem pos_weight_trace_lt_zero_of_strict_loewner_bound {n : Type*} [Fintype n] [DecidableEq n]
    (B H R : Matrix n n ℂ) (γ δ : ℝ)
    (hB : B ≠ 0) (hδ : 0 < δ)
    (hloewner : ((γ - δ : ℝ) : ℂ) • (1 : Matrix n n ℂ) - H = Rᴴ * R) :
    (Matrix.trace (Bᴴ * B * (H - (γ : ℂ) • (1 : Matrix n n ℂ)))).re < 0 := by
  have hle := pos_weight_trace_le_of_loewner_bound B H R γ (-δ) (by simpa [sub_eq_add_neg] using hloewner)
  have hBpos : 0 < frobNormSq B :=
    lt_of_le_of_ne (frobNormSq_nonneg B) (Ne.symm fun h => hB ((frobNormSq_eq_zero_iff B).mp h))
  nlinarith

end NormalOrbitMonoids.AnalyticBounds
