import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic

namespace NormalOrbitMonoids.TraceEstimates

open Matrix

/-- Unnormalized Frobenius (Hilbert--Schmidt) squared norm `∑_{i,j} |A_{ij}|^2`
on `Matrix n n ℂ`, independent of dimension `n`. -/
def frobNormSq {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  ∑ i : n, ∑ j : n, Complex.normSq (A i j)

private lemma star_mul_self_re (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.mul_re, Complex.normSq_apply]

private lemma complex_normSq_sub_scale (A : ℝ) (C x y : ℂ) :
    Complex.normSq ((A : ℂ) * y - C * x) =
      A ^ 2 * Complex.normSq y - 2 * A * (star C * (star x * y)).re +
        Complex.normSq C * Complex.normSq x := by
  simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

private lemma complex_finset_cauchy_schwarz {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, star (f i) * g i) ≤
      (∑ i ∈ s, Complex.normSq (f i)) * (∑ i ∈ s, Complex.normSq (g i)) := by
  set A : ℝ := ∑ i ∈ s, Complex.normSq (f i)
  set B : ℝ := ∑ i ∈ s, Complex.normSq (g i)
  set C : ℂ := ∑ i ∈ s, star (f i) * g i
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (f i)
  have hB_nonneg : 0 ≤ B := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (g i)
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · have hf0 : ∀ i ∈ s, f i = 0 := by
      intro i hi
      have hsq0 : Complex.normSq (f i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (f j)).mp hA0.symm i hi
      exact Complex.normSq_eq_zero.mp hsq0
    have hC0 : C = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [hf0 i hi, star_zero, zero_mul]
    rw [hC0, ← hA0]
    simp
  · have hsum_nonneg : 0 ≤ ∑ i ∈ s, Complex.normSq ((A : ℂ) * g i - C * f i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hsum_eq :
        ∑ i ∈ s, Complex.normSq ((A : ℂ) * g i - C * f i) =
          A * (A * B - Complex.normSq C) := by
      have hexp :
          ∑ i ∈ s, Complex.normSq ((A : ℂ) * g i - C * f i) =
            ∑ i ∈ s, (A ^ 2 * Complex.normSq (g i) -
              2 * A * (star C * (star (f i) * g i)).re +
              Complex.normSq C * Complex.normSq (f i)) :=
        Finset.sum_congr rfl fun i _ => complex_normSq_sub_scale A C (f i) (g i)
      rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hre : ∑ i ∈ s, (star C * (star (f i) * g i)).re = Complex.normSq C := by
        rw [← Complex.re_sum, ← Finset.mul_sum, star_mul_self_re]
      rw [hre]
      ring
    rw [hsum_eq] at hsum_nonneg
    nlinarith

/-- Exact trace representation of the Frobenius squared norm:
`Re(tr(Aᴴ A)) = ∑_{i,j} |A_{ij}|^2`. -/
theorem frobNormSq_eq_re_trace {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    (Matrix.trace (Aᴴ * A)).re = frobNormSq A := by
  unfold frobNormSq
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact star_mul_self_re (A i j)

/-- Nonnegativity of the Frobenius squared norm. -/
theorem frobNormSq_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Faithfulness of the Frobenius squared norm: `‖A‖_F^2 = 0 ↔ A = 0`. -/
theorem frobNormSq_eq_zero_iff {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNormSq A = 0 ↔ A = 0 := by
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : n, Complex.normSq (A i j') = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i' _ =>
        Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg (A i' j')).mp h i (Finset.mem_univ i)
    have hij : Complex.normSq (A i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ =>
        Complex.normSq_nonneg (A i j')).mp hi j (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · intro h
    subst h
    simp [frobNormSq]

/-- Unconditional dimension-uniform Hilbert--Schmidt Cauchy--Schwarz inequality (Section 2):
`|tr(Aᴴ B)|^2 ≤ ‖A‖_F^2 · ‖B‖_F^2`. -/
theorem hilbert_schmidt_cauchy_schwarz {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    Complex.normSq (Matrix.trace (Aᴴ * B)) ≤ frobNormSq A * frobNormSq B := by
  have h := complex_finset_cauchy_schwarz (Finset.univ ×ˢ Finset.univ : Finset (n × n))
    (fun p => A p.1 p.2) (fun p => B p.1 p.2)
  rw [Finset.sum_product, Finset.sum_product, Finset.sum_product] at h
  have htr : Matrix.trace (Aᴴ * B) = ∑ i : n, ∑ j : n, star (A i j) * B i j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    exact Finset.sum_comm
  rw [htr]
  exact h

/-- Spectral pinching operator `𝒫_P(V) = ∑_a P_a V P_a` (Lemma 1, Section 2). -/
def pinch {n α : Type*} [Fintype n] [DecidableEq n] [Fintype α]
    (P : α → Matrix n n ℂ) (V : Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ a : α, P a * V * P a

private lemma mul_spectral_proj_left {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0) (a : α) :
    P a * X = lam a • P a := by
  rw [hX, Matrix.mul_sum]
  simp [hP_orth]

private lemma mul_spectral_proj_right {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0) (a : α) :
    X * P a = lam a • P a := by
  rw [hX, Matrix.sum_mul]
  simp [hP_orth]

/-- The spectral pinching `𝒫_X(V)` commutes identically with `X` (Lemma 1). -/
theorem pinch_comm_eq_zero {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X V : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0) :
    X * pinch P V - pinch P V * X = 0 := by
  have h1 : X * pinch P V = ∑ a : α, lam a • (P a * V * P a) := by
    unfold pinch
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_spectral_proj_right X lam P hX hP_orth a,
      Matrix.smul_mul, Matrix.smul_mul]
  have h2 : pinch P V * X = ∑ a : α, lam a • (P a * V * P a) := by
    unfold pinch
    rw [Matrix.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_assoc, mul_spectral_proj_left X lam P hX hP_orth a, Matrix.mul_smul]
  rw [h1, h2, sub_self]

/-- Exact trace pinching reduction `tr([X, Z] V) = tr([X, Z] (V - 𝒫_X V))` (Lemma 1, Section 2). -/
theorem trace_comm_mul_eq_sub_pinch {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X Z V : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0) :
    Matrix.trace ((X * Z - Z * X) * V) =
      Matrix.trace ((X * Z - Z * X) * (V - pinch P V)) := by
  have hcomm : X * pinch P V = pinch P V * X :=
    sub_eq_zero.mp (pinch_comm_eq_zero X V lam P hX hP_orth)
  have hzero : Matrix.trace ((X * Z - Z * X) * pinch P V) = 0 := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
    have hcyc : Matrix.trace (X * Z * pinch P V) = Matrix.trace (Z * X * pinch P V) := by
      calc Matrix.trace (X * Z * pinch P V)
          = Matrix.trace (X * (Z * pinch P V)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace ((Z * pinch P V) * X) := Matrix.trace_mul_comm X (Z * pinch P V)
        _ = Matrix.trace (Z * (pinch P V * X)) := by rw [Matrix.mul_assoc]
        _ = Matrix.trace (Z * (X * pinch P V)) := by rw [hcomm]
        _ = Matrix.trace (Z * X * pinch P V) := by rw [← Matrix.mul_assoc]
    rw [hcyc, sub_self]
  rw [Matrix.mul_sub, Matrix.trace_sub, hzero, sub_zero]

/-- Exact off-diagonal commutator resolution of the pinching defect (Lemma 1, Section 2):
`V - 𝒫_X(V) = ∑_{a ≠ b} (λ_a - λ_b)⁻¹ • (P_a [X, V] P_b)`. -/
theorem sub_pinch_eq_offdiag_comm_sum {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (X V : Matrix n n ℂ) (lam : α → ℂ) (P : α → Matrix n n ℂ)
    (hX : X = ∑ a : α, lam a • P a)
    (hP_orth : ∀ a b, P a * P b = if a = b then P a else 0)
    (hP_sum : ∑ a : α, P a = 1)
    (hlam : ∀ a b, a ≠ b → lam a ≠ lam b) :
    V - pinch P V =
      ∑ a : α, ∑ b : α,
        if a = b then (0 : Matrix n n ℂ)
        else (lam a - lam b)⁻¹ • (P a * (X * V - V * X) * P b) := by
  have hterm : ∀ a b : α,
      (if a = b then (0 : Matrix n n ℂ)
       else (lam a - lam b)⁻¹ • (P a * (X * V - V * X) * P b)) =
      (if a = b then (0 : Matrix n n ℂ) else P a * V * P b) := by
    intro a b
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      have hcomm : P a * (X * V - V * X) * P b = (lam a - lam b) • (P a * V * P b) := by
        calc P a * (X * V - V * X) * P b
            = (P a * X) * V * P b - P a * V * (X * P b) := by
                rw [Matrix.mul_sub, Matrix.sub_mul]
                simp only [Matrix.mul_assoc]
          _ = (lam a • P a) * V * P b - P a * V * (lam b • P b) := by
                rw [mul_spectral_proj_left X lam P hX hP_orth a,
                    mul_spectral_proj_right X lam P hX hP_orth b]
          _ = (lam a - lam b) • (P a * V * P b) := by
                rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, sub_smul]
      rw [hcomm, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (hlam a b hab)), one_smul]
  have hrhs :
      (∑ a : α, ∑ b : α,
        if a = b then (0 : Matrix n n ℂ)
        else (lam a - lam b)⁻¹ • (P a * (X * V - V * X) * P b)) =
      ∑ a : α, ∑ b : α, if a = b then (0 : Matrix n n ℂ) else P a * V * P b :=
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hterm a b
  rw [hrhs]
  have hV : V = ∑ a : α, ∑ b : α, P a * V * P b := by
    calc V = (1 : Matrix n n ℂ) * V * (1 : Matrix n n ℂ) := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (∑ a : α, P a) * V * (∑ b : α, P b) := by rw [hP_sum]
      _ = ∑ a : α, (P a * V) * (∑ b : α, P b) := by rw [Matrix.sum_mul, Matrix.sum_mul]
      _ = ∑ a : α, ∑ b : α, P a * V * P b :=
            Finset.sum_congr rfl fun a _ => Matrix.mul_sum (P a * V) Finset.univ P
  have hsplit :
      (∑ a : α, ∑ b : α, P a * V * P b) =
        pinch P V + ∑ a : α, ∑ b : α, if a = b then (0 : Matrix n n ℂ) else P a * V * P b := by
    unfold pinch
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hdiag : P a * V * P a = ∑ b : α, if a = b then P a * V * P b else 0 := by
      simp
    conv_rhs => rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hab : a = b <;> simp [hab]
  conv_lhs => arg 1; rw [hV, hsplit]
  rw [add_sub_cancel_left]

/-- Exact symmetrization error identity for spectral projection triples (Lemma 1, Section 2):
`tr(P Q R) - tr(P Q R Q) = tr((I - Q) P Q R (I - Q))`. -/
theorem trace_proj_triple_sub_symm {n : Type*} [Fintype n] [DecidableEq n]
    (P Q R : Matrix n n ℂ) (hQ : Q * Q = Q) :
    Matrix.trace (P * Q * R) - Matrix.trace (P * Q * R * Q) =
      Matrix.trace ((1 - Q) * P * Q * R * (1 - Q)) := by
  have h1Q : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ]
    abel
  calc Matrix.trace (P * Q * R) - Matrix.trace (P * Q * R * Q)
      = Matrix.trace (P * Q * R) - Matrix.trace (Q * (P * Q * R)) := by
          rw [Matrix.trace_mul_comm (P * Q * R) Q]
    _ = Matrix.trace ((1 - Q) * (P * Q * R)) := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
    _ = Matrix.trace (((1 - Q) * (1 - Q)) * (P * Q * R)) := by rw [h1Q]
    _ = Matrix.trace ((1 - Q) * ((1 - Q) * P * Q * R)) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((1 - Q) * P * Q * R * (1 - Q)) :=
          Matrix.trace_mul_comm (1 - Q) ((1 - Q) * P * Q * R)

/-- Two-commutator factorization of the spectral triple symmetrization error (Lemma 1, Section 2):
`tr(P Q R) - tr(P Q R Q) = tr(((I - Q)[P, Q]) ([Q, R](I - Q)))`. -/
theorem trace_proj_triple_error_two_commutators {n : Type*} [Fintype n] [DecidableEq n]
    (P Q R : Matrix n n ℂ) (hQ : Q * Q = Q) :
    Matrix.trace (P * Q * R) - Matrix.trace (P * Q * R * Q) =
      Matrix.trace (((1 - Q) * (P * Q - Q * P)) * ((Q * R - R * Q) * (1 - Q))) := by
  have hleft : (1 - Q) * (P * Q - Q * P) = (1 - Q) * P * Q := by
    have h0 : (1 - Q) * Q = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, hQ, sub_self]
    rw [Matrix.mul_sub, ← Matrix.mul_assoc (1 - Q) Q P, h0, Matrix.zero_mul, sub_zero,
      Matrix.mul_assoc]
  have hright : (Q * R - R * Q) * (1 - Q) = Q * R * (1 - Q) := by
    have h0 : Q * (1 - Q) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, hQ, sub_self]
    rw [Matrix.sub_mul, Matrix.mul_assoc R Q (1 - Q), h0, Matrix.mul_zero, sub_zero]
  have hmat : ((1 - Q) * (P * Q - Q * P)) * ((Q * R - R * Q) * (1 - Q)) =
      (1 - Q) * P * Q * R * (1 - Q) := by
    rw [hleft, hright]
    calc ((1 - Q) * P * Q) * (Q * R * (1 - Q))
        = (1 - Q) * P * (Q * Q) * R * (1 - Q) := by simp only [Matrix.mul_assoc]
      _ = (1 - Q) * P * Q * R * (1 - Q) := by rw [hQ]
  rw [hmat, trace_proj_triple_sub_symm P Q R hQ]

/-- Nonnegativity of each symmetrized spectral weight `Re(tr(P Q R Q P)) ≥ 0` (Lemma 1). -/
theorem spectral_weight_nonneg {n : Type*} [Fintype n] [DecidableEq n]
    (P Q R : Matrix n n ℂ)
    (hP_herm : Pᴴ = P) (hQ_herm : Qᴴ = Q) (hR_herm : Rᴴ = R) (hR_idem : R * R = R) :
    0 ≤ (Matrix.trace (P * Q * R * Q * P)).re := by
  have hsq : P * Q * R * Q * P = (R * Q * P)ᴴ * (R * Q * P) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hP_herm, hQ_herm, hR_herm]
    calc P * Q * R * Q * P
        = P * Q * (R * R) * Q * P := by rw [hR_idem]
      _ = P * (Q * R) * (R * Q * P) := by simp only [Matrix.mul_assoc]
  rw [hsq, frobNormSq_eq_re_trace]
  exact frobNormSq_nonneg (R * Q * P)

private lemma trace_finset_sum {n ι : Type*} [Fintype n] (s : Finset ι) (f : ι → Matrix n n ℂ) :
    ∑ i ∈ s, Matrix.trace (f i) = Matrix.trace (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.trace_add, ih]

/-- Normalization of the symmetrized spectral weights:
`∑_{a,b,c} tr(P_a Q_b R_c Q_b P_a) = card n` (so normalized weights `p_{abc}` sum to `1`). -/
theorem spectral_weights_sum {n α β γ : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [Fintype β] [Fintype γ]
    (P : α → Matrix n n ℂ) (Q : β → Matrix n n ℂ) (R : γ → Matrix n n ℂ)
    (hP_idem : ∀ a, P a * P a = P a) (hQ_idem : ∀ b, Q b * Q b = Q b)
    (hP_sum : ∑ a : α, P a = 1) (hQ_sum : ∑ b : β, Q b = 1) (hR_sum : ∑ c : γ, R c = 1) :
    ∑ a : α, ∑ b : β, ∑ c : γ, Matrix.trace (P a * Q b * R c * Q b * P a) =
      (Fintype.card n : ℂ) := by
  have hR : ∀ a b,
      ∑ c : γ, Matrix.trace (P a * Q b * R c * Q b * P a) =
        Matrix.trace (P a * Q b * P a) := by
    intro a b
    rw [trace_finset_sum]
    have hmat :
        ∑ c : γ, P a * Q b * R c * Q b * P a = P a * Q b * P a := by
      calc ∑ c : γ, P a * Q b * R c * Q b * P a
          = ∑ c : γ, (P a * Q b) * R c * (Q b * P a) := by
              refine Finset.sum_congr rfl fun c _ => ?_
              simp only [Matrix.mul_assoc]
        _ = (P a * Q b) * (∑ c : γ, R c) * (Q b * P a) := by
              rw [← Matrix.sum_mul, ← Matrix.mul_sum]
        _ = P a * (Q b * Q b) * P a := by
              rw [hR_sum, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
        _ = P a * Q b * P a := by rw [hQ_idem b]
    rw [hmat]
  have hQ : ∀ a,
      ∑ b : β, Matrix.trace (P a * Q b * P a) = Matrix.trace (P a) := by
    intro a
    rw [trace_finset_sum]
    have hmat : ∑ b : β, P a * Q b * P a = P a := by
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, hQ_sum, Matrix.mul_one, hP_idem a]
    rw [hmat]
  calc ∑ a : α, ∑ b : β, ∑ c : γ, Matrix.trace (P a * Q b * R c * Q b * P a)
      = ∑ a : α, ∑ b : β, Matrix.trace (P a * Q b * P a) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hR a b
    _ = ∑ a : α, Matrix.trace (P a) :=
          Finset.sum_congr rfl fun a _ => hQ a
    _ = Matrix.trace (∑ a : α, P a) := trace_finset_sum Finset.univ P
    _ = Matrix.trace (1 : Matrix n n ℂ) := by rw [hP_sum]
    _ = (Fintype.card n : ℂ) := by simp [Matrix.trace]

/-- Exact zero-sum spectral commutator identity (Lemma 1 Part 3, Section 2):
`(λ₁ + λ₂ + λ₃) P Q R = (Y₁ + Y₂ + Y₃) P Q R - [Y₂, P] Q R - [Y₃, P] Q R - P [Y₃, Q] R`. -/
theorem spectral_sum_S0_commutator_identity {n : Type*} [Fintype n] [DecidableEq n]
    (Y₁ Y₂ Y₃ P Q R : Matrix n n ℂ) (lam₁ lam₂ lam₃ : ℂ)
    (h1 : Y₁ * P = lam₁ • P) (h2 : Y₂ * Q = lam₂ • Q) (h3 : Y₃ * R = lam₃ • R) :
    (lam₁ + lam₂ + lam₃) • (P * Q * R) =
      (Y₁ + Y₂ + Y₃) * (P * Q * R) -
        (Y₂ * P - P * Y₂) * Q * R -
        (Y₃ * P - P * Y₃) * Q * R -
        P * (Y₃ * Q - Q * Y₃) * R := by
  have ht1 : Y₁ * (P * Q * R) = lam₁ • (P * Q * R) := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.smul_mul, Matrix.smul_mul]
  have ht2 : Y₂ * (P * Q * R) - (Y₂ * P - P * Y₂) * Q * R = lam₂ • (P * Q * R) := by
    have hpy : P * Y₂ * Q * R = lam₂ • (P * Q * R) := by
      calc P * Y₂ * Q * R = P * (Y₂ * Q) * R := by simp only [Matrix.mul_assoc]
        _ = P * (lam₂ • Q) * R := by rw [h2]
        _ = lam₂ • (P * Q * R) := by rw [Matrix.mul_smul, Matrix.smul_mul]
    rw [Matrix.sub_mul, Matrix.sub_mul, sub_sub_eq_add_sub,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, add_sub_cancel_left, hpy]
  have ht3 : Y₃ * (P * Q * R) - (Y₃ * P - P * Y₃) * Q * R - P * (Y₃ * Q - Q * Y₃) * R =
      lam₃ • (P * Q * R) := by
    have hpq : P * Q * Y₃ * R = lam₃ • (P * Q * R) := by
      calc P * Q * Y₃ * R = (P * Q) * (Y₃ * R) := by simp only [Matrix.mul_assoc]
        _ = (P * Q) * (lam₃ • R) := by rw [h3]
        _ = lam₃ • (P * Q * R) := by rw [Matrix.mul_smul]
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul]
    have hstep1 : Y₃ * (P * Q * R) - (Y₃ * P * Q * R - P * Y₃ * Q * R) = P * Y₃ * Q * R := by
      simp only [Matrix.mul_assoc]
      abel
    rw [hstep1]
    have hstep2 : P * Y₃ * Q * R - (P * (Y₃ * Q) * R - P * (Q * Y₃) * R) = P * Q * Y₃ * R := by
      simp only [Matrix.mul_assoc]
      abel
    rw [hstep2, hpq]
  rw [add_smul, add_smul, ← ht1, ← ht2, ← ht3, Matrix.add_mul, Matrix.add_mul]
  abel

/-- Exact commutator elimination for `Y₃ = S₀ - Y₁ - Y₂` (Section 2, giving `e ≤ C D`). -/
theorem commutators_with_Y3_from_S0 {n : Type*} [Fintype n] [DecidableEq n]
    (Y₁ Y₂ Y₃ : Matrix n n ℂ) :
    let S₀ := Y₁ + Y₂ + Y₃
    Y₁ * Y₃ - Y₃ * Y₁ = (Y₁ * S₀ - S₀ * Y₁) - (Y₁ * Y₂ - Y₂ * Y₁) ∧
    Y₂ * Y₃ - Y₃ * Y₂ = (Y₂ * S₀ - S₀ * Y₂) + (Y₁ * Y₂ - Y₂ * Y₁) := by
  intro S₀
  dsimp [S₀]
  constructor
  · simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  · simp only [Matrix.mul_add, Matrix.add_mul]
    abel

private lemma tower_dvd_of_le (h : ℕ → ℕ) (htower : ∀ j, h j ∣ h (j + 1)) :
    ∀ {j₁ j₂ : ℕ}, j₁ ≤ j₂ → h j₁ ∣ h j₂ := by
  intro j₁ j₂ hle
  induction j₂ with
  | zero =>
      have : j₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst this
      exact dvd_refl _
  | succ k ih =>
      rcases Nat.of_le_succ hle with hk | rfl
      · exact dvd_trans (ih hk) (htower k)
      · exact dvd_refl _

/-- UHF projection trace quantization common-stage theorem (Section 6, proof of Theorem 2):
if `h_j ∣ h_{j+1}` is a UHF divisibility tower and rational cycle edge weights `c_i` satisfy
`∑ k_i c_i = 1` with each `c_i` quantized at some finite stage `h_{j_i}`, then there exists
a single common stage `J` where `h_J = ∑ k_i m_i` lies in the additive monoid generated by `k`. -/
theorem uhf_common_stage_in_monoid {r : ℕ} (h : ℕ → ℕ)
    (htower : ∀ j, h j ∣ h (j + 1))
    (k : Fin r → ℕ) (c : Fin r → ℚ)
    (hsum : ∑ i : Fin r, (k i : ℚ) * c i = 1)
    (hquant : ∀ i : Fin r, ∃ j m : ℕ, (h j : ℚ) * c i = (m : ℚ)) :
    ∃ (J : ℕ) (m : Fin r → ℕ), h J = ∑ i : Fin r, k i * m i := by
  choose j m hjm using hquant
  let J : ℕ := Finset.univ.sup j
  have hle : ∀ i : Fin r, j i ≤ J := fun i => Finset.le_sup (f := j) (Finset.mem_univ i)
  have hdvd : ∀ i : Fin r, ∃ q : ℕ, h J = h (j i) * q := fun i =>
    tower_dvd_of_le h htower (hle i)
  choose q hq using hdvd
  refine ⟨J, fun i => m i * q i, ?_⟩
  have hq_eq : (h J : ℚ) = ((∑ i : Fin r, k i * (m i * q i) : ℕ) : ℚ) := by
    calc (h J : ℚ)
        = (h J : ℚ) * 1 := by ring
      _ = (h J : ℚ) * ∑ i : Fin r, (k i : ℚ) * c i := by rw [hsum]
      _ = ∑ i : Fin r, (k i : ℚ) * ((h J : ℚ) * c i) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = ∑ i : Fin r, (k i : ℚ) * ((m i * q i : ℕ) : ℚ) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            have hstep : (h J : ℚ) * c i = ((m i * q i : ℕ) : ℚ) := by
              rw [hq i]
              push_cast
              calc ((h (j i) : ℚ) * (q i : ℚ)) * c i
                  = ((h (j i) : ℚ) * c i) * (q i : ℚ) := by ring
                _ = (m i : ℚ) * (q i : ℚ) := by rw [hjm i]
            rw [hstep]
      _ = ((∑ i : Fin r, k i * (m i * q i) : ℕ) : ℚ) := by push_cast; rfl
  exact Nat.cast_injective hq_eq

end NormalOrbitMonoids.TraceEstimates
