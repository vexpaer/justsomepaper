import Mathlib
import SingleBitCoherenceCore
import SingleBitCoherenceCauchy

/-!
Module 3 (`SingleBitCoherenceDPP`): unconditional Determinantal Point Process (DPP) variance
identity and Eq. (2) diagonal expectation bound
`A_{1,0}(P) - A_{3,0}(P) - 10 A_{4,0}(P) ≤ 22 + 48 E₁(P) + 32 E₃(P)`.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SingleBitCoherence

/-- **Determinantal Point Process (DPP) variance identity**:
For every rank-5 orthogonal projector `P` on four qubits, there exist nonnegative weights
`p : (Fin 5 → Q4) → ℝ` supported on injective 5-tuples with `∑ f, p f = 1` such that for
every real diagonal observable `h : Q4 → ℝ`:
`∑ f, p f * (∑ i, h (f i))² = (∑ x, (P x x).re * h x)² + (1/2) ∑_{x,y} ‖P x y‖² (h x - h y)²`. -/
theorem dpp_variance_identity (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    ∃ p : (Fin 5 → Q4) → ℝ,
      (∀ f, 0 ≤ p f) ∧
      (∀ f, ¬ Function.Injective f → p f = 0) ∧
      (∑ f : Fin 5 → Q4, p f = 1) ∧
      (∀ h : Q4 → ℝ,
        ∑ f : Fin 5 → Q4, p f * (∑ i : Fin 5, h (f i)) ^ 2 =
          (∑ x : Q4, (P x x).re * h x) ^ 2 +
          (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * (h x - h y) ^ 2) := by
  obtain ⟨V, hVV, hPeq⟩ := rank5_projector_isometry P hPH hP2 hP5
  let p : (Fin 5 → Q4) → ℝ := fun f => (1 / 120 : ℝ) * ‖Matrix.det (fun i j : Fin 5 => V (f i) j)‖ ^ 2
  refine ⟨p, ?_, ?_, ?_, ?_⟩
  · intro f; exact mul_nonneg (by norm_num) (sq_nonneg _)
  · intro f hni
    simp only [Function.Injective, not_forall] at hni
    rcases hni with ⟨i, j, hij, hne⟩
    have hzero : Matrix.det (fun a b : Fin 5 => V (f a) b) = 0 :=
      Matrix.det_zero_of_row_eq hne (by ext b; simp [hij])
    simp [p, hzero]
  · have hcb := cauchy_binet_diag_det V (fun _ => 1)
    have h1 : Vᴴ * Matrix.diagonal (fun _ : Q4 => (1 : ℂ)) * V = 1 := by
      simpa [Matrix.diagonal_one] using hVV
    rw [h1, Matrix.det_one] at hcb
    have hre := congrArg Complex.re hcb
    simp only [Complex.one_re, Finset.prod_const_one, mul_one] at hre
    have hR : ((1 / 120 : ℂ) * ∑ f : Fin 5 → Q4,
        ((‖Matrix.det (fun i j : Fin 5 => V (f i) j)‖ ^ 2 : ℝ) : ℂ)).re = ∑ f : Fin 5 → Q4, p f := by
      rw [← Complex.ofReal_sum, show (1 / 120 : ℂ) = ((1 / 120 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_mul, Complex.ofReal_re, Finset.mul_sum]
    rw [hR] at hre; exact hre.symm
  · intro h
    let M : Matrix (Fin 5) (Fin 5) ℂ := Vᴴ * Matrix.diagonal (fun x => (h x : ℂ)) * V
    have hcoeff_sum : ∀ {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) (n : ℕ),
        (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
      intro ι s f n
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => simp [ih]
    have hpoly_eval : ∀ t : ℂ,
        (Matrix.det (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M i j)))).eval t =
        (∑ f : Fin 5 → Q4, Polynomial.C ((p f : ℝ) : ℂ) *
          ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C (h (f i) : ℂ))).eval t := by
      intro t
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, map_sum]
      have hL : (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M i j))).map (Polynomial.evalRingHom t) =
          Vᴴ * Matrix.diagonal (fun x => (1 : ℂ) + t * (h x : ℂ)) * V := by
        have hdiag : Matrix.diagonal (fun x => (1 : ℂ) + t * (h x : ℂ)) =
            (1 : M4) + t • Matrix.diagonal (fun x => (h x : ℂ)) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [hdiag, Matrix.mul_add, Matrix.add_mul, mul_one, hVV, Matrix.mul_smul, Matrix.smul_mul]
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Polynomial.evalRingHom_apply,
          Polynomial.eval_X, Polynomial.eval_C, M]
        by_cases hij : i = j <;> simp [hij]
      rw [hL, cauchy_binet_diag_det V (fun x => (1 : ℂ) + t * (h x : ℂ))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [p, Polynomial.evalRingHom_apply, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Complex.ofReal_mul]
      ring
    have hpoly : Matrix.det (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M i j))) =
        ∑ f : Fin 5 → Q4, Polynomial.C ((p f : ℝ) : ℂ) *
          ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C (h (f i) : ℂ)) := by
      apply Polynomial.funext
      exact hpoly_eval
    have hL := det_one_add_X_smul_coeffs M
    have hR2 : 2 * (∑ f : Fin 5 → Q4, Polynomial.C ((p f : ℝ) : ℂ) *
        ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C (h (f i) : ℂ))).coeff 2 =
        ∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) *
          ((∑ i : Fin 5, (h (f i) : ℂ)) ^ 2 - ∑ i : Fin 5, (h (f i) : ℂ) ^ 2) := by
      rw [hcoeff_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Polynomial.coeff_C_mul, ← mul_assoc, mul_comm 2, mul_assoc,
        (prod_one_add_X_coeffs (fun i => (h (f i) : ℂ))).2.2]
    have hc2 : M.trace ^ 2 - (M * M).trace =
        ∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) *
          ((∑ i : Fin 5, (h (f i) : ℂ)) ^ 2 - ∑ i : Fin 5, (h (f i) : ℂ) ^ 2) := by
      rw [← hL.2.2, hpoly, hR2]
    let M2 : Matrix (Fin 5) (Fin 5) ℂ := Vᴴ * Matrix.diagonal (fun x => ((h x ^ 2 : ℝ) : ℂ)) * V
    have hpoly2_eval : ∀ t : ℂ,
        (Matrix.det (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M2 i j)))).eval t =
        (∑ f : Fin 5 → Q4, Polynomial.C ((p f : ℝ) : ℂ) *
          ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C ((h (f i) ^ 2 : ℝ) : ℂ))).eval t := by
      intro t
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det, map_sum]
      have hL2 : (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M2 i j))).map (Polynomial.evalRingHom t) =
          Vᴴ * Matrix.diagonal (fun x => (1 : ℂ) + t * ((h x ^ 2 : ℝ) : ℂ)) * V := by
        have hdiag : Matrix.diagonal (fun x => (1 : ℂ) + t * ((h x ^ 2 : ℝ) : ℂ)) =
            (1 : M4) + t • Matrix.diagonal (fun x => ((h x ^ 2 : ℝ) : ℂ)) := by
          ext x y; by_cases hxy : x = y <;> simp [hxy]
        rw [hdiag, Matrix.mul_add, Matrix.add_mul, mul_one, hVV, Matrix.mul_smul, Matrix.smul_mul]
        ext i j
        simp only [Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
          Matrix.smul_apply, smul_eq_mul, map_add, map_mul, Polynomial.evalRingHom_apply,
          Polynomial.eval_X, Polynomial.eval_C, M2]
        by_cases hij : i = j <;> simp [hij]
      rw [hL2, cauchy_binet_diag_det V (fun x => (1 : ℂ) + t * ((h x ^ 2 : ℝ) : ℂ))]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      simp only [p, Polynomial.evalRingHom_apply, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X,
        Complex.ofReal_mul]
      ring
    have hpoly2 : Matrix.det (1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (M2 i j))) =
        ∑ f : Fin 5 → Q4, Polynomial.C ((p f : ℝ) : ℂ) *
          ∏ i : Fin 5, (1 + Polynomial.X * Polynomial.C ((h (f i) ^ 2 : ℝ) : ℂ)) :=
      Polynomial.funext hpoly2_eval
    have hc1_sq : M2.trace = ∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) * ∑ i : Fin 5, (h (f i) : ℂ) ^ 2 := by
      have h1 := (det_one_add_X_smul_coeffs M2).2.1
      rw [← h1, hpoly2, hcoeff_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Polynomial.coeff_C_mul, (prod_one_add_X_coeffs (fun i => ((h (f i) ^ 2 : ℝ) : ℂ))).2.1]
      simp [Complex.ofReal_pow]
    have hsum_sq : ∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) * (∑ i : Fin 5, (h (f i) : ℂ)) ^ 2 =
        M.trace ^ 2 + M2.trace - (M * M).trace := by
      have : ∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) * (∑ i : Fin 5, (h (f i) : ℂ)) ^ 2 =
          (∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) *
            ((∑ i : Fin 5, (h (f i) : ℂ)) ^ 2 - ∑ i : Fin 5, (h (f i) : ℂ) ^ 2)) +
          (∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) * ∑ i : Fin 5, (h (f i) : ℂ) ^ 2) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => by ring
      rw [this, ← hc2, ← hc1_sq]; ring
    have hM_tr : M.trace = ∑ x : Q4, P x x * (h x : ℂ) := by
      calc M.trace = (Vᴴ * (Matrix.diagonal (fun x => (h x : ℂ)) * V)).trace := by
              simp only [M, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun x => (h x : ℂ)) * V * Vᴴ).trace := by
              rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun x => (h x : ℂ)) * P).trace := by rw [Matrix.mul_assoc, hPeq]
        _ = ∑ x : Q4, P x x * (h x : ℂ) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single x]
              · simp [mul_comm]
              · intro y _ hy; simp [Ne.symm hy]
              · intro hx; exact absurd (Finset.mem_univ x) hx
    have hM2_tr : M2.trace = ∑ x : Q4, P x x * ((h x ^ 2 : ℝ) : ℂ) := by
      calc M2.trace = (Vᴴ * (Matrix.diagonal (fun x => ((h x ^ 2 : ℝ) : ℂ)) * V)).trace := by
              simp only [M2, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun x => ((h x ^ 2 : ℝ) : ℂ)) * V * Vᴴ).trace := by
              rw [Matrix.trace_mul_comm, Matrix.mul_assoc]
        _ = (Matrix.diagonal (fun x => ((h x ^ 2 : ℝ) : ℂ)) * P).trace := by rw [Matrix.mul_assoc, hPeq]
        _ = ∑ x : Q4, P x x * ((h x ^ 2 : ℝ) : ℂ) := by
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single x]
              · simp [mul_comm]
              · intro y _ hy; simp [Ne.symm hy]
              · intro hx; exact absurd (Finset.mem_univ x) hx
    have hMM_tr : (M * M).trace = ∑ x : Q4, ∑ y : Q4, ((‖P x y‖ ^ 2 : ℝ) : ℂ) * (h x : ℂ) * (h y : ℂ) := by
      let D : M4 := Matrix.diagonal (fun x => (h x : ℂ))
      have h1 : (M * M).trace = (D * P * D * P).trace := by
        calc (M * M).trace
            = (Vᴴ * (D * (V * Vᴴ) * D * V)).trace := by simp only [M, D, Matrix.mul_assoc]
          _ = (D * P * D * V * Vᴴ).trace := by rw [hPeq, Matrix.trace_mul_comm]
          _ = (D * P * D * P).trace := by rw [Matrix.mul_assoc, hPeq]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D, Matrix.diagonal_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hinner : ∀ y : Q4,
          (∑ z : Q4, (∑ w : Q4, (if x = w then (h x : ℂ) else 0) * P w z) *
            if z = y then (h z : ℂ) else 0) * P y x =
          ((‖P x y‖ ^ 2 : ℝ) : ℂ) * (h x : ℂ) * (h y : ℂ) := by
        intro y
        rw [Finset.sum_eq_single y]
        · simp only [↓reduceIte]
          rw [Finset.sum_eq_single x]
          · simp only [↓reduceIte]
            have hPyx : P y x = star (P x y) := by
              have := congr_fun (congr_fun hPH y) x
              simpa [Matrix.conjTranspose_apply] using this.symm
            rw [hPyx]
            have hnsq : P x y * star (P x y) = ((‖P x y‖ ^ 2 : ℝ) : ℂ) := by
              rw [mul_comm, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            calc (h x : ℂ) * P x y * (h y : ℂ) * star (P x y)
                = (P x y * star (P x y)) * (h x : ℂ) * (h y : ℂ) := by ring
              _ = _ := by rw [hnsq]
          · intro w _ hwx; simp [Ne.symm hwx]
          · intro hx; exact absurd (Finset.mem_univ x) hx
        · intro z _ hzy; simp [hzy]
        · intro hy; exact absurd (Finset.mem_univ y) hy
      exact Finset.sum_congr rfl fun y _ => hinner y
    have hPxx_re : ∀ x : Q4, (P x x).im = 0 := fun x => by
      have h := congr_fun (congr_fun hPH x) x
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      have him := congrArg Complex.im h
      simp only [Complex.conj_im] at him; linarith
    have hPxx_eq : ∀ x : Q4, (P x x).re = ∑ y : Q4, ‖P x y‖ ^ 2 := fun x => by
      have h := congr_fun (congr_fun hP2 x) x
      simp only [Matrix.mul_apply] at h
      have hre := congrArg Complex.re h
      rw [Complex.re_sum] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hPyx : P y x = star (P x y) := by
        have h' := congr_fun (congr_fun hPH y) x
        simpa [Matrix.conjTranspose_apply] using h'.symm
      rw [hPyx, mul_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hre_main := congrArg Complex.re hsum_sq
    rw [hM_tr, hM2_tr, hMM_tr] at hre_main
    have hLHS_re : (∑ f : Fin 5 → Q4, ((p f : ℝ) : ℂ) * (∑ i : Fin 5, (h (f i) : ℂ)) ^ 2).re =
        ∑ f : Fin 5 → Q4, p f * (∑ i : Fin 5, h (f i)) ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Complex.ofReal_sum, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hTr_re : ((∑ x : Q4, P x x * (h x : ℂ)) ^ 2).re = (∑ x : Q4, (P x x).re * h x) ^ 2 := by
      have hreal : ∑ x : Q4, P x x * (h x : ℂ) = ((∑ x : Q4, (P x x).re * h x : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        apply Complex.ext <;> simp [hPxx_re x]
      rw [hreal, ← Complex.ofReal_pow, Complex.ofReal_re]
    have hM2_re : (∑ x : Q4, P x x * ((h x ^ 2 : ℝ) : ℂ)).re = ∑ x : Q4, (P x x).re * h x ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    have hMM_re : (∑ x : Q4, ∑ y : Q4, ((‖P x y‖ ^ 2 : ℝ) : ℂ) * (h x : ℂ) * (h y : ℂ)).re =
        ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h x * h y := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun y _ => by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hLHS_re, Complex.sub_re, Complex.add_re, hTr_re, hM2_re, hMM_re] at hre_main
    rw [hre_main]
    have hvar : ∑ x : Q4, (P x x).re * h x ^ 2 - ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h x * h y =
        (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * (h x - h y) ^ 2 := by
      have hsymm : ∀ x y : Q4, ‖P x y‖ ^ 2 = ‖P y x‖ ^ 2 := fun x y => by
        have h' := congr_fun (congr_fun hPH y) x
        simp only [Matrix.conjTranspose_apply, Complex.star_def] at h'
        rw [← h', Complex.norm_conj]
      have h1 : ∑ x : Q4, (P x x).re * h x ^ 2 = ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h x ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hPxx_eq x, Finset.sum_mul]
      have h2 : ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h y ^ 2 = ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h x ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hsymm y x]
      have hexp : ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * (h x - h y) ^ 2 =
          (∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h x ^ 2) +
          (∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h y ^ 2) -
          2 * (∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 * h x * h y) := by
        have hsub : ∀ x y : Q4, ‖P x y‖ ^ 2 * (h x - h y) ^ 2 =
            ‖P x y‖ ^ 2 * h x ^ 2 + ‖P x y‖ ^ 2 * h y ^ 2 - 2 * (‖P x y‖ ^ 2 * h x * h y) := fun x y => by ring
        simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      rw [hexp, h2, ← h1]; ring
    linarith

/-! ## Section 3: Diagonal Expectation Bound (Eq. (2)) -/

/-- Exact sign-change variance coefficient at Hamming distance `d_H(x,y)`:
`∑_{wt 1, diag} (χ(x)-χ(y))² - ∑_{wt 3, diag} (χ(x)-χ(y))² - 10 (χ₁₁₁₁(x)-χ₁₁₁₁(y))²`. -/
private lemma diag_sign_change_coeff (x y : Q4) :
    (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
      ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2) -
    (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
      ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2) -
    10 * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
      ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2) =
    if hammingDist x y = 1 then -48 else if hammingDist x y = 3 then -32 else 0 := by
  have hsq_eq : ∀ w : W4, (diagSign w x - diagSign w y) ^ 2 =
      (diagSign w (fun k => xor (x k) (y k)) - 1) ^ 2 := fun w => by
    have hmul : diagSign w (fun k => xor (x k) (y k)) = diagSign w x * diagSign w y := by
      unfold diagSign; rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      cases hx : x k <;> cases hy : y k <;> by_cases hw : w k = 3 <;> simp [hx, hy, hw]
    have hx2 := diagSign_sq_eq_one w x
    have hy2 := diagSign_sq_eq_one w y
    rw [hmul]; nlinarith
  have hd_eq : hammingDist x y = hammingDist (fun k => xor (x k) (y k)) (fun _ => false) := by
    unfold hammingDist; congr 1; ext k; cases x k <;> cases y k <;> simp
  have hint : (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
      (diagSign w x - diagSign w y) ^ 2) -
    (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
      (diagSign w x - diagSign w y) ^ 2) -
    10 * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
      (diagSign w x - diagSign w y) ^ 2) =
    if hammingDist x y = 1 then (-48 : ℤ) else if hammingDist x y = 3 then -32 else 0 := by
    simp_rw [hsq_eq, hd_eq]
    generalize (fun k : Fin 4 => xor (x k) (y k)) = u
    revert u
    decide
  have hcast : (((∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
      (diagSign w x - diagSign w y) ^ 2) -
    (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
      (diagSign w x - diagSign w y) ^ 2) -
    10 * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
      (diagSign w x - diagSign w y) ^ 2) : ℤ) : ℝ) =
    ((if hammingDist x y = 1 then (-48 : ℤ) else if hammingDist x y = 3 then -32 else 0 : ℤ) : ℝ) := by
    exact_mod_cast hint
  simpa using hcast

/-- **Eq. (2) (Diagonal expectation bound)**:
For every rank-5 orthogonal projector `P` on four qubits,
`A_{1,0}(P) - A_{3,0}(P) - 10 A_{4,0}(P) ≤ 22 + 48 E₁(P) + 32 E₃(P)`. -/
theorem diag_expectation_bound_eq2 (P : M4) (hPH : Pᴴ = P) (hP2 : P * P = P) (hP5 : P.trace = 5) :
    A_sec_flip 1 0 P - A_sec_flip 3 0 P - 10 * A_sec_flip 4 0 P ≤
      22 + 48 * E_ham 1 P + 32 * E_ham 3 P := by
  obtain ⟨p, hp_nn, hp_ni, hp_sum, hvar⟩ := dpp_variance_identity P hPH hP2 hP5
  have htr_diag : ∀ w : W4, flipCount w = 0 →
      ‖(pauli4 w * P).trace‖ ^ 2 = (∑ x : Q4, (P x x).re * (diagSign w x : ℝ)) ^ 2 := by
    intro w hw
    have hPxx_re : ∀ x : Q4, (P x x).im = 0 := fun x => by
      have h := congr_fun (congr_fun hPH x) x
      simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
      have him := congrArg Complex.im h; simp only [Complex.conj_im] at him; linarith
    have htr : (pauli4 w * P).trace = ((∑ x : Q4, (P x x).re * (diagSign w x : ℝ) : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · rw [pauli4_diag_eq_diagSign w hw x]
        apply Complex.ext <;> simp [hPxx_re x, mul_comm]
      · intro y _ hyx; rw [pauli4_offdiag_eq_zero_of_flipZero w hw x y (Ne.symm hyx), zero_mul]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [htr, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hexp_le : ∑ f : Fin 5 → Q4, p f *
      ((∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
        (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
       (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
        (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
       10 * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
        (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2)) ≤ 22 := by
    calc ∑ f : Fin 5 → Q4, p f * _ ≤ ∑ f : Fin 5 → Q4, p f * 22 := by
          refine Finset.sum_le_sum fun f _ => ?_
          by_cases hinj : Function.Injective f
          · refine mul_le_mul_of_nonneg_left ?_ (hp_nn f)
            let I : Finset Q4 := Finset.univ.image f
            have hI : I.card = 5 := by
              rw [Finset.card_image_of_injective _ hinj]; simp
            have hsum_I : ∀ w : W4, ∑ i : Fin 5, (diagSign w (f i) : ℝ) = ∑ x ∈ I, (diagSign w x : ℝ) := by
              intro w
              simp only [I]
              exact (Finset.sum_image (fun a _ b _ hab => hinj hab)).symm
            simp_rw [hsum_I]
            exact diag_rank5_psi_le_22 I hI
          · rw [hp_ni f hinj, zero_mul, zero_mul]
      _ = 22 := by rw [← Finset.sum_mul, hp_sum, one_mul]
  have hexp_eq : ∀ k : ℕ,
      ∑ f : Fin 5 → Q4, p f *
        (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k ∧ flipCount w = 0),
          (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) =
      A_sec_flip k 0 P + (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 *
        (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k ∧ flipCount w = 0),
          ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2) := by
    intro k
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = k ∧ flipCount w = 0),
        ∑ f : Fin 5 → Q4, p f * (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2 =
        ‖(pauli4 w * P).trace‖ ^ 2 + (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4,
          ‖P x y‖ ^ 2 * ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2 := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      rw [hvar (fun x => (diagSign w x : ℝ)), htr_diag w hw.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    unfold A_sec_flip
    apply congrArg (_ + ·)
    rw [← Finset.mul_sum]
    apply congrArg ((1 / 2 : ℝ) * ·)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => by rw [Finset.mul_sum]
  have hcomb : ∑ f : Fin 5 → Q4, p f *
      ((∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
        (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
       (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
        (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
       10 * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
        (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2)) =
      (A_sec_flip 1 0 P - A_sec_flip 3 0 P - 10 * A_sec_flip 4 0 P) +
      (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 *
        (if hammingDist x y = 1 then (-48 : ℝ) else if hammingDist x y = 3 then -32 else 0) := by
    have hsplit : ∀ f : Fin 5 → Q4,
        p f * ((∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
          (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
         (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
          (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
         10 * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
          (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2)) =
        p f * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
          (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
        p f * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
          (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2) -
        10 * (p f * (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
          (∑ i : Fin 5, (diagSign w (f i) : ℝ)) ^ 2)) := fun f => by ring
    simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, hexp_eq 1, hexp_eq 3, hexp_eq 4]
    have hvar_comb :
        (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 *
          (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 1 ∧ flipCount w = 0),
            ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2) -
        (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 *
          (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 3 ∧ flipCount w = 0),
            ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2) -
        10 * ((1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 *
          (∑ w ∈ Finset.univ.filter (fun w : W4 => pauliWeight w = 4 ∧ flipCount w = 0),
            ((diagSign w x : ℝ) - (diagSign w y : ℝ)) ^ 2)) =
        (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 *
          (if hammingDist x y = 1 then (-48 : ℝ) else if hammingDist x y = 3 then -32 else 0) := by
      have : ∀ a b c : ℝ, (1 / 2 : ℝ) * a - (1 / 2 : ℝ) * b - 10 * ((1 / 2 : ℝ) * c) =
          (1 / 2 : ℝ) * (a - b - 10 * c) := fun a b c => by ring
      rw [this]
      apply congrArg ((1 / 2 : ℝ) * ·)
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [← diag_sign_change_coeff x y]; ring
    linarith [hvar_comb]
  have hE13 : (1 / 2 : ℝ) * ∑ x : Q4, ∑ y : Q4, ‖P x y‖ ^ 2 *
      (if hammingDist x y = 1 then (-48 : ℝ) else if hammingDist x y = 3 then -32 else 0) =
      -(48 * E_ham 1 P + 32 * E_ham 3 P) := by
    unfold E_ham
    have hsplit : ∀ x y : Q4, ‖P x y‖ ^ 2 *
        (if hammingDist x y = 1 then (-48 : ℝ) else if hammingDist x y = 3 then -32 else 0) =
        -(48 * (if hammingDist x y = 1 then ‖P x y‖ ^ 2 else 0) +
          32 * (if hammingDist x y = 3 then ‖P x y‖ ^ 2 else 0)) := fun x y => by
      by_cases h1 : hammingDist x y = 1
      · simp [h1]; ring
      · by_cases h3 : hammingDist x y = 3
        · simp [h3]; ring
        · simp [h1, h3]
    simp_rw [hsplit, Finset.sum_neg_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.sum_filter]
    ring
  rw [hcomb, hE13] at hexp_le
  linarith

end IsotropicZeroErrorSchmidt.SingleBitCoherence
