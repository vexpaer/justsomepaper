import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1

/-!
Shifted Spin-Flip Spectral Certificates (Part 1/2):
Theorem 1 (Arbitrary-reference shifted spectral clipping, Eq. (1)) and
Eq. (2) (Four-qubit rank-five convex quadratic support certificate).

Corresponds to `papers/isotropic-zero-error-schmidt/shifted-spin-flip-spectral-certificates/`
(`main a59245473afd5e28b5e3bc90b2575a657a02c6e4`).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping

noncomputable section

namespace IsotropicZeroErrorSchmidt.ShiftedSpinFlip

/-- Diagonal one-body reference operator entries `L(y)_{x,x} = (2 / 2^n) ∑_k y_k (-1)^{x_k}`. -/
def diagLOf (n : ℕ) (y : Fin n → ℝ) (x : QN n) : ℝ :=
  (2 / (2 : ℝ) ^ n) * ∑ k : Fin n, y k * (if x k then (-1 : ℝ) else 1)

/-- Sign orthogonality on the `n`-dimensional Boolean hypercube `{±1}^n`. -/
private lemma bool_sign_orth (n : ℕ) (j k : Fin n) :
    (∑ x : QN n, (if x j then (-1 : ℝ) else 1) * (if x k then (-1 : ℝ) else 1)) =
      if j = k then (2 : ℝ) ^ n else 0 := by
  by_cases hjk : j = k
  · subst hjk
    have h1 : ∀ x : QN n, (if x j then (-1 : ℝ) else 1) * (if x j then (-1 : ℝ) else 1) = 1 := by
      intro x; cases x j <;> norm_num
    simp [h1]
  · simp only [hjk, ↓reduceIte]
    let flipJ : QN n ≃ QN n :=
      { toFun := fun x => Function.update x j !(x j)
        invFun := fun x => Function.update x j !(x j)
        left_inv := fun x => by
          ext i; by_cases hi : i = j
          · subst hi; simp
          · simp [Function.update_of_ne hi]
        right_inv := fun x => by
          ext i; by_cases hi : i = j
          · subst hi; simp
          · simp [Function.update_of_ne hi] }
    have hneg :
        (∑ x : QN n, (if x j then (-1 : ℝ) else 1) * (if x k then (-1 : ℝ) else 1)) =
        -(∑ x : QN n, (if x j then (-1 : ℝ) else 1) * (if x k then (-1 : ℝ) else 1)) := by
      conv_lhs => rw [← Equiv.sum_comp flipJ]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hne : k ≠ j := Ne.symm hjk
      simp only [flipJ, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hne]
      cases x j <;> cases x k <;> norm_num
    linarith

/-- Diagonal entries of `spinFlipN n P` equal `P` at the bitwise complement `fun k => !(x k)`. -/
private lemma spinFlipN_diag_apply {n : ℕ} (P : MN n) (x : QN n) :
    spinFlipN n P x x = P (fun k => !(x k)) (fun k => !(x k)) := by
  let cx : QN n := fun k => !(x k)
  have hY_only : ∀ y : QN n, y ≠ cx → Y_all n x y = 0 := by
    intro y hy
    have hex : ∃ k : Fin n, y k ≠ !(x k) := by
      by_contra hall; push Not at hall; exact hy (funext hall)
    rcases hex with ⟨k, hk⟩
    unfold Y_all pauliN
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    cases hx : x k <;> cases hyk : y k <;> simp_all [pauli1]
  have hY_only' : ∀ z : QN n, z ≠ cx → Y_all n z x = 0 := by
    intro z hz
    have hex : ∃ k : Fin n, z k ≠ !(x k) := by
      by_contra hall; push Not at hall; exact hz (funext hall)
    rcases hex with ⟨k, hk⟩
    unfold Y_all pauliN
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    cases hx : x k <;> cases hzk : z k <;> simp_all [pauli1]
  have hY_prod : Y_all n x cx * Y_all n cx x = 1 := by
    unfold Y_all pauliN
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun k _ => ?_
    cases hx : x k <;> simp [cx, hx, pauli1]
  simp only [spinFlipN, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_eq_single cx]
  · rw [Finset.sum_eq_single cx]
    · calc Y_all n x cx * P cx cx * Y_all n cx x
          = (Y_all n x cx * Y_all n cx x) * P cx cx := by ring
        _ = P cx cx := by rw [hY_prod, one_mul]
    · intro y _ hy; rw [hY_only y hy, zero_mul]
    · intro h; exact absurd (Finset.mem_univ cx) h
  · intro z _ hz; rw [hY_only' z hz, mul_zero]
  · intro h; exact absurd (Finset.mem_univ cx) h

/-- Diagonal trace of `M * pauliSiteN n k 3` equals `∑ x, M x x * (-1)^{x_k}`. -/
private lemma trace_mul_pauliSiteZ {n : ℕ} (M : MN n) (k : Fin n) :
    (M * pauliSiteN n k 3).trace = ∑ x : QN n, M x x * (if x k then (-1 : ℂ) else 1) := by
  have hZ_diag : ∀ x y : QN n,
      pauliSiteN n k 3 x y = if x = y then (if x k then (-1 : ℂ) else 1) else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte, pauliSiteN, pauliN]
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase k,
          pauli1 (Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 j) (x j) (x j) = 1 := by
        refine Finset.prod_eq_one fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp [pauli1]
      rw [hrest, mul_one]
      cases x k <;> simp [pauli1]
    · simp only [hxy, ↓reduceIte, pauliSiteN, pauliN]
      have hex : ∃ j : Fin n, x j ≠ y j := by
        by_contra hall; push Not at hall; exact hxy (funext hall)
      rcases hex with ⟨j, hj⟩
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      by_cases hjk : j = k
      · subst hjk; rw [Function.update_self]
        cases hx : x j <;> cases hy : y j <;> simp_all [pauli1]
      · rw [Function.update_of_ne hjk]; simp [pauli1, hj]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · rw [hZ_diag x x]; simp
  · intro y _ hy; rw [hZ_diag y x]; simp [hy]
  · intro h; exact absurd (Finset.mem_univ x) h

/-- **Shifted Frobenius identity (Paper Eq. in Proof of Theorem 1)**:
For any locally `Z`-aligned `n`-qubit orthoprojector `P` with one-body biases
`m_k = Re Tr(P Z_k)` and any arbitrary reference vector `y : Fin n → ℝ`,
`‖(P - P̃) - L(y)‖_F² = (4 / 2^n) * (O(P) - A₁(P) + ∑_k (m_k - y_k)²)`. -/
theorem shifted_diag_frobenius_eq {n : ℕ} (P : MN n)
    (hPH : Pᴴ = P) (hP2 : P * P = P)
    (halign : ∀ k : Fin n, (P * pauliSiteN n k 1).trace = 0 ∧ (P * pauliSiteN n k 2).trace = 0)
    (y : Fin n → ℝ) :
    let m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
    hsNormSqN n ((P - spinFlipN n P) - Matrix.diagonal (fun x => (diagLOf n y x : ℂ))) =
      (4 / (2 : ℝ) ^ n) * (O_secN n P - A_secN n 1 P + ∑ k : Fin n, (m k - y k) ^ 2) := by
  dsimp only
  set m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
  set D : ℝ := (2 : ℝ) ^ n
  have hDpos : 0 < D := by positivity
  have hexp := spinflip_odd_pauli_expansion P hPH hP2
  set X : MN n := P - spinFlipN n P
  set A : MN n := X - Matrix.diagonal (fun x => (diagLOf n m x : ℂ))
  set d : QN n → ℝ := fun x => diagLOf n m x - diagLOf n y x
  have hA_norm : hsNormSqN n A = (4 / D) * (O_secN n P - A_secN n 1 P) :=
    hexp.2.2.2 halign
  have hsplit_mat : X - Matrix.diagonal (fun x => (diagLOf n y x : ℂ)) =
      A + Matrix.diagonal (fun x => (d x : ℂ)) := by
    ext x x'
    by_cases h : x = x'
    · subst h; simp only [A, d, Matrix.sub_apply, Matrix.add_apply, Matrix.diagonal_apply_eq,
        Complex.ofReal_sub]; ring
    · simp [A, d, h]
  have hAH : Aᴴ = A := by
    have hdiagH : (Matrix.diagonal (fun x : QN n => (diagLOf n m x : ℂ)))ᴴ =
        Matrix.diagonal (fun x : QN n => (diagLOf n m x : ℂ)) := by
      ext x x'; by_cases h : x = x'
      · subst h; simp [Matrix.conjTranspose_apply]
      · simp [Matrix.conjTranspose_apply, h, Ne.symm h]
    have hXH : Xᴴ = X := hexp.2.1.1
    simp only [A, Matrix.conjTranspose_sub, hXH, hdiagH]
  have hA_diag_im : ∀ x : QN n, (A x x).im = 0 := by
    intro x
    have h := congrArg Complex.im (congr_fun (congr_fun hAH x) x)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  have hpyth : hsNormSqN n (A + Matrix.diagonal (fun x => (d x : ℂ))) =
      hsNormSqN n A + 2 * (∑ x : QN n, (A x x).re * d x) + ∑ x : QN n, d x ^ 2 := by
    unfold hsNormSqN
    have hrow : ∀ x : QN n,
        ∑ x' : QN n, ‖(A + Matrix.diagonal (fun z => (d z : ℂ))) x x'‖ ^ 2 =
        (∑ x' : QN n, ‖A x x'‖ ^ 2) + 2 * ((A x x).re * d x) + d x ^ 2 := by
      intro x
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun x' => ‖A x x'‖ ^ 2) (Finset.mem_univ x)]
      have hoff : ∑ x' ∈ Finset.univ.erase x,
          ‖(A + Matrix.diagonal (fun z => (d z : ℂ))) x x'‖ ^ 2 =
          ∑ x' ∈ Finset.univ.erase x, ‖A x x'‖ ^ 2 := by
        refine Finset.sum_congr rfl fun x' hx' => ?_
        have hne : x ≠ x' := (Finset.ne_of_mem_erase hx').symm
        simp [hne]
      have hdiag : ‖(A + Matrix.diagonal (fun z => (d z : ℂ))) x x‖ ^ 2 =
          ‖A x x‖ ^ 2 + 2 * (A x x).re * d x + d x ^ 2 := by
        simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Complex.sq_norm,
          Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.ofReal_re,
          Complex.ofReal_im, hA_diag_im x]
        ring
      rw [hoff, hdiag]; ring
    simp_rw [hrow, Finset.sum_add_distrib, Finset.mul_sum]
  -- Show cross term vanishes: ∑ x, (A x x).re * d x = 0
  have hcross : ∑ x : QN n, (A x x).re * d x = 0 := by
    have hd_eq : ∀ x : QN n, d x = (2 / D) * ∑ k : Fin n, (m k - y k) * (if x k then (-1 : ℝ) else 1) := by
      intro x
      simp only [d, diagLOf, D]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    have hre_orth : ∀ k : Fin n, ∑ x : QN n, (A x x).re * (if x k then (-1 : ℝ) else 1) = 0 := by
      intro k
      have hP_re : ∑ x : QN n, (P x x).re * (if x k then (-1 : ℝ) else 1) = m k := by
        have h := congrArg Complex.re (trace_mul_pauliSiteZ P k)
        simp only [Complex.re_sum] at h
        rw [show m k = ((P * pauliSiteN n k 3).trace).re from rfl, h]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases x k <;> simp
      have hPt_re : ∑ x : QN n, (spinFlipN n P x x).re * (if x k then (-1 : ℝ) else 1) = - m k := by
        let complE : QN n ≃ QN n :=
          { toFun := fun x j => !(x j)
            invFun := fun x j => !(x j)
            left_inv := fun x => by ext j; simp
            right_inv := fun x => by ext j; simp }
        have h1 : ∑ x : QN n, (spinFlipN n P x x).re * (if x k then (-1 : ℝ) else 1) =
            ∑ x : QN n, (P (complE x) (complE x)).re * (if x k then (-1 : ℝ) else 1) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [spinFlipN_diag_apply P x]; rfl
        rw [h1, ← hP_re, ← Finset.sum_neg_distrib]
        conv_lhs => rw [← Equiv.sum_comp complE]
        refine Finset.sum_congr rfl fun x _ => ?_
        have hcc : complE (complE x) = x := complE.left_inv x
        rw [hcc]
        simp only [complE, Equiv.coe_fn_mk]
        by_cases hxk : x k = true <;> simp [hxk]
      have hL_re : ∑ x : QN n, diagLOf n m x * (if x k then (-1 : ℝ) else 1) = 2 * m k := by
        simp only [diagLOf]
        have h1 : ∑ x : QN n, (2 / D * ∑ j : Fin n, m j * (if x j then (-1 : ℝ) else 1)) *
            (if x k then (-1 : ℝ) else 1) =
            (2 / D) * ∑ j : Fin n, m j *
              (∑ x : QN n, (if x j then (-1 : ℝ) else 1) * (if x k then (-1 : ℝ) else 1)) := by
          simp_rw [mul_assoc, ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x _ => by ring
        rw [h1]
        simp_rw [bool_sign_orth n]
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte, D]; field_simp [ne_of_gt hDpos]
        · intro j _ hjk; simp [hjk]
        · intro h; exact absurd (Finset.mem_univ k) h
      have hA_re : ∀ x : QN n, (A x x).re = (P x x).re - (spinFlipN n P x x).re - diagLOf n m x := by
        intro x
        simp only [A, X, Matrix.sub_apply, Matrix.diagonal_apply_eq, Complex.sub_re, Complex.ofReal_re]
      simp_rw [hA_re, sub_mul, Finset.sum_sub_distrib, hP_re, hPt_re, hL_re]
      ring
    calc ∑ x : QN n, (A x x).re * d x
        = (2 / D) * ∑ k : Fin n, (m k - y k) * (∑ x : QN n, (A x x).re * (if x k then (-1 : ℝ) else 1)) := by
          simp_rw [hd_eq, mul_left_comm ((A _ _).re) (2 / D), ← Finset.mul_sum]
          congr 1
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by simp_rw [hre_orth]; simp
  -- Compute ∑ x, d x ^ 2 = (4 / D) * ∑ k, (m k - y k) ^ 2
  have hd_sq : ∑ x : QN n, d x ^ 2 = (4 / D) * ∑ k : Fin n, (m k - y k) ^ 2 := by
    have hd_eq : ∀ x : QN n, d x = (2 / D) * ∑ k : Fin n, (m k - y k) * (if x k then (-1 : ℝ) else 1) := by
      intro x
      simp only [d, diagLOf, D]
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    calc ∑ x : QN n, d x ^ 2
        = (4 / D ^ 2) * ∑ j : Fin n, ∑ k : Fin n, (m j - y j) * (m k - y k) *
            (∑ x : QN n, (if x j then (-1 : ℝ) else 1) * (if x k then (-1 : ℝ) else 1)) := by
          have h1 : ∀ x : QN n, d x ^ 2 = (4 / D ^ 2) *
              ∑ j : Fin n, ∑ k : Fin n, (m j - y j) * (m k - y k) *
                ((if x j then (-1 : ℝ) else 1) * (if x k then (-1 : ℝ) else 1)) := by
            intro x
            rw [hd_eq x, mul_pow, show (2 / D) ^ 2 = 4 / D ^ 2 by ring]
            congr 1
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
      _ = (4 / D ^ 2) * ∑ j : Fin n, (m j - y j) ^ 2 * D := by
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [bool_sign_orth n]
          rw [Finset.sum_eq_single j]
          · simp only [↓reduceIte, D]; ring
          · intro k _ hkj; simp [Ne.symm hkj]
          · intro h; exact absurd (Finset.mem_univ j) h
      _ = (4 / D) * ∑ k : Fin n, (m k - y k) ^ 2 := by
          rw [← Finset.sum_mul]; field_simp [ne_of_gt hDpos]
  rw [hsplit_mat, hpyth, hA_norm, hcross, hd_sq]
  ring

/-- For any locally `Z`-aligned `n`-qubit Hermitian matrix `P`, `A_secN n 1 P = ∑ k, m_k²`. -/
lemma A_secN_one_eq_sum_sq {n : ℕ} (P : MN n) (hPH : Pᴴ = P)
    (halign : ∀ k : Fin n, (P * pauliSiteN n k 1).trace = 0 ∧ (P * pauliSiteN n k 2).trace = 0) :
    A_secN n 1 P = ∑ k : Fin n, (((P * pauliSiteN n k 3).trace).re) ^ 2 := by
  unfold A_secN
  let WZ1 : Finset (WN n) := Finset.univ.image (fun k : Fin n => Function.update (fun _ => 0) k 3)
  have hsub : WZ1 ⊆ Finset.univ.filter (fun w : WN n => pauliWeightN n w = 1) := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold pauliWeightN
    have hfilt : Finset.univ.filter (fun j : Fin n => Function.update (fun _ : Fin n => (0 : Fin 4)) k 3 j ≠ 0) = {k} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [hfilt, Finset.card_singleton]
  have hzero_out : ∀ w ∈ Finset.univ.filter (fun w : WN n => pauliWeightN n w = 1),
      w ∉ WZ1 → ‖(P * pauliN n w).trace‖ ^ 2 = 0 := by
    intro w hw hnot
    have hwt1 : (Finset.univ.filter (fun k : Fin n => w k ≠ 0)).card = 1 :=
      (Finset.mem_filter.mp hw).2
    rcases Finset.card_eq_one.mp hwt1 with ⟨k, hk⟩
    have hw_other : ∀ j : Fin n, j ≠ k → w j = 0 := by
      intro j hj; by_contra hne
      have : j ∈ Finset.univ.filter (fun i : Fin n => w i ≠ 0) := by simp [hne]
      rw [hk, Finset.mem_singleton] at this; exact hj this
    have hwk_ne : w k ≠ 0 := by
      have : k ∈ Finset.univ.filter (fun i : Fin n => w i ≠ 0) := by rw [hk]; simp
      exact (Finset.mem_filter.mp this).2
    have hw_eq : w = Function.update (fun _ : Fin n => (0 : Fin 4)) k (w k) := by
      ext j; by_cases hj : j = k
      · subst hj; simp
      · simp [Function.update_of_ne hj, hw_other j hj]
    have h123 : w k = 1 ∨ w k = 2 ∨ w k = 3 := by have := (w k).isLt; omega
    rcases h123 with h1 | h2 | h3
    · rw [hw_eq, h1]; have := (halign k).1; simp [pauliSiteN] at this; simp [this]
    · rw [hw_eq, h2]; have := (halign k).2; simp [pauliSiteN] at this; simp [this]
    · exfalso; apply hnot
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, by rw [hw_eq, h3]⟩
  rw [← Finset.sum_subset hsub hzero_out, Finset.sum_image]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have him0 : ((P * pauliSiteN n k 3).trace).im = 0 := by
      have hconj : star ((P * pauliSiteN n k 3).trace) = (P * pauliSiteN n k 3).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliSiteN, pauliN_herm, hPH,
          Matrix.trace_mul_comm]
      have him := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at him
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply,
      show pauliN n (Function.update (fun _ => 0) k 3) = pauliSiteN n k 3 from rfl, him0]
    ring
  · intro a _ b _ h
    by_contra hne
    have := congr_fun h a
    simp [Function.update_self, Function.update_of_ne hne] at this

set_option maxHeartbeats 800000 in
/-- **Theorem 1 (Paper Theorem 1, Eq. (1) — Arbitrary shifted spin-flip spectral clipping)**:
For every `n ≥ 1` (`D = 2^n`, `h = 2^(n-1)`), every rank-`r` orthoprojector `P` on `n` qubits
locally aligned on the `Z` axes (`m_k = Re Tr(P Z_k)`), and every real reference vector
`y : Fin n → ℝ`, with `r' = min r (2^n - r)` and descending paired magnitudes `lam_i(y)`:
1. `O(P) - A₁(P) ≥ G(y) - ‖y - m‖²`, and
2. `O(P) ≥ 2 (m · y) - ‖y‖² + G(y)`. -/
theorem thm1_shifted_odd_sector_rank_clipping {n : ℕ} (hn : 0 < n) (r : ℕ) (P : MN n)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = (r : ℂ))
    (halign : ∀ k : Fin n, (P * pauliSiteN n k 1).trace = 0 ∧ (P * pauliSiteN n k 2).trace = 0)
    (y : Fin n → ℝ) :
    let h := 2 ^ (n - 1)
    let D : ℝ := (2 : ℝ) ^ n
    let r' := min r (2 ^ n - r)
    let m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
    ∃ (e_lam : Fin h ≃ { x : QN n // x ⟨0, hn⟩ = false }),
      let lam : Fin h → ℝ := fun i =>
        |∑ k : Fin n, y k * (if (e_lam i).1 k then (-1 : ℝ) else 1)|
      let G : ℝ := (2 / D) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2))
      Antitone lam ∧
      G - (∑ k : Fin n, (y k - m k) ^ 2) ≤ O_secN n P - A_secN n 1 P ∧
      2 * (∑ k : Fin n, m k * y k) - (∑ k : Fin n, y k ^ 2) + G ≤ O_secN n P := by
  dsimp only
  set h : ℕ := 2 ^ (n - 1)
  set D : ℝ := (2 : ℝ) ^ n
  set r' : ℕ := min r (2 ^ n - r)
  set m : Fin n → ℝ := fun k => ((P * pauliSiteN n k 3).trace).re
  have h2h : 2 * h = 2 ^ n := by
    have : n = (n - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ, mul_comm]
  have hh_pos : 0 < h := pow_pos (by norm_num) _
  have hD_eq : D = 2 * (h : ℝ) := by
    have : (2 : ℝ) ^ n = ((2 ^ n : ℕ) : ℝ) := by norm_cast
    rw [show D = (2 : ℝ) ^ n from rfl, this, ← h2h]; push_cast; ring
  have hDpos : 0 < D := by positivity
  have hcardQN : Fintype.card (QN n) = 2 ^ n := by simp [QN]
  have hcardHalf : Fintype.card { x : QN n // x ⟨0, hn⟩ = false } = h := by
    let eH : (Fin (n - 1) → Bool) ≃ { x : QN n // x ⟨0, hn⟩ = false } :=
      { toFun := fun f => ⟨fun k => if hk : k.1 = 0 then false else f ⟨k.1 - 1, by omega⟩, by simp⟩
        invFun := fun x => fun j => x.1 ⟨j.1 + 1, by omega⟩
        left_inv := fun f => by ext j; simp
        right_inv := fun ⟨x, hx⟩ => by
          ext k
          by_cases hk : k.1 = 0
          · have hk0 : k = ⟨0, hn⟩ := Fin.ext hk
            subst hk0; simp [hx]
          · simp [hk, show k.1 - 1 + 1 = k.1 by omega] }
    rw [← Fintype.card_congr eH]
    simp [h]
  let e₀ : Fin h ≃ { x : QN n // x ⟨0, hn⟩ = false } :=
    Fintype.equivOfCardEq (by simp [hcardHalf])
  let rawMag : Fin h → ℝ := fun i =>
    |∑ k : Fin n, y k * (if (e₀ i).1 k then (-1 : ℝ) else 1)|
  let e_lam : Fin h ≃ { x : QN n // x ⟨0, hn⟩ = false } :=
    (Fin.revPerm.trans (Tuple.sort rawMag)).trans e₀
  let lam : Fin h → ℝ := fun i =>
    |∑ k : Fin n, y k * (if (e_lam i).1 k then (-1 : ℝ) else 1)|
  have hlam_anti : Antitone lam := fun a b hab =>
    Tuple.monotone_sort rawMag (Fin.rev_le_rev.mpr hab)
  have hlam_nn : ∀ i, 0 ≤ lam i := fun _ => abs_nonneg _
  refine ⟨e_lam, hlam_anti, ?_⟩
  have hexp := spinflip_odd_pauli_expansion P hPH hP2
  set Ptilde : MN n := spinFlipN n P
  set X : MN n := P - Ptilde
  set diagL : QN n → ℝ := diagLOf n y
  have hX_herm : X.IsHermitian := hexp.2.1.1
  have hnorm_eq : hsNormSqN n (X - Matrix.diagonal (fun x => (diagL x : ℂ))) =
      (4 / D) * (O_secN n P - A_secN n 1 P + ∑ k : Fin n, (m k - y k) ^ 2) :=
    shifted_diag_frobenius_eq P hPH hP2 halign y
  have hcard_pos : 0 < Fintype.card (QN n) := by rw [hcardQN]; positivity
  obtain ⟨eX, eL, hAntiX, hAntiL, hHW⟩ :=
    hermitian_trace_rearrangement_and_hw hcard_pos X hX_herm diagL
  let targetL : Fin (2 ^ n) → ℝ := fun k =>
    if hk : k.1 < h then (2 / D) * lam ⟨k.1, hk⟩
    else -((2 / D) * lam ⟨2 ^ n - 1 - k.1, by omega⟩)
  have htargetL_anti : Antitone targetL := by
    intro a b hab
    simp only [targetL]
    split_ifs with hb ha ha
    · exact mul_le_mul_of_nonneg_left (hlam_anti (Fin.mk_le_mk.mpr hab)) (by positivity)
    · omega
    · have h1 : 0 ≤ (2 / D) * lam ⟨a.1, ha⟩ := mul_nonneg (by positivity) (hlam_nn _)
      have h2 : 0 ≤ (2 / D) * lam ⟨2 ^ n - 1 - b.1, by omega⟩ := mul_nonneg (by positivity) (hlam_nn _)
      linarith
    · exact neg_le_neg (mul_le_mul_of_nonneg_left
        (hlam_anti (Fin.mk_le_mk.mpr (by omega))) (by positivity))
  let complQN : QN n → QN n := fun x k => !(x k)
  have hdiag_compl : ∀ x : QN n, diagL (complQN x) = - diagL x := by
    intro x
    simp only [diagL, diagLOf, complQN]
    rw [← mul_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    cases x k <;> simp
  let pickPos : { x : QN n // x ⟨0, hn⟩ = false } → QN n := fun u =>
    if 0 ≤ diagL u.1 then u.1 else complQN u.1
  have hpick_val : ∀ u, diagL (pickPos u) =
      (2 / D) * |∑ k : Fin n, y k * (if u.1 k then (-1 : ℝ) else 1)| := by
    intro u
    simp only [pickPos]
    split_ifs with hpos
    · have hsum_nn : 0 ≤ ∑ k : Fin n, y k * (if u.1 k then (-1 : ℝ) else 1) :=
        nonneg_of_mul_nonneg_right hpos (by positivity)
      rw [abs_of_nonneg hsum_nn]; rfl
    · rw [hdiag_compl]
      have hsum_neg : ∑ k : Fin n, y k * (if u.1 k then (-1 : ℝ) else 1) ≤ 0 := by
        have hlt : (2 / D) * ∑ k : Fin n, y k * (if u.1 k then (-1 : ℝ) else 1) < 0 :=
          lt_of_not_ge hpos
        nlinarith [div_pos (show (0 : ℝ) < 2 by norm_num) hDpos]
      rw [abs_of_nonpos hsum_neg]; simp only [diagL, diagLOf, D]; ring
  let eL_explicit : Fin (2 ^ n) ≃ QN n :=
    Equiv.ofBijective
      (fun k => if hk : k.1 < h then pickPos (e_lam ⟨k.1, hk⟩)
                else complQN (pickPos (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩)))
      (by
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨?_, by simp [hcardQN]⟩
        intro a b hab
        dsimp only at hab
        have hnorm_x : ∀ u : { x : QN n // x ⟨0, hn⟩ = false },
            (if (pickPos u) ⟨0, hn⟩ = false then pickPos u else complQN (pickPos u)) = u.1 ∧
            (if (complQN (pickPos u)) ⟨0, hn⟩ = false then complQN (pickPos u) else complQN (complQN (pickPos u))) = u.1 := by
          intro u
          have hcc : ∀ z : QN n, complQN (complQN z) = z := fun z => by ext k; simp [complQN]
          have hu0 : u.1 ⟨0, hn⟩ = false := u.2
          have hcu0 : complQN u.1 ⟨0, hn⟩ = true := by simp [complQN, hu0]
          by_cases hpos : 0 ≤ diagL u.1 <;> simp [pickPos, hpos, hu0, hcu0, hcc]
        have hu_eq : ∀ k : Fin (2 ^ n),
            (let z := if hk : k.1 < h then pickPos (e_lam ⟨k.1, hk⟩)
                      else complQN (pickPos (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩))
             if z ⟨0, hn⟩ = false then z else complQN z) =
            (if hk : k.1 < h then (e_lam ⟨k.1, hk⟩).1
             else (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩).1) := by
          intro k
          split_ifs with hk
          · exact (hnorm_x (e_lam ⟨k.1, hk⟩)).1
          · exact (hnorm_x (e_lam ⟨2 ^ n - 1 - k.1, by omega⟩)).2
        have h1 := congrArg (fun z : QN n => if z ⟨0, hn⟩ = false then z else complQN z) hab
        rw [hu_eq a, hu_eq b] at h1
        split_ifs at hab h1 with ha hb hb
        · exact Fin.ext (by simpa using congrArg Fin.val (e_lam.injective (Subtype.ext h1)))
        · have heq : (⟨a.1, ha⟩ : Fin h) = ⟨2 ^ n - 1 - b.1, by omega⟩ :=
            e_lam.injective (Subtype.ext h1)
          rw [heq] at hab
          have := congr_fun hab ⟨0, hn⟩
          simp [complQN] at this
        · have heq : (⟨2 ^ n - 1 - a.1, by omega⟩ : Fin h) = ⟨b.1, hb⟩ :=
            e_lam.injective (Subtype.ext h1)
          rw [heq] at hab
          have := congr_fun hab ⟨0, hn⟩
          simp [complQN] at this
        · have hval : 2 ^ n - 1 - a.1 = 2 ^ n - 1 - b.1 :=
            congrArg Fin.val (e_lam.injective (Subtype.ext h1))
          exact Fin.ext (by omega))
  have hdiag_eL : ∀ k : Fin (2 ^ n), diagL (eL_explicit k) = targetL k := by
    intro k
    simp only [eL_explicit, Equiv.ofBijective_apply, targetL]
    split_ifs with hk
    · exact hpick_val (e_lam ⟨k.1, hk⟩)
    · rw [hdiag_compl, hpick_val]
  have hanti_eq : ∀ {M : ℕ} (f : QN n → ℝ) (e₁ e₂ : Fin M ≃ QN n),
      Antitone (f ∘ e₁) → Antitone (f ∘ e₂) → ∀ k : Fin M, f (e₁ k) = f (e₂ k) := by
    intro M f e₁ e₂ h1 h2
    have hgt : ∀ μ : ℝ, (Finset.univ.filter (fun k : Fin M => μ < f (e₁ k))).card =
        (Finset.univ.filter (fun k : Fin M => μ < f (e₂ k))).card := by
      intro μ
      refine Finset.card_bij (fun k _ => e₂.symm (e₁ k)) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; simpa using hk
      · intro a _ b _ h; exact e₁.injective (e₂.symm.injective h)
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨e₁.symm (e₂ k), by simp [hk], by simp⟩
    intro k
    by_contra hne
    have hcards : ∀ (k : Fin M),
        (Finset.univ.filter (fun j : Fin M => j.1 < k.1)).card = k.1 ∧
        (Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1)).card = k.1 + 1 := by
      intro k
      constructor
      · have : Finset.univ.filter (fun j : Fin M => j.1 < k.1) =
            (Finset.range k.1).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨m, hm, hm'⟩ => by subst hm'; exact hm⟩
        rw [this, Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Fin.val h))]
        simp
      · have : Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1) =
            (Finset.range (k.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h => ⟨j.1, by omega, Fin.ext rfl⟩,
            fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
        rw [this, Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Fin.val h))]
        simp
    rcases lt_or_gt_of_ne hne with hlt | hgt'
    · have hsub1 : Finset.univ.filter (fun j : Fin M => f (e₁ k) < f (e₁ j)) ⊆
          Finset.univ.filter (fun j : Fin M => j.1 < k.1) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have h1le : f (e₁ j) ≤ f (e₁ k) := h1 (show k ≤ j from Fin.le_def.mpr (Nat.le_of_not_lt hge))
        linarith
      have hsub2 : Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1) ⊆
          Finset.univ.filter (fun j : Fin M => f (e₁ k) < f (e₂ j)) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hlt (h2 (show j ≤ k from Fin.le_def.mpr hj))
      have hle1 := Finset.card_le_card hsub1
      have hle2 := Finset.card_le_card hsub2
      rw [hgt (f (e₁ k))] at hle1
      have ⟨hc1, hc2⟩ := hcards k
      omega
    · have hsub1 : Finset.univ.filter (fun j : Fin M => f (e₂ k) < f (e₂ j)) ⊆
          Finset.univ.filter (fun j : Fin M => j.1 < k.1) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have h2le : f (e₂ j) ≤ f (e₂ k) := h2 (show k ≤ j from Fin.le_def.mpr (Nat.le_of_not_lt hge))
        linarith
      have hsub2 : Finset.univ.filter (fun j : Fin M => j.1 ≤ k.1) ⊆
          Finset.univ.filter (fun j : Fin M => f (e₂ k) < f (e₁ j)) := by
        intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact lt_of_lt_of_le hgt' (h1 (show j ≤ k from Fin.le_def.mpr hj))
      have hle1 := Finset.card_le_card hsub1
      have hle2 := Finset.card_le_card hsub2
      rw [← hgt (f (e₂ k))] at hle1
      have ⟨hc1, hc2⟩ := hcards k
      omega
  let eFin : Fin (2 ^ n) ≃ Fin (Fintype.card (QN n)) := finCongr hcardQN.symm
  let x_sort : Fin (2 ^ n) → ℝ := fun k => hX_herm.eigenvalues (eX (eFin k))
  have hx_anti : Antitone x_sort := fun a b hab => hAntiX (by simpa [eFin] using hab)
  have hL_match : ∀ k : Fin (2 ^ n), diagL (eL (eFin k)) = targetL k := by
    have h1 := hanti_eq diagL (eFin.trans eL) eL_explicit
      (fun a b hab => hAntiL (by simpa [eFin] using hab))
      (fun a b hab => by simpa [Function.comp, hdiag_eL] using htargetL_anti hab)
    intro k; exact (h1 k).trans (hdiag_eL k)
  -- Spectrum symmetry of X: x_sort (Fin.rev k) = - x_sort k
  have hX_symm : ∀ k : Fin (2 ^ n), x_sort (Fin.rev k) = - x_sort k := by
    have hcount_symm : ∀ μ : ℝ,
        (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = μ)).card =
        (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = -μ)).card := by
      have hle : ∀ μ : ℝ,
          (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = μ)).card ≤
          (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = -μ)).card := by
        intro μ
        rw [hermitian_eig_count_eq_finrank_ker X hX_herm μ,
            hermitian_eig_count_eq_finrank_ker X hX_herm (-μ)]
        let J : (QN n → ℂ) → (QN n → ℂ) := fun v => (Y_all n).mulVec (fun x => star (v x))
        have hJ_ker : ∀ v, (X - (μ : ℂ) • 1).mulVec v = 0 →
            (X - ((-μ : ℝ) : ℂ) • 1).mulVec (J v) = 0 := by
          intro v hv
          have hXv : X.mulVec v = (μ : ℂ) • v := by
            ext x; have hx := congr_fun hv x
            simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
              Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at hx; exact hx
          have hXbar : Xᵀ.mulVec (fun x => star (v x)) = (μ : ℂ) • (fun x => star (v x)) := by
            ext x
            have h1 := congrArg star (congr_fun hXv x)
            simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Pi.smul_apply,
              smul_eq_mul, Complex.star_def, Complex.conj_ofReal] at h1 ⊢
            rw [← h1]
            refine Finset.sum_congr rfl fun y _ => ?_
            have hxy : Xᵀ x y = star (X x y) := by
              have h := congr_fun (congr_fun hexp.2.1.1 y) x
              simpa [X, Matrix.conjTranspose_apply, Matrix.transpose_apply] using h.symm
            rw [hxy, Complex.star_def]
          have hXJv : X.mulVec (J v) = ((-μ : ℝ) : ℂ) • J v := by
            have hneg : X = -(Y_all n * Xᵀ * Y_all n) := by
              have := hexp.2.1.2; unfold spinFlipN at this
              calc X = -(-X) := (neg_neg X).symm
                _ = -(Y_all n * Xᵀ * Y_all n) := by rw [← this]
            calc X.mulVec (J v)
                = (-(Y_all n * Xᵀ * Y_all n)).mulVec ((Y_all n).mulVec (fun x => star (v x))) := by
                  conv_lhs => rw [hneg]
              _ = -((Y_all n * Xᵀ * (Y_all n * Y_all n)).mulVec (fun x => star (v x))) := by
                  simp [Matrix.neg_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
              _ = -((Y_all n).mulVec (Xᵀ.mulVec (fun x => star (v x)))) := by
                  rw [Y_all_sq, Matrix.mul_one, Matrix.mulVec_mulVec]
              _ = -((Y_all n).mulVec ((μ : ℂ) • (fun x => star (v x)))) := by rw [hXbar]
              _ = ((-μ : ℝ) : ℂ) • J v := by rw [Matrix.mulVec_smul]; ext x; simp [J]
          ext x
          simp only [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            Pi.sub_apply, Pi.zero_apply, hXJv, sub_self]
        let K1 := LinearMap.ker (Matrix.toLin' (X - (μ : ℂ) • (1 : MN n)))
        let K2 := LinearMap.ker (Matrix.toLin' (X - ((-μ : ℝ) : ℂ) • (1 : MN n)))
        let b1 := Module.finBasis ℂ K1
        let f : Fin (Module.finrank ℂ K1) → K2 :=
          fun j => ⟨J (b1 j).1, hJ_ker (b1 j).1 (LinearMap.mem_ker.mp (b1 j).2)⟩
        have hli : LinearIndependent ℂ f := by
          rw [Fintype.linearIndependent_iff]
          intro c hc
          have hsum0 : ∑ j, c j • J (b1 j).1 = 0 := by
            have := congrArg Subtype.val hc; simpa [f] using this
          have hconj_sum : ∑ j, (star (c j)) • (b1 j).1 = 0 := by
            have h1 : (Y_all n).mulVec (∑ j, c j • J (b1 j).1) = 0 := by
              rw [hsum0, Matrix.mulVec_zero]
            have h2 : (Y_all n).mulVec (∑ j, c j • J (b1 j).1) =
                ∑ j, c j • (fun x => star ((b1 j).1 x)) := by
              rw [Matrix.mulVec_sum]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Matrix.mulVec_smul]
              simp only [J, Matrix.mulVec_mulVec, Y_all_sq, Matrix.one_mulVec]
            rw [h2] at h1
            ext x
            have hx := congrArg star (congr_fun h1 x)
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
              star_sum, star_mul', star_star] at hx ⊢
            exact hx
          have hzero := (Fintype.linearIndependent_iff.mp b1.linearIndependent)
            (fun j => star (c j)) (Subtype.ext (by simpa using hconj_sum))
          intro j; exact star_eq_zero.mp (hzero j)
        simpa [Fintype.card_fin, K1, K2] using hli.fintype_card_le_finrank
      intro μ; exact le_antisymm (hle μ) (by simpa using hle (-μ))
    let eNeg : Fin (2 ^ n) ≃ QN n := Fin.revPerm.trans (eFin.trans eX)
    have hgt_neg : ∀ μ : ℝ,
        (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < - x_sort (Fin.rev k))).card =
        (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < x_sort k)).card := by
      intro μ
      have h1 : (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < - x_sort (Fin.rev k))).card =
          (Finset.univ.filter (fun i : QN n => μ < - hX_herm.eigenvalues i)).card := by
        refine Finset.card_bij (fun k _ => eNeg k) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro a _ b _ h; exact eNeg.injective h
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨eNeg.symm i, by simp [hi, x_sort, eNeg], eNeg.apply_symm_apply i⟩
      have h2 : (Finset.univ.filter (fun k : Fin (2 ^ n) => μ < x_sort k)).card =
          (Finset.univ.filter (fun i : QN n => μ < hX_herm.eigenvalues i)).card := by
        refine Finset.card_bij (fun k _ => eX (eFin k)) ?_ ?_ ?_
        · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
        · intro a _ b _ h; exact eFin.injective (eX.injective h)
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          exact ⟨eFin.symm (eX.symm i), by simp [hi, x_sort], by simp⟩
      rw [h1, h2]
      let V : Finset ℝ := (Finset.univ.image hX_herm.eigenvalues ∪
          Finset.univ.image (fun i => - hX_herm.eigenvalues i)).filter (fun v => μ < v)
      have hpart1 : (Finset.univ.filter (fun i : QN n => μ < - hX_herm.eigenvalues i)).card =
          ∑ v ∈ V, (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = -v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, V,
            Finset.mem_union, Finset.mem_image]
          exact ⟨fun hi => ⟨-hX_herm.eigenvalues i, ⟨Or.inr ⟨i, rfl⟩, hi⟩, by simp⟩,
            fun ⟨_, ⟨_, hv⟩, heq⟩ => by linarith⟩
        · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro i h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (by linarith)
      have hpart2 : (Finset.univ.filter (fun i : QN n => μ < hX_herm.eigenvalues i)).card =
          ∑ v ∈ V, (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = v)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, V,
            Finset.mem_union, Finset.mem_image]
          exact ⟨fun hi => ⟨hX_herm.eigenvalues i, ⟨Or.inl ⟨i, rfl⟩, hi⟩, rfl⟩,
            fun ⟨_, ⟨_, hv⟩, heq⟩ => by linarith⟩
        · intro v₁ _ v₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
          intro i h1 h2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
      rw [hpart1, hpart2]
      exact Finset.sum_congr rfl fun v _ => (hcount_symm v).symm
    have hanti_neg : Antitone (fun k : Fin (2 ^ n) => - x_sort (Fin.rev k)) := fun a b hab =>
      neg_le_neg (hx_anti (Fin.rev_le_rev.mpr hab))
    intro k
    have hkeq : - x_sort (Fin.rev k) = x_sort k := by
      by_contra hne
      have hcards :
          (Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1)).card = k.1 ∧
          (Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1)).card = k.1 + 1 := by
        constructor
        · have : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1) =
              (Finset.range k.1).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, h, Fin.ext rfl⟩, fun ⟨m, hm, hm'⟩ => by subst hm'; exact hm⟩
          rw [this, Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Fin.val h))]
          simp
        · have : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1) =
              (Finset.range (k.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
            ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_range]
            exact ⟨fun h => ⟨j.1, by omega, Fin.ext rfl⟩,
              fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
          rw [this, Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Fin.val h))]
          simp
      rcases lt_or_gt_of_ne hne with hlt | hgt'
      · have hsub1 : Finset.univ.filter (fun j : Fin (2 ^ n) => - x_sort (Fin.rev k) < - x_sort (Fin.rev j)) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge; linarith [hanti_neg (Nat.le_of_not_lt hge)]
        have hsub2 : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => - x_sort (Fin.rev k) < x_sort j) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_of_lt_of_le hlt (hx_anti (Fin.mk_le_mk.mpr hj))
        have hle1 := Finset.card_le_card hsub1
        have hle2 := Finset.card_le_card hsub2
        rw [hgt_neg (- x_sort (Fin.rev k))] at hle1
        omega
      · have hsub1 : Finset.univ.filter (fun j : Fin (2 ^ n) => x_sort k < x_sort j) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 < k.1) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hge; linarith [hx_anti (Nat.le_of_not_lt hge)]
        have hsub2 : Finset.univ.filter (fun j : Fin (2 ^ n) => j.1 ≤ k.1) ⊆
            Finset.univ.filter (fun j : Fin (2 ^ n) => x_sort k < - x_sort (Fin.rev j)) := by
          intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact lt_of_lt_of_le hgt' (hanti_neg (Fin.mk_le_mk.mpr hj))
        have hle1 := Finset.card_le_card hsub1
        have hle2 := Finset.card_le_card hsub2
        rw [← hgt_neg (x_sort k)] at hle1
        omega
    linarith
  -- Rank bound: count(eig X = 0) ≥ 2^n - 2 * r'
  have hker_proj : ∀ Q : MN n, Qᴴ = Q → Q * Q = Q → ∀ s : ℕ, Q.trace = (s : ℂ) →
      Module.finrank ℂ (LinearMap.ker (Matrix.toLin' Q)) = 2 ^ n - s ∧ s ≤ 2 ^ n := by
    intro Q hQH hQ2 s hQtr
    have hQh : Q.IsHermitian := hQH
    have hU_left : (hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n) = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp hQh.eigenvectorUnitary.2
    let Dq := Matrix.diagonal (fun j : QN n => (hQh.eigenvalues j : ℂ))
    have hspec' : Q = (hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ := by
      simpa [Dq, Matrix.star_eq_conjTranspose, Function.comp_def] using hQh.spectral_theorem
    have h01 : ∀ i : QN n, hQh.eigenvalues i = 0 ∨ hQh.eigenvalues i = 1 := by
      intro i
      have hDq2 : Dq * Dq = Dq := by
        have h1 : (hQh.eigenvectorUnitary : MN n) * (Dq * Dq) * (hQh.eigenvectorUnitary : MN n)ᴴ =
            (hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ := by
          calc (hQh.eigenvectorUnitary : MN n) * (Dq * Dq) * (hQh.eigenvectorUnitary : MN n)ᴴ
              = ((hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ) *
                ((hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ) := by
                simp only [Matrix.mul_assoc]
                rw [← Matrix.mul_assoc (hQh.eigenvectorUnitary : MN n)ᴴ, hU_left, Matrix.one_mul]
            _ = Q * Q := by rw [← hspec']
            _ = Q := hQ2
            _ = (hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ := hspec'
        calc Dq * Dq
            = ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) * (Dq * Dq) *
              ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) := by
              rw [hU_left, Matrix.one_mul, Matrix.mul_one]
          _ = (hQh.eigenvectorUnitary : MN n)ᴴ *
              ((hQh.eigenvectorUnitary : MN n) * (Dq * Dq) * (hQh.eigenvectorUnitary : MN n)ᴴ) *
              (hQh.eigenvectorUnitary : MN n) := by simp only [Matrix.mul_assoc]
          _ = (hQh.eigenvectorUnitary : MN n)ᴴ *
              ((hQh.eigenvectorUnitary : MN n) * Dq * (hQh.eigenvectorUnitary : MN n)ᴴ) *
              (hQh.eigenvectorUnitary : MN n) := by rw [h1]
          _ = ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) * Dq *
              ((hQh.eigenvectorUnitary : MN n)ᴴ * (hQh.eigenvectorUnitary : MN n)) := by
              simp only [Matrix.mul_assoc]
          _ = Dq := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
      have hi := congr_fun (congr_fun hDq2 i) i
      simp only [Dq, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hi
      have hre := congrArg Complex.re hi
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      rcases mul_eq_zero.mp (show hQh.eigenvalues i * (hQh.eigenvalues i - 1) = 0 by linarith) with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    have htr_sum : ∑ i : QN n, hQh.eigenvalues i = (s : ℝ) := by
      have htrC : Q.trace = ∑ i : QN n, (hQh.eigenvalues i : ℂ) := by
        conv_lhs => rw [hspec']
        rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU_left, Matrix.one_mul, Matrix.trace_diagonal]
      rw [hQtr] at htrC
      have hre := congrArg Complex.re htrC
      simp only [Complex.natCast_re, Complex.re_sum, Complex.ofReal_re] at hre
      exact hre.symm
    have hc1 : (Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 1)).card = s := by
      have hsum_eq : ∑ i : QN n, hQh.eigenvalues i =
          ((Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 1)).card : ℝ) := by
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rcases h01 i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hsum_eq] at htr_sum; exact_mod_cast htr_sum
    have hs_le : s ≤ 2 ^ n := by
      rw [← hc1, ← hcardQN]; exact Finset.card_filter_le _ _
    have hc0 : (Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 0)).card = 2 ^ n - s := by
      have htot : (Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 0)).card +
          (Finset.univ.filter (fun i : QN n => ¬ hQh.eigenvalues i = 0)).card = 2 ^ n := by
        have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : QN n => hQh.eigenvalues i = 0) (fun _ => (1 : ℕ))
        simpa [hcardQN] using hs
      have hneg : Finset.univ.filter (fun i : QN n => ¬ hQh.eigenvalues i = 0) =
          Finset.univ.filter (fun i : QN n => hQh.eigenvalues i = 1) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases h01 i with h0 | h1
        · simp [h0]
        · simp [h1]
      rw [hneg, hc1] at htot; omega
    have hker0 := hermitian_eig_count_eq_finrank_ker Q hQh 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at hker0
    exact ⟨by rw [← hker0, hc0], hs_le⟩
  have hker_diff : ∀ Q₁ Q₂ : MN n, Q₁ᴴ = Q₁ → Q₁ * Q₁ = Q₁ → Q₂ᴴ = Q₂ → Q₂ * Q₂ = Q₂ →
      ∀ s : ℕ, Q₁.trace = (s : ℂ) → Q₂.trace = (s : ℂ) → Q₁ - Q₂ = X →
      2 ^ n - 2 * s ≤ (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = 0)).card := by
    intro Q₁ Q₂ h1H h12 h2H h22 s h1tr h2tr hdiff
    have hkerX := hermitian_eig_count_eq_finrank_ker X hX_herm 0
    rw [Complex.ofReal_zero, zero_smul, sub_zero] at hkerX
    rw [hkerX]
    have hsub : LinearMap.ker (Matrix.toLin' Q₁) ⊓ LinearMap.ker (Matrix.toLin' Q₂) ≤
        LinearMap.ker (Matrix.toLin' X) := by
      intro v hv
      have hv1 : Q₁.mulVec v = 0 := by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv.1
      have hv2 : Q₂.mulVec v = 0 := by simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using hv.2
      rw [LinearMap.mem_ker, Matrix.toLin'_apply, ← hdiff, Matrix.sub_mulVec, hv1, hv2, sub_zero]
    have hfr_sub := Submodule.finrank_mono hsub
    have hfr_sup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker (Matrix.toLin' Q₁)) (LinearMap.ker (Matrix.toLin' Q₂))
    have hfr_le : Module.finrank ℂ ↥(LinearMap.ker (Matrix.toLin' Q₁) ⊔ LinearMap.ker (Matrix.toLin' Q₂)) ≤ 2 ^ n := by
      calc Module.finrank ℂ ↥(LinearMap.ker (Matrix.toLin' Q₁) ⊔ LinearMap.ker (Matrix.toLin' Q₂))
          ≤ Module.finrank ℂ (QN n → ℂ) := Submodule.finrank_le _
        _ = 2 ^ n := by rw [Module.finrank_fintype_fun_eq_card, hcardQN]
    have hk1 := (hker_proj Q₁ h1H h12 s h1tr).1
    have hk2 := (hker_proj Q₂ h2H h22 s h2tr).1
    omega
  have hr_le : r ≤ 2 ^ n := (hker_proj P hPH hP2 r hPtr).2
  have hker_r1 := hker_diff P Ptilde hPH hP2 hexp.1.1 hexp.1.2.1 r hPtr
    (hexp.1.2.2.trans hPtr) rfl
  have hker_r2 : 2 ^ n - 2 * (2 ^ n - r) ≤
      (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = 0)).card := by
    have h1tr : (1 - Ptilde).trace = ((2 ^ n - r : ℕ) : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, hcardQN, hexp.1.2.2, hPtr, Nat.cast_sub hr_le]
    have h2tr : (1 - P).trace = ((2 ^ n - r : ℕ) : ℂ) := by
      rw [Matrix.trace_sub, Matrix.trace_one, hcardQN, hPtr, Nat.cast_sub hr_le]
    exact hker_diff (1 - Ptilde) (1 - P)
      (by simp [hexp.1.1])
      (by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hexp.1.2.1]; abel)
      (by simp [hPH])
      (by simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel)
      (2 ^ n - r) h1tr h2tr (by change (1 - Ptilde) - (1 - P) = P - Ptilde; abel)
  have hzero_count : 2 ^ n - 2 * r' ≤
      (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k = 0)).card := by
    have hbij : (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k = 0)).card =
        (Finset.univ.filter (fun i : QN n => hX_herm.eigenvalues i = 0)).card := by
      refine Finset.card_bij (fun k _ => eX (eFin k)) ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk
      · intro a _ b _ h; exact eFin.injective (eX.injective h)
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact ⟨eFin.symm (eX.symm i), by simp [hi, x_sort], by simp⟩
    rw [hbij]; unfold r'
    rcases le_total r (2 ^ n - r) with hle | hle
    · rw [min_eq_left hle]; exact hker_r1
    · rw [min_eq_right hle]; exact hker_r2
  let s : Fin h → ℝ := fun i => x_sort ⟨i.1, by omega⟩
  have hs_nn : ∀ i : Fin h, 0 ≤ s i := by
    intro i
    have hge := hx_anti (show (⟨i.1, by omega⟩ : Fin (2 ^ n)) ≤ Fin.rev ⟨i.1, by omega⟩ by
      simp only [Fin.le_def, Fin.val_rev]; omega)
    linarith [hX_symm ⟨i.1, by omega⟩]
  have hs_le1 : ∀ i : Fin h, s i ≤ 1 := fun i =>
    (abs_le.mp (hexp.2.2.1 hX_herm (eX (eFin ⟨i.1, by omega⟩)))).2
  have hs_zero : ∀ i : Fin h, r' ≤ i.1 → s i = 0 := by
    intro i hi
    by_contra hne
    have hpos : 0 < s i := lt_of_le_of_ne (hs_nn i) (Ne.symm hne)
    have hdisj : Disjoint
        (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1))
        (Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2; omega
    have hsub_nz :
        (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1)) ∪
        (Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)) ⊆
        Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k ≠ 0) := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      rcases hk with hk1 | hk2
      · linarith [hx_anti (show k ≤ ⟨i.1, by omega⟩ from Fin.mk_le_mk.mpr hk1)]
      · have hle := hx_anti (show Fin.rev ⟨i.1, by omega⟩ ≤ k by
          simp only [Fin.le_def, Fin.val_rev]; omega)
        linarith [hX_symm ⟨i.1, by omega⟩]
    have hc1 : (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1)).card = i.1 + 1 := by
      have : Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1) =
          (Finset.range (i.1 + 1)).attach.image (fun p => ⟨p.1, by have := Finset.mem_range.mp p.2; omega⟩) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        exact ⟨fun h => ⟨k.1, by omega, Fin.ext rfl⟩,
          fun ⟨m, hm, hm'⟩ => by have := congrArg Fin.val hm'; dsimp at this; omega⟩
      rw [this, Finset.card_image_of_injective _ (fun p q h => Subtype.ext (congrArg Fin.val h))]
      simp
    have hc2 : (Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)).card = i.1 + 1 := by
      have : Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1) =
          (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1)).image Fin.rev := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun hk => ⟨Fin.rev k, by simp only [Fin.val_rev]; omega, Fin.rev_rev k⟩,
          fun ⟨j, hj, hjk⟩ => by subst hjk; simp only [Fin.val_rev]; omega⟩
      rw [this, Finset.card_image_of_injective _ Fin.rev_injective, hc1]
    have hcard_nz : 2 * (i.1 + 1) ≤ (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k ≠ 0)).card := by
      calc 2 * (i.1 + 1) = (i.1 + 1) + (i.1 + 1) := by ring
        _ = (Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 ≤ i.1) ∪
             Finset.univ.filter (fun k : Fin (2 ^ n) => 2 ^ n - 1 - i.1 ≤ k.1)).card := by
            rw [Finset.card_union_of_disjoint hdisj, hc1, hc2]
        _ ≤ _ := Finset.card_le_card hsub_nz
    have htot : (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k = 0)).card +
        (Finset.univ.filter (fun k : Fin (2 ^ n) => x_sort k ≠ 0)).card = 2 ^ n := by
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k : Fin (2 ^ n) => x_sort k = 0) (fun _ => (1 : ℕ))
      simpa only [ne_eq, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
        Fintype.card_fin] using hs
    omega
  have hHW_pair : ∑ k : Fin (Fintype.card (QN n)), (hX_herm.eigenvalues (eX k) - diagL (eL k)) ^ 2 =
      2 * ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := by
    rw [← Equiv.sum_comp eFin]
    have hrew : ∑ k : Fin (2 ^ n), (hX_herm.eigenvalues (eX (eFin k)) - diagL (eL (eFin k))) ^ 2 =
        ∑ k : Fin (2 ^ n), (x_sort k - targetL k) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [hL_match k]
    rw [hrew, ← Finset.sum_filter_add_sum_filter_not _ (fun k : Fin (2 ^ n) => k.1 < h)]
    have htop : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) => k.1 < h),
        (x_sort k - targetL k) ^ 2 = ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := by
      refine Finset.sum_bij (fun k hk => ⟨k.1, (Finset.mem_filter.mp hk).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab; exact Fin.ext (by simpa using congrArg Fin.val hab)
      · intro i _; exact ⟨⟨i.1, by omega⟩, by simp [i.2], Fin.ext rfl⟩
      · intro k hk; have hlt : k.1 < h := (Finset.mem_filter.mp hk).2; simp [s, targetL, hlt]
    have hbot : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 ^ n) => ¬ k.1 < h),
        (x_sort k - targetL k) ^ 2 = ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := by
      refine Finset.sum_bij (fun k hk => ⟨2 ^ n - 1 - k.1, by
        have := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hval : 2 ^ n - 1 - a.1 = 2 ^ n - 1 - b.1 := congrArg Fin.val hab
        exact Fin.ext (by omega)
      · intro i _
        exact ⟨⟨2 ^ n - 1 - i.1, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega,
          Fin.ext (by dsimp; omega)⟩
      · intro k hk
        have hge : ¬ k.1 < h := (Finset.mem_filter.mp hk).2
        have hsym : x_sort k = -s ⟨2 ^ n - 1 - k.1, by omega⟩ := by
          have hk' : k = Fin.rev ⟨2 ^ n - 1 - k.1, by omega⟩ :=
            Fin.ext (by simp only [Fin.val_rev]; omega)
          conv_lhs => rw [hk']; rw [hX_symm]
        have htl : targetL k = -(2 / D * lam ⟨2 ^ n - 1 - k.1, by omega⟩) := by
          simp only [targetL, hge, ↓reduceDIte]
        rw [hsym, htl]; ring
    rw [htop, hbot]; ring
  have hclip := (paired_spectrum_rank_clipping_min hh_pos r' lam hlam_nn).1 s hs_nn hs_le1 hs_zero
  rw [← hD_eq] at hclip
  set G : ℝ := (2 / D) *
    ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
     (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2))
  have hcomb : (4 / D) * G ≤ (4 / D) * (O_secN n P - A_secN n 1 P + ∑ k : Fin n, (m k - y k) ^ 2) := by
    have hmul_eq : (4 / D) * G = (8 / D ^ 2) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin h => r' ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin h => i.1 < r'), (max 0 (lam i - D / 2)) ^ 2)) := by
      simp only [G]; field_simp [ne_of_gt hDpos]; ring
    rw [hmul_eq]
    calc _ ≤ 2 * ∑ i : Fin h, (s i - (2 / D) * lam i) ^ 2 := hclip
      _ = ∑ k : Fin (Fintype.card (QN n)), (hX_herm.eigenvalues (eX k) - diagL (eL k)) ^ 2 := hHW_pair.symm
      _ ≤ hsNormSqN n (X - Matrix.diagonal (fun x => (diagL x : ℂ))) := hHW
      _ = (4 / D) * (O_secN n P - A_secN n 1 P + ∑ k : Fin n, (m k - y k) ^ 2) := hnorm_eq
  have hG_bound : G ≤ O_secN n P - A_secN n 1 P + ∑ k : Fin n, (m k - y k) ^ 2 :=
    le_of_mul_le_mul_left hcomb (by positivity)
  have hsq_symm : ∑ k : Fin n, (m k - y k) ^ 2 = ∑ k : Fin n, (y k - m k) ^ 2 :=
    Finset.sum_congr rfl fun k _ => by ring
  have h1 : G - ∑ k : Fin n, (y k - m k) ^ 2 ≤ O_secN n P - A_secN n 1 P := by linarith
  have hA1 : A_secN n 1 P = ∑ k : Fin n, m k ^ 2 := A_secN_one_eq_sum_sq P hPH halign
  have hexpand : ∑ k : Fin n, (y k - m k) ^ 2 =
      (∑ k : Fin n, y k ^ 2) - 2 * (∑ k : Fin n, m k * y k) + (∑ k : Fin n, m k ^ 2) := by
    have hpt : ∀ k : Fin n, (y k - m k) ^ 2 = y k ^ 2 - 2 * (m k * y k) + m k ^ 2 := fun k => by ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  exact ⟨h1, by linarith⟩

/-- Signed sum magnitude `|y₀ ± y₁ ± y₂ ± y₃|` indexed by `v : Fin 8`. -/
def signedSum4 (y : Fin 4 → ℝ) (v : Fin 8) : ℝ :=
  |y 0 + (if v.1 % 2 = 1 then -y 1 else y 1) +
   (if (v.1 / 2) % 2 = 1 then -y 2 else y 2) +
   (if (v.1 / 4) % 2 = 1 then -y 3 else y 3)|

/-- Explicit four-qubit rank-five `G(y)` given a triple `(a, b, c)` of the 3 smallest indices. -/
def G4_triple (y : Fin 4 → ℝ) (a b c : Fin 8) : ℝ :=
  (1 / 8 : ℝ) *
    ((∑ v ∈ ({a, b, c} : Finset (Fin 8)), signedSum4 y v ^ 2) +
     (∑ v ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ a ∧ v ≠ b ∧ v ≠ c),
       (max 0 (signedSum4 y v - 8)) ^ 2))

private lemma G4_triple_eq_sorted_sum (y : Fin 4 → ℝ) (a b c : Fin 8)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmin : ∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
      signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v)
    (lam : Fin 8 → ℝ) (σ : Fin 8 ≃ Fin 8)
    (hlam_anti : Antitone lam) (hlam_σ : ∀ v : Fin 8, lam (σ v) = signedSum4 y v) :
    G4_triple y a b c =
      (1 / 8 : ℝ) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin 8 => 5 ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < 5),
           (max 0 (lam i - 8)) ^ 2)) := by
  let S : Finset (Fin 8) := {a, b, c}
  let S' : Finset (Fin 8) := S.image σ
  let T : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => 5 ≤ i.1)
  have hS_card : S.card = 3 := by simp [S, hab, hac, hbc]
  have hS'_card : S'.card = 3 := by
    rw [Finset.card_image_of_injective _ σ.injective, hS_card]
  have hT_card : T.card = 3 := by decide
  unfold G4_triple
  apply congrArg ((1 / 8 : ℝ) * ·)
  let f : ℝ → ℝ := fun u => u ^ 2 - (max 0 (u - 8)) ^ 2
  have hLHS : (∑ v ∈ S, signedSum4 y v ^ 2) +
      (∑ v ∈ Finset.univ.filter (fun v : Fin 8 => v ≠ a ∧ v ≠ b ∧ v ≠ c),
        (max 0 (signedSum4 y v - 8)) ^ 2) =
      (∑ v : Fin 8, (max 0 (signedSum4 y v - 8)) ^ 2) + ∑ v ∈ S, f (signedSum4 y v) := by
    have hcomp : Finset.univ.filter (fun v : Fin 8 => v ≠ a ∧ v ≠ b ∧ v ≠ c) = Finset.univ \ S := by
      ext v; simp [S]
    rw [hcomp]
    have htot := Finset.sum_sdiff (s₁ := S) (s₂ := Finset.univ)
      (f := fun v : Fin 8 => (max 0 (signedSum4 y v - 8)) ^ 2) (Finset.subset_univ S)
    have hfsum : ∑ v ∈ S, f (signedSum4 y v) =
        (∑ v ∈ S, signedSum4 y v ^ 2) - ∑ v ∈ S, (max 0 (signedSum4 y v - 8)) ^ 2 :=
      Finset.sum_sub_distrib _ _
    linarith
  have hRHS : (∑ i ∈ T, lam i ^ 2) +
      (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < 5), (max 0 (lam i - 8)) ^ 2) =
      (∑ i : Fin 8, (max 0 (lam i - 8)) ^ 2) + ∑ i ∈ T, f (lam i) := by
    have hcomp : Finset.univ.filter (fun i : Fin 8 => i.1 < 5) = Finset.univ \ T := by
      ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]; omega
    rw [hcomp]
    have htot := Finset.sum_sdiff (s₁ := T) (s₂ := Finset.univ)
      (f := fun i : Fin 8 => (max 0 (lam i - 8)) ^ 2) (Finset.subset_univ T)
    have hfsum : ∑ i ∈ T, f (lam i) =
        (∑ i ∈ T, lam i ^ 2) - ∑ i ∈ T, (max 0 (lam i - 8)) ^ 2 :=
      Finset.sum_sub_distrib _ _
    linarith
  rw [hLHS, hRHS]
  have htot_eq : ∑ v : Fin 8, (max 0 (signedSum4 y v - 8)) ^ 2 =
      ∑ i : Fin 8, (max 0 (lam i - 8)) ^ 2 := by
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun v _ => by rw [hlam_σ v]
  have hS_to_S' : ∑ v ∈ S, f (signedSum4 y v) = ∑ i ∈ S', f (lam i) := by
    rw [Finset.sum_image (fun x _ y _ h => σ.injective h)]
    refine Finset.sum_congr rfl fun v _ => by rw [hlam_σ v]
  rw [htot_eq, hS_to_S']
  apply congrArg ((∑ i : Fin 8, (max 0 (lam i - 8)) ^ 2) + ·)
  have hS'_min : ∀ u ∈ S', ∀ w : Fin 8, w ∉ S' → lam u ≤ lam w := by
    intro u hu w hw
    rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
    have hvw : σ.symm w ∉ S := fun h => hw (Finset.mem_image.mpr ⟨σ.symm w, h, σ.apply_symm_apply w⟩)
    have hne : σ.symm w ≠ a ∧ σ.symm w ≠ b ∧ σ.symm w ≠ c := by
      simp [S] at hvw; tauto
    have hle := hmin (σ.symm w) hne.1 hne.2.1 hne.2.2
    rw [hlam_σ v, show lam w = signedSum4 y (σ.symm w) by
      rw [← hlam_σ (σ.symm w), σ.apply_symm_apply]]
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hle.1
    · exact hle.2.1
    · exact hle.2.2
  have hdiff_eq : ∀ u ∈ S' \ T, ∀ w ∈ T \ S', lam u = lam w := by
    intro u hu w hw
    have huS : u ∈ S' := (Finset.mem_sdiff.mp hu).1
    have huT : u ∉ T := (Finset.mem_sdiff.mp hu).2
    have hwT : w ∈ T := (Finset.mem_sdiff.mp hw).1
    have hwS : w ∉ S' := (Finset.mem_sdiff.mp hw).2
    have h1 : lam u ≤ lam w := hS'_min u huS w hwS
    have h2 : lam w ≤ lam u := by
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at huT hwT
      exact hlam_anti (Fin.mk_le_mk.mpr (by omega))
    exact le_antisymm h1 h2
  have hcard_diff : (S' \ T).card = (T \ S').card := by
    have h1 := Finset.card_sdiff_add_card_inter S' T
    have h2 := Finset.card_sdiff_add_card_inter T S'
    rw [Finset.inter_comm] at h2
    omega
  have hsum_diff : ∑ i ∈ S' \ T, f (lam i) = ∑ i ∈ T \ S', f (lam i) := by
    by_cases hemp : (S' \ T).Nonempty
    · rcases hemp with ⟨u₀, hu₀⟩
      have hpos : 0 < (S' \ T).card := Finset.card_pos.mpr ⟨u₀, hu₀⟩
      have hw_ne : (T \ S').Nonempty := Finset.card_pos.mp (by omega)
      rcases hw_ne with ⟨w₀, hw₀⟩
      have hL : ∑ i ∈ S' \ T, f (lam i) = (S' \ T).card • f (lam w₀) := by
        rw [← Finset.sum_const]
        exact Finset.sum_congr rfl fun u hu => congrArg f (hdiff_eq u hu w₀ hw₀)
      have hR : ∑ i ∈ T \ S', f (lam i) = (T \ S').card • f (lam w₀) := by
        rw [← Finset.sum_const]
        exact Finset.sum_congr rfl fun w hw => congrArg f ((hdiff_eq u₀ hu₀ w hw).symm.trans (hdiff_eq u₀ hu₀ w₀ hw₀))
      rw [hL, hR, hcard_diff]
    · have h1 : S' \ T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hemp
      have h2 : T \ S' = ∅ := Finset.card_eq_zero.mp (by rw [← hcard_diff, h1, Finset.card_empty])
      simp [h1, h2]
  have hs1 : (∑ i ∈ S' \ T, f (lam i)) + (∑ i ∈ S' ∩ T, f (lam i)) = ∑ i ∈ S', f (lam i) := by
    rw [← Finset.sdiff_inter_self_left S' T]
    exact Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S') (s₂ := T))
  have hs2 : (∑ i ∈ T \ S', f (lam i)) + (∑ i ∈ T ∩ S', f (lam i)) = ∑ i ∈ T, f (lam i) := by
    rw [← Finset.sdiff_inter_self_left T S']
    exact Finset.sum_sdiff (Finset.inter_subset_left (s₁ := T) (s₂ := S'))
  rw [Finset.inter_comm] at hs2
  linarith

/-- **Paper Eq. (2) (Four-qubit rank-five convex quadratic certificate)**:
For every four-qubit rank-five locally `Z`-aligned orthoprojector `P`, every reference vector
`y : Fin 4 → ℝ`, every `β ≥ 0`, and any 3 distinct indices `a, b, c : Fin 8` whose signed sums
are `≤` the remaining 5 signed sums:
`A₁(P) - β A₃(P) ≤ (1 + β) ‖m‖² - 2 β (m · y) + β (‖y‖² - G4_triple y a b c)`. -/
theorem cor_four_qubit_shifted_quadratic_bound (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (y : Fin 4 → ℝ) (β : ℝ) (hβ : 0 ≤ β)
    (a b c : Fin 8) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hmin : ∀ v : Fin 8, v ≠ a → v ≠ b → v ≠ c →
      signedSum4 y a ≤ signedSum4 y v ∧ signedSum4 y b ≤ signedSum4 y v ∧ signedSum4 y c ≤ signedSum4 y v) :
    let m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
    A_sec 1 P - β * A_sec 3 P ≤
      (1 + β) * (∑ k : Fin 4, m k ^ 2) - 2 * β * (∑ k : Fin 4, m k * y k) +
      β * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c) := by
  dsimp only
  set m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  obtain ⟨e_lam, hlam_anti, h1, h2⟩ :=
    thm1_shifted_odd_sector_rank_clipping (by omega : 0 < 4) 5 P hPH hP2 (by simpa using hPtr) halign y
  let _ := h1
  -- Connect A_sec 1/3 P with A_secN 4 1/3 P and O_secN 4 P = A_sec 1 P + A_sec 3 P
  have hA_eq : ∀ j : ℕ, A_sec j P = A_secN 4 j P := by
    intro j; unfold A_sec A_secN
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show pauli4 w = pauliN 4 w from rfl, Matrix.trace_mul_comm]
  have hO_eq : O_secN 4 P = A_sec 1 P + A_sec 3 P := by
    unfold O_secN
    have hfilt : (Finset.range 5).filter Odd = {1, 3} := by decide
    rw [hfilt, Finset.sum_pair (by decide : (1 : ℕ) ≠ 3), ← hA_eq 1, ← hA_eq 3]
  -- Bijection between Fin 8 and { x : QN 4 // x 0 = false } matching signedSum4
  let e8 : Fin 8 ≃ { x : QN 4 // x ⟨0, by omega⟩ = false } :=
    { toFun := fun v =>
        ⟨fun k => match k with
          | ⟨0, _⟩ => false
          | ⟨1, _⟩ => decide (v.1 % 2 = 1)
          | ⟨2, _⟩ => decide ((v.1 / 2) % 2 = 1)
          | ⟨3, _⟩ => decide ((v.1 / 4) % 2 = 1), rfl⟩
      invFun := fun x =>
        ⟨(if x.1 1 then 1 else 0) + 2 * (if x.1 2 then 1 else 0) + 4 * (if x.1 3 then 1 else 0), by
          cases x.1 1 <;> cases x.1 2 <;> cases x.1 3 <;> decide⟩
      left_inv := fun v => by fin_cases v <;> rfl
      right_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext; ext k
        fin_cases k
        · exact hx.symm
        · cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp [h1, h2, h3]
        · cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp [h1, h2, h3]
        · cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;> simp [h1, h2, h3] }
  have hss_eq : ∀ v : Fin 8,
      |∑ k : Fin 4, y k * (if (e8 v).1 k then (-1 : ℝ) else 1)| = signedSum4 y v := by
    intro v
    rw [Fin.sum_univ_four]
    unfold signedSum4
    fin_cases v <;>
      (dsimp only [e8, Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, Fin.val_two]; congr 1;
        simp only [ite_true, ite_false]; ring)
  -- Show G4_triple y a b c equals the sorted G(y) from Theorem 1
  set lam : Fin 8 → ℝ := fun i =>
    |∑ k : Fin 4, y k * (if (e_lam i).1 k then (-1 : ℝ) else 1)|
  let σ : Fin 8 ≃ Fin 8 := e8.trans e_lam.symm
  have hlam_σ : ∀ v : Fin 8, lam (σ v) = signedSum4 y v := by
    intro v; simp only [lam, σ, Equiv.trans_apply, Equiv.apply_symm_apply]; exact hss_eq v
  let T : Finset (Fin 8) := Finset.univ.filter (fun i : Fin 8 => 5 ≤ i.1)
  have hG_eq : G4_triple y a b c =
      (1 / 8 : ℝ) *
        ((∑ i ∈ T, lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < 5),
           (max 0 (lam i - 8)) ^ 2)) :=
    G4_triple_eq_sorted_sum y a b c hab hac hbc hmin lam σ hlam_anti hlam_σ
  have hA1_eq : A_sec 1 P = ∑ k : Fin 4, m k ^ 2 := by
    rw [hA_eq 1]; exact A_secN_one_eq_sum_sq P hPH halign
  have h2' : 2 * (∑ k : Fin 4, m k * y k) - (∑ k : Fin 4, y k ^ 2) + G4_triple y a b c ≤
      A_sec 1 P + A_sec 3 P := by
    have hconst : (2 / (2 : ℝ) ^ 4) = 1 / 8 := by norm_num
    have h8 : (2 : ℝ) ^ 4 / 2 = 8 := by norm_num
    have hF1 : Finset.univ.filter (fun i : Fin 8 => min 5 (2 ^ 4 - 5) ≤ i.1) = T := by
      ext i; simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hF2 : Finset.univ.filter (fun i : Fin 8 => i.1 < min 5 (2 ^ 4 - 5)) =
        Finset.univ.filter (fun i : Fin 8 => i.1 < 5) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hG_match : (2 / (2 : ℝ) ^ 4) *
        ((∑ i ∈ Finset.univ.filter (fun i : Fin 8 => min 5 (2 ^ 4 - 5) ≤ i.1), lam i ^ 2) +
         (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < min 5 (2 ^ 4 - 5)),
            (max 0 (lam i - (2 : ℝ) ^ 4 / 2)) ^ 2)) = G4_triple y a b c := by
      rw [hG_eq, hconst, h8, hF1, hF2]
    have h2_cast : 2 * (∑ k : Fin 4, m k * y k) - (∑ k : Fin 4, y k ^ 2) +
        (2 / (2 : ℝ) ^ 4) *
          ((∑ i ∈ Finset.univ.filter (fun i : Fin 8 => min 5 (2 ^ 4 - 5) ≤ i.1), lam i ^ 2) +
           (∑ i ∈ Finset.univ.filter (fun i : Fin 8 => i.1 < min 5 (2 ^ 4 - 5)),
              (max 0 (lam i - (2 : ℝ) ^ 4 / 2)) ^ 2)) ≤ A_sec 1 P + A_sec 3 P := by
      rw [← hO_eq]
      exact h2
    rw [hG_match] at h2_cast
    exact h2_cast
  have hmul : β * (2 * (∑ k : Fin 4, m k * y k) - (∑ k : Fin 4, y k ^ 2) + G4_triple y a b c) ≤
      β * (A_sec 1 P + A_sec 3 P) :=
    mul_le_mul_of_nonneg_left h2' hβ
  have hexp_lhs : β * (2 * (∑ k : Fin 4, m k * y k) - (∑ k : Fin 4, y k ^ 2) + G4_triple y a b c) =
      2 * β * (∑ k : Fin 4, m k * y k) - β * ((∑ k : Fin 4, y k ^ 2) - G4_triple y a b c) := by ring
  have hexp_rhs : β * (A_sec 1 P + A_sec 3 P) = β * A_sec 1 P + β * A_sec 3 P := by ring
  have hexp_m : (1 + β) * (∑ k : Fin 4, m k ^ 2) =
      (∑ k : Fin 4, m k ^ 2) + β * (∑ k : Fin 4, m k ^ 2) := by ring
  have hβA1 : β * A_sec 1 P = β * (∑ k : Fin 4, m k ^ 2) := congrArg (β * ·) hA1_eq
  dsimp only [m] at hmul hexp_lhs hexp_m hA1_eq hβA1
  linarith

end IsotropicZeroErrorSchmidt.ShiftedSpinFlip
