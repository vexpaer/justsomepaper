import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import ShiftedSpinFlipThm1
import CornerCompressionThm1
import ParityCornerCore

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip
open IsotropicZeroErrorSchmidt.CornerCompression

namespace IsotropicZeroErrorSchmidt.ParityCorner

noncomputable section

private lemma bool_z0_split (a b : Bool) (c : ℝ) (h : ¬(!a && !b) = true) :
    ((c : ℂ) * (if a then (-1 : ℂ) else 1)).re =
    (if (!a && b) = true then c else 0) - (if (a && !b) = true then c else 0) -
    (if (a && b) = true then c else 0) := by
  cases a <;> cases b <;> simp_all

private lemma bool_z1_split (a b : Bool) (c : ℝ) (h : ¬(!a && !b) = true) :
    ((c : ℂ) * (if b then (-1 : ℂ) else 1)).re =
    (if (a && !b) = true then c else 0) - (if (!a && b) = true then c else 0) -
    (if (a && b) = true then c else 0) := by
  cases a <;> cases b <;> simp_all

private lemma pauli1_xy_zero_of_eq (a : Fin 4) (ha : a = 1 ∨ a = 2) (b1 b2 : Bool)
    (h : b1 ≠ !b2) : pauli1 a b1 b2 = 0 := by
  rcases ha with rfl | rfl <;> cases b1 <;> cases b2 <;> simp_all [pauli1]

private lemma flipK_disj_blk11 (k : Fin 4) (hk : k = 0 ∨ k = 1) (x : Q4)
    (ha : (if k = 0 then isBlk01 x = true else isBlk10 x = true))
    (hb : isBlk11 x = true) : False := by
  rcases hk with rfl | rfl <;>
    simp only [isBlk01, isBlk10, isBlk11] at ha hb <;>
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all

private lemma flipK_core_of_not_ab (k : Fin 4) (hk : k = 0 ∨ k = 1) (x : Q4)
    (hc : isCore x ≠ true)
    (ha : ¬(if k = 0 then isBlk01 x = true else isBlk10 x = true))
    (hb : isBlk11 x ≠ true) :
    isCore (Function.update x k !(x k)) = true := by
  rcases hk with rfl | rfl <;>
    simp only [isCore, isBlk01, isBlk10, isBlk11, Function.update_apply] at hc ha hb ⊢ <;>
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all

private lemma flipK_maps_a_to_b (k : Fin 4) (hk : k = 0 ∨ k = 1) (x : Q4)
    (hx : if k = 0 then isBlk01 x = true else isBlk10 x = true) :
    isBlk11 (Function.update x k !(x k)) = true := by
  rcases hk with rfl | rfl <;>
    simp only [isBlk01, isBlk10, isBlk11, Function.update_apply] at hx ⊢ <;>
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all

private lemma flipK_maps_b_to_a (k : Fin 4) (hk : k = 0 ∨ k = 1) (y : Q4)
    (hy : isBlk11 y = true) :
    if k = 0 then isBlk01 (Function.update y k !(y k)) = true
    else isBlk10 (Function.update y k !(y k)) = true := by
  rcases hk with rfl | rfl <;>
    simp only [isBlk01, isBlk10, isBlk11, Function.update_apply] at hy ⊢ <;>
    cases hy0 : y 0 <;> cases hy1 : y 1 <;> simp_all

private lemma flipK_xk_false_of_a (k : Fin 4) (hk : k = 0 ∨ k = 1) (x : Q4)
    (hx : if k = 0 then isBlk01 x = true else isBlk10 x = true) : x k = false := by
  rcases hk with rfl | rfl <;> simp only [isBlk01, isBlk10] at hx <;>
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all

private lemma flipK_xk_true_of_b (k : Fin 4) (hk : k = 0 ∨ k = 1) (x : Q4)
    (hx : isBlk11 x = true) : x k = true := by
  rcases hk with rfl | rfl <;> simp only [isBlk11] at hx <;>
    cases hx0 : x 0 <;> cases hx1 : x 1 <;> simp_all

private lemma corner_decomp_entry (a0 a1 b0 b1 : Bool) (hxy : Prop) [Decidable hxy] (q : ℂ) :
    q - (if hxy then if a0 = false ∧ a1 = false then (1 : ℂ) else 0 else 0) =
    ((if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then q else 0) +
     (if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then q else 0) +
     (if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then q else 0)) +
    ((if ((!a0 && !a1) && (!b0 && !b1)) = true then
        q - (if hxy then if a0 = false ∧ a1 = false then (1 : ℂ) else 0 else 0) else 0) +
     (if (!(!a0 && !a1) && !(!b0 && !b1)) = true then q else 0)) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> by_cases h : hxy <;> simp [h]

private lemma maskB_ne01_bool (a0 a1 b0 b1 : Bool) (q : ℂ)
    (h : (if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then q else 0) +
         (if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then q else 0) +
         (if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then q else 0) ≠ 0) :
    a0 ≠ b0 ∨ a1 ≠ b1 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp_all

private lemma site23_bloch_bound (mk δ x1 x2 x3 a1 a2 a3 : ℝ)
    (hmk : 0 ≤ mk) (hδ : 0 ≤ δ)
    (hX : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ δ ^ 2)
    (hA : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 ≤ δ ^ 2) :
    (-(x1 - a1)) ^ 2 + (-(x2 - a2)) ^ 2 + (mk - (x3 - a3)) ^ 2 ≤ (mk + 2 * δ) ^ 2 := by
  have hxa : (x1 - a1) ^ 2 + (x2 - a2) ^ 2 + (x3 - a3) ^ 2 ≤ (2 * δ) ^ 2 := by
    nlinarith [sq_nonneg (x1 + a1), sq_nonneg (x2 + a2), sq_nonneg (x3 + a3)]
  have h3_le : -(x3 - a3) ≤ 2 * δ := by
    nlinarith [sq_nonneg (x1 - a1), sq_nonneg (x2 - a2), sq_nonneg (x3 - a3 + 2 * δ)]
  nlinarith

private lemma site01_residual_bound (m0 m1 h δ r1 r2 r3 t0 t1 : ℝ)
    (hm_ge : m1 ≤ m0) (hδ : 0 ≤ δ)
    (hr_sum : r1 + r2 + r3 = 1) (hr3 : r3 ≤ h - δ)
    (hr12 : |r1 - r2| ≤ (m0 - m1) / 2 + δ)
    (ht0 : t0 ≤ 4 * r1 * r3) (ht1 : t1 ≤ 4 * r2 * r3) :
    t0 + (r1 - r2 - r3) ^ 2 + (t1 + (r2 - r1 - r3) ^ 2) ≤
    2 * ((m0 - m1) / 2 + δ) ^ 2 + 4 * (h - δ) := by
  have hsq_id : (r1 - r2 - r3) ^ 2 + (r2 - r1 - r3) ^ 2 + 4 * r1 * r3 + 4 * r2 * r3 =
      2 * (r1 - r2) ^ 2 + 4 * r3 - 2 * r3 ^ 2 := by nlinarith
  have hab_sq : (r1 - r2) ^ 2 ≤ ((m0 - m1) / 2 + δ) ^ 2 :=
    sq_le_sq.mpr (by rwa [abs_of_nonneg (by linarith : 0 ≤ (m0 - m1) / 2 + δ)])
  nlinarith [sq_nonneg r3]

private lemma convex_quad_delta_bound (m0 m1 m2 m3 h δ : ℝ)
    (hh : h = (8 - (m0 + m1)) / 2) (hδ_nn : 0 ≤ δ) (hδ_le : δ ≤ h) :
    2 * ((m0 - m1) / 2 + δ) ^ 2 + 4 * (h - δ) + (m2 + 2 * δ) ^ 2 + (m3 + 2 * δ) ^ 2 ≤
    max ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2)
        (2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2) := by
  set f0 : ℝ := (m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2
  set fh : ℝ := 2 * (4 - m1) ^ 2 + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2
  set B1 : ℝ := max f0 fh
  have hh_nn : 0 ≤ h := by linarith
  have hfh_eq : fh = 2 * ((m0 - m1) / 2 + h) ^ 2 + 4 * (h - h) +
      (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2 := by
    dsimp only [fh]; rw [hh]; ring
  have hconv : h * (2 * ((m0 - m1) / 2 + δ) ^ 2 + 4 * (h - δ) +
      (m2 + 2 * δ) ^ 2 + (m3 + 2 * δ) ^ 2) ≤ (h - δ) * f0 + δ * fh := by
    rw [hfh_eq]; dsimp only [f0]
    have hid : (h - δ) * ((m0 - m1) ^ 2 / 2 + 4 * h + m2 ^ 2 + m3 ^ 2) +
        δ * (2 * ((m0 - m1) / 2 + h) ^ 2 + 4 * (h - h) + (m2 + 2 * h) ^ 2 + (m3 + 2 * h) ^ 2) -
        h * (2 * ((m0 - m1) / 2 + δ) ^ 2 + 4 * (h - δ) + (m2 + 2 * δ) ^ 2 + (m3 + 2 * δ) ^ 2) =
        10 * h * δ * (h - δ) := by ring
    nlinarith [mul_nonneg (mul_nonneg hh_nn hδ_nn) (by linarith : 0 ≤ h - δ)]
  by_cases hh0 : h = 0
  · have hδ0 : δ = 0 := by linarith
    rw [hδ0, hh0]; apply le_max_of_le_left; dsimp only [f0]; rw [hh0]; linarith
  · have hhpos : 0 < h := lt_of_le_of_ne hh_nn (Ne.symm hh0)
    have hf0B : f0 ≤ B1 := le_max_left _ _
    have hfhB : fh ≤ B1 := le_max_right _ _
    have h1 : (h - δ) * f0 + δ * fh ≤ h * B1 := by nlinarith
    nlinarith

private lemma bool_qdiff_term (a b : Bool) (c : ℝ) :
    (if (!a && b) = true then 2 * c else if (a && !b) = true then -2 * c else 0) =
    2 * (if (!a && b) = true then c else 0) - 2 * (if (a && !b) = true then c else 0) := by
  cases a <;> cases b <;> simp <;> ring

private lemma bool_xtr_term (a b : Bool) (z : ℂ) :
    (if (!(!a && !b)) = true then z else 0).re =
    (if (!a && b) = true then z.re else 0) + (if (a && !b) = true then z.re else 0) +
    (if (a && b) = true then z.re else 0) := by
  cases a <;> cases b <;> simp

set_option maxHeartbeats 1200000 in
/-- **Section 2 (Intrinsic residual one-body bound `A₁(R) ≤ B₁`)**:
Bounds the one-body Pauli energy of the rank-one residual projector `R = v v*` inside `P`
by `B₁ = max((m₀ - m₁)²/2 + 4h + m₂² + m₃², 2(4 - m₁)² + (m₂ + 2h)² + (m₃ + 2h)²)`. -/
theorem residual_one_body_B1_bound (P : M4) (v : Q4 → ℂ)
    (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (hm_ge : ((P * pauliSiteN 4 0 3).trace).re ≥ ((P * pauliSiteN 4 1 3).trace).re)
    (hm2_nn : 0 ≤ ((P * pauliSiteN 4 2 3).trace).re)
    (hm3_nn : 0 ≤ ((P * pauliSiteN 4 3 3).trace).re)
    (hv_unit : ∑ x : Q4, ‖v x‖ ^ 2 = 1)
    (hv_core : ∀ x : Q4, isCore x = true → v x = 0)
    (hQH : (P - ((fun x y => v x * star (v y)) : M4))ᴴ = P - ((fun x y => v x * star (v y)) : M4))
    (hQ2 : (P - ((fun x y => v x * star (v y)) : M4)) * (P - ((fun x y => v x * star (v y)) : M4)) =
           P - ((fun x y => v x * star (v y)) : M4)) :
    let m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
    let h : ℝ := (8 - (m 0 + m 1)) / 2
    let R : M4 := fun x y => v x * star (v y)
    let B1 : ℝ := max ((m 0 - m 1) ^ 2 / 2 + 4 * h + m 2 ^ 2 + m 3 ^ 2)
                      (2 * (4 - m 1) ^ 2 + (m 2 + 2 * h) ^ 2 + (m 3 + 2 * h) ^ 2)
    A_sec 1 R ≤ B1 := by
  dsimp only
  set m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  set s : ℝ := m 0 + m 1
  set h : ℝ := (8 - s) / 2
  let R : M4 := fun x y => v x * star (v y)
  let Q : M4 := P - R
  set B1 : ℝ := max ((m 0 - m 1) ^ 2 / 2 + 4 * h + m 2 ^ 2 + m 3 ^ 2)
                    (2 * (4 - m 1) ^ 2 + (m 2 + 2 * h) ^ 2 + (m 3 + 2 * h) ^ 2)
  have hc0 := cornerP0_properties
  have hR := pure_state_complementary_purity v hv_unit
  have hRH : Rᴴ = R := hR.1
  have hRtr : R.trace = 1 := hR.2.2.1
  have hQtr : Q.trace = 4 := by rw [Matrix.trace_sub, hPtr, hRtr]; norm_num
  have hP0R : cornerP0 * R = 0 := by
    ext x y; rw [Matrix.mul_apply]; simp only [cornerP0, Matrix.diagonal_apply, R, Matrix.zero_apply]
    rw [Finset.sum_eq_single x]
    · split_ifs with hx
      · have hxc : isCore x = true := by simp [isCore, hx.1, hx.2]
        simp [hv_core x hxc]
      · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hQP0_tr : (Q * cornerP0).trace = (P * cornerP0).trace := by
    rw [show Q * cornerP0 = P * cornerP0 - R * cornerP0 by simp [Q, sub_mul],
      Matrix.trace_sub, Matrix.trace_mul_comm R cornerP0, hP0R, Matrix.trace_zero, sub_zero]
  set δ : ℝ := 4 - ((P * cornerP0).trace).re
  set pm : ℝ := ((P * cornerPmm).trace).re
  have hpm_eq : pm = h - δ := by
    have hdiff : ((P * cornerP0).trace).re - ((P * cornerPmm).trace).re = (m 0 + m 1) / 2 := by
      have hsub : (4 : ℂ) • (cornerP0 - cornerPmm) = 2 • (pauliSiteN 4 0 3 + pauliSiteN 4 1 3) := by
        ext x y; simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, cornerP0, cornerPmm,
          Matrix.diagonal_apply, smul_eq_mul]
        by_cases hxy : x = y
        · subst hxy; simp only [↓reduceIte]
          have h0 : pauliSiteN 4 0 3 x x = if x 0 then -1 else 1 := by
            unfold pauliSiteN pauliN; rw [Fin.prod_univ_four]; simp [pauli1]; cases x 0 <;> simp
          have h1 : pauliSiteN 4 1 3 x x = if x 1 then -1 else 1 := by
            unfold pauliSiteN pauliN; rw [Fin.prod_univ_four]; simp [pauli1]; cases x 1 <;> simp
          rw [h0, h1]; cases x 0 <;> cases x 1 <;> norm_num
        · simp only [hxy, ↓reduceIte, sub_self, mul_zero]
          have hz : ∀ k : Fin 4, pauliSiteN 4 k 3 x y = 0 := by
            intro k; unfold pauliSiteN pauliN
            have hex : ∃ j : Fin 4, x j ≠ y j := by by_contra hall; push Not at hall; exact hxy (funext hall)
            rcases hex with ⟨j, hj⟩
            refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
            by_cases hjk : j = k
            · subst hjk; simp [Function.update_self]; cases hx : x j <;> cases hy : y j <;> simp_all [pauli1]
            · simp [Function.update_of_ne hjk]; cases hx : x j <;> cases hy : y j <;> simp_all [pauli1]
          rw [hz 0, hz 1]; ring
      have htr : (4 : ℂ) * ((P * cornerP0).trace - (P * cornerPmm).trace) =
          2 * ((P * pauliSiteN 4 0 3).trace + (P * pauliSiteN 4 1 3).trace) := by
        rw [← Matrix.trace_sub, ← mul_sub, ← Matrix.trace_smul, ← Matrix.mul_smul, hsub,
          Matrix.mul_smul, Matrix.trace_smul, mul_add, Matrix.trace_add]
        simp [smul_eq_mul]
      have hre := congrArg Complex.re htr
      simp only [Complex.mul_re, Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero] at hre
      linarith
    linarith
  have hQ_diag_nn : ∀ x : Q4, 0 ≤ (Q x x).re ∧ (Q x x).im = 0 := by
    intro x
    have h := congr_fun (congr_fun hQ2 x) x
    simp only [Matrix.mul_apply] at h
    have hsum : ∑ y : Q4, Q x y * Q y x = ∑ y : Q4, ((‖Q x y‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      have hxy : Q y x = star (Q x y) := by
        have := congr_fun (congr_fun hQH x) y; simpa [Matrix.conjTranspose_apply] using this.symm
      rw [hxy, mul_comm, Complex.star_def, Complex.conj_mul']
    rw [hsum, ← Complex.ofReal_sum] at h
    constructor
    · rw [← h, Complex.ofReal_re]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rw [← h, Complex.ofReal_im]
  set q00 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isCore x = true), (Q x x).re
  set q11 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk01 x = true), (Q x x).re
  set q22 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk10 x = true), (Q x x).re
  set q33 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true), (Q x x).re
  have hq00_eq : q00 = 4 - δ := by
    have htr : ((Q * cornerP0).trace).re = q00 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerP0, Matrix.diagonal_apply,
        Complex.re_sum, q00]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · by_cases hx : x 0 = false ∧ x 1 = false
        · have hxc : isCore x = true := by simp [isCore, hx.1, hx.2]
          simp [hx, hxc]
        · have hxc : isCore x = false := by
            simp only [isCore, Bool.and_eq_false_iff, Bool.not_eq_false']
            by_cases h0 : x 0 = true
            · exact Or.inl h0
            · right; simp only [Bool.not_eq_true] at h0
              cases h1 : x 1 with
              | false => exact absurd ⟨h0, h1⟩ hx
              | true => rfl
          simp [hx, hxc]
      · intro y _ hy; rw [if_neg hy, mul_zero, Complex.zero_re]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [← htr, hQP0_tr]; linarith
  have hq_sum : q00 + q11 + q22 + q33 = 4 := by
    have htr : (Q.trace).re = 4 := by rw [hQtr]; norm_num
    rw [← htr, Matrix.trace, Complex.re_sum]
    simp only [Matrix.diag_apply, q00, q11, q22, q33, Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [isCore, isBlk01, isBlk10, isBlk11, h0, h1]
  have hq_ext_sum : q11 + q22 + q33 = δ := by linarith [hq00_eq, hq_sum]
  have hq11_nn : 0 ≤ q11 := Finset.sum_nonneg fun x _ => (hQ_diag_nn x).1
  have hq22_nn : 0 ≤ q22 := Finset.sum_nonneg fun x _ => (hQ_diag_nn x).1
  have hq33_nn : 0 ≤ q33 := Finset.sum_nonneg fun x _ => (hQ_diag_nn x).1
  have hδ_nn : 0 ≤ δ := by linarith
  set r1 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk01 x = true), ‖v x‖ ^ 2
  set r2 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk10 x = true), ‖v x‖ ^ 2
  set r3 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true), ‖v x‖ ^ 2
  have hr_sum : r1 + r2 + r3 = 1 := by
    rw [← hv_unit]
    simp only [r1, r2, r3, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    cases h0 : x 0 <;> cases h1 : x 1 <;> simp [isBlk01, isBlk10, isBlk11, h0, h1]
    have hxc : isCore x = true := by simp [isCore, h0, h1]
    simp [hv_core x hxc]
  have hpm_decomp : pm = q33 + r3 := by
    have h1 : pm = ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true), (P x x).re := by
      simp only [pm, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerPmm, Matrix.diagonal_apply,
        Complex.re_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · cases h0 : x 0 <;> cases h1 : x 1 <;> simp [isBlk11, h0, h1]
      · intro y _ hy; rw [if_neg hy, mul_zero, Complex.zero_re]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    rw [h1]; simp only [q33, r3, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hPeq : P x x = Q x x + R x x := by simp [Q]
    rw [hPeq, Complex.add_re]
    have hRxx : (R x x).re = ‖v x‖ ^ 2 := by
      simp only [R, Complex.star_def, Complex.mul_conj']
    rw [hRxx]
  have hr3_le_pm : r3 ≤ pm := by linarith
  have hpm_nn : 0 ≤ pm := by linarith [Finset.sum_nonneg fun (x : Q4) (_ : x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true)) => sq_nonneg ‖v x‖]
  have hh_nn : 0 ≤ h := by linarith [hpm_eq, hpm_nn, hδ_nn]
  -- Split `A_sec 1 R` by site `k ∈ Fin 4`
  have hA1_split : A_sec 1 R =
      ∑ k : Fin 4, ((((R * pauliSiteN 4 k 1).trace).re) ^ 2 +
                    (((R * pauliSiteN 4 k 2).trace).re) ^ 2 +
                    (((R * pauliSiteN 4 k 3).trace).re) ^ 2) := by
    have hre_norm : ∀ k : Fin 4, ∀ a : Fin 4,
        ‖(pauli4 (Function.update (fun _ => 0) k a) * R).trace‖ ^ 2 =
        (((R * pauliSiteN 4 k a).trace).re) ^ 2 := by
      intro k a
      rw [show pauli4 (Function.update (fun _ => 0) k a) = pauliSiteN 4 k a from rfl,
        Matrix.trace_mul_comm]
      have hH : (R * pauliSiteN 4 k a).trace = star ((R * pauliSiteN 4 k a).trace) := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliSiteN, pauliN_herm,
          hRH, Matrix.trace_mul_comm]
      have him : ((R * pauliSiteN 4 k a).trace).im = 0 := by
        have := congrArg Complex.im hH; simp at this; linarith
      rw [Complex.sq_norm, Complex.normSq_apply, him]; ring
    unfold A_sec
    let f : Fin 4 × Fin 3 → W4 := fun p => Function.update (fun _ => 0) p.1 ⟨p.2.1 + 1, by omega⟩
    have hbij : Finset.univ.filter (fun w : W4 => pauliWeight w = 1) = Finset.univ.image f := by
      ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · intro hw
        rcases Finset.card_eq_one.mp hw with ⟨k, hk⟩
        have hk_ne : w k ≠ 0 := by
          have : k ∈ Finset.univ.filter (fun j : Fin 4 => w j ≠ 0) := by rw [hk]; simp
          exact (Finset.mem_filter.mp this).2
        have hlt : (w k).1 - 1 < 3 := by
          have h1 := (w k).2
          have h2 : (w k).1 ≠ 0 := fun h => hk_ne (Fin.ext h)
          omega
        refine ⟨(k, ⟨(w k).1 - 1, hlt⟩), ?_⟩
        ext j; by_cases hjk : j = k
        · subst hjk; simp only [f, Function.update_self]; apply Fin.ext
          have h2 : (w j).1 ≠ 0 := fun h => hk_ne (Fin.ext h)
          dsimp; omega
        · simp only [f, Function.update_of_ne hjk]
          by_contra h0
          have : j ∈ Finset.univ.filter (fun i : Fin 4 => w i ≠ 0) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ j, Ne.symm h0⟩
          rw [hk, Finset.mem_singleton] at this; exact hjk this
      · rintro ⟨⟨k, a⟩, rfl⟩
        unfold pauliWeight
        have hfilt : Finset.univ.filter (fun j : Fin 4 => f (k, a) j ≠ 0) = {k} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, f]
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self, iff_true]; intro h
            have := congrArg Fin.val h; dsimp at this; omega
          · simp [hjk]
        rw [hfilt]; simp
    have hinj : Function.Injective f := by
      intro ⟨k1, a1⟩ ⟨k2, a2⟩ h
      by_cases hk : k1 = k2
      · subst hk
        have h1 := congrFun h k1
        simp only [f, Function.update_self] at h1
        have h2 := congrArg Fin.val h1; dsimp at h2
        exact Prod.ext rfl (Fin.ext (by omega))
      · have h1 := congrFun h k1
        simp only [f, Function.update_self, Function.update_of_ne hk] at h1
        have h2 := congrArg Fin.val h1; dsimp at h2; omega
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fin.sum_univ_three]
    simp only [f]
    rw [hre_norm k 1, hre_norm k 2, hre_norm k 3]
  -- Sites 0 and 1: `Z_0(R) = r1 - r2 - r3`, `Z_1(R) = r2 - r1 - r3`,
  -- `X_0(R)^2 + Y_0(R)^2 ≤ 4 r1 r3`, `X_1(R)^2 + Y_1(R)^2 ≤ 4 r2 r3`
  have hZ0R : ((R * pauliSiteN 4 0 3).trace).re = r1 - r2 - r3 := by
    have htr : (R * pauliSiteN 4 0 3).trace =
        ∑ x : Q4, R x x * (if x 0 then (-1 : ℂ) else 1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · congr 1
        unfold pauliSiteN pauliN
        rw [Fin.prod_univ_four]; simp [pauli1]; cases x 0 <;> simp
      · intro y _ hy
        have hz : pauliSiteN 4 0 3 y x = 0 := by
          have hex : ∃ j : Fin 4, y j ≠ x j := by
            by_contra hall; push Not at hall; exact hy (funext hall)
          rcases hex with ⟨j, hj⟩
          exact pauli4_zero_of_site _ y x j (by
            by_cases hj0 : j = 0
            · subst hj0; simp only [Function.update_self]
              exact pauli1_eq_zero_of_ne_iz 3 (y 0) (x 0) hj (Or.inr rfl)
            · simp only [Function.update_of_ne hj0]
              exact pauli1_eq_zero_of_ne_iz 0 (y j) (x j) hj (Or.inl rfl))
        rw [hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [htr, Complex.re_sum]
    dsimp only [r1, r2, r3]; simp only [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hvv : R x x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [R]; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hvv]
    by_cases hc : isCore x = true
    · have hv0 := hv_core x hc
      simp only [isCore, isBlk01, isBlk10, isBlk11, Bool.and_eq_true, Bool.not_eq_true'] at hc ⊢
      simp [hc.1, hc.2, hv0]
    · simp only [isCore, isBlk01, isBlk10, isBlk11] at hc ⊢
      exact bool_z0_split (x 0) (x 1) (‖v x‖ ^ 2) hc
  have hZ1R : ((R * pauliSiteN 4 1 3).trace).re = r2 - r1 - r3 := by
    have htr : (R * pauliSiteN 4 1 3).trace =
        ∑ x : Q4, R x x * (if x 1 then (-1 : ℂ) else 1) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · congr 1; unfold pauliSiteN pauliN
        rw [Fin.prod_univ_four]; simp [pauli1]; cases x 1 <;> simp
      · intro y _ hy
        have hz : pauliSiteN 4 1 3 y x = 0 := by
          have hex : ∃ j : Fin 4, y j ≠ x j := by
            by_contra hall; push Not at hall; exact hy (funext hall)
          rcases hex with ⟨j, hj⟩
          exact pauli4_zero_of_site _ y x j (by
            by_cases hj1 : j = 1
            · subst hj1; simp only [Function.update_self]
              exact pauli1_eq_zero_of_ne_iz 3 (y 1) (x 1) hj (Or.inr rfl)
            · simp only [Function.update_of_ne hj1]
              exact pauli1_eq_zero_of_ne_iz 0 (y j) (x j) hj (Or.inl rfl))
        rw [hz, mul_zero]
      · intro h; exact absurd (Finset.mem_univ x) h
    rw [htr, Complex.re_sum]
    dsimp only [r1, r2, r3]; simp only [Finset.sum_filter]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have hvv : R x x = ((‖v x‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [R]; rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hvv]
    by_cases hc : isCore x = true
    · have hv0 := hv_core x hc
      simp only [isCore, isBlk01, isBlk10, isBlk11, Bool.and_eq_true, Bool.not_eq_true'] at hc ⊢
      simp [hc.1, hc.2, hv0]
    · simp only [isCore, isBlk01, isBlk10, isBlk11] at hc ⊢
      exact bool_z1_split (x 0) (x 1) (‖v x‖ ^ 2) hc
  -- Transverse norm on site `k ∈ {0, 1}` of `R`: `X_k(R)^2 + Y_k(R)^2 ≤ 4 * (r1 or r2) * r3`
  have htrans_R : ∀ k : Fin 4, k = 0 ∨ k = 1 →
      (((R * pauliSiteN 4 k 1).trace).re) ^ 2 + (((R * pauliSiteN 4 k 2).trace).re) ^ 2 ≤
      4 * (if k = 0 then r1 else r2) * r3 := by
    intro k hk
    let flipK : Q4 → Q4 := fun x => Function.update x k !(x k)
    have hXY : ∀ x : Q4,
        (∑ y : Q4, R x y * pauliSiteN 4 k 1 y x) = R x (flipK x) ∧
        (∑ y : Q4, R x y * pauliSiteN 4 k 2 y x) =
          (if x k then -Complex.I else Complex.I) * R x (flipK x) := by
      intro x
      have h1 : ∀ y : Q4, y ≠ flipK x → pauliSiteN 4 k 1 y x = 0 ∧ pauliSiteN 4 k 2 y x = 0 := by
        intro y hy
        have hex : ∃ j : Fin 4, y j ≠ flipK x j := by
          by_contra hall; push Not at hall; exact hy (funext hall)
        rcases hex with ⟨j, hj⟩
        constructor
        · refine pauli4_zero_of_site _ y x j ?_
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self, flipK] at hj ⊢
            exact pauli1_xy_zero_of_eq 1 (Or.inl rfl) (y j) (x j) hj
          · simp only [Function.update_of_ne hjk, flipK] at hj ⊢
            exact pauli1_eq_zero_of_ne_iz 0 (y j) (x j) hj (Or.inl rfl)
        · refine pauli4_zero_of_site _ y x j ?_
          by_cases hjk : j = k
          · subst hjk; simp only [Function.update_self, flipK] at hj ⊢
            exact pauli1_xy_zero_of_eq 2 (Or.inr rfl) (y j) (x j) hj
          · simp only [Function.update_of_ne hjk, flipK] at hj ⊢
            exact pauli1_eq_zero_of_ne_iz 0 (y j) (x j) hj (Or.inl rfl)
      constructor
      · rw [Finset.sum_eq_single (flipK x)]
        · have hp : pauliSiteN 4 k 1 (flipK x) x = 1 := by
            unfold pauliSiteN pauliN
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
            have hrest : ∏ j ∈ Finset.univ.erase k,
                pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 1 j) (flipK x j) (x j) = 1 :=
              Finset.prod_eq_one fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                simp [flipK, Function.update_of_ne (Finset.ne_of_mem_erase hj), pauli1]
            rw [hrest, mul_one]; simp only [flipK, Function.update_self]; cases x k <;> simp [pauli1]
          rw [hp, mul_one]
        · intro y _ hy; rw [(h1 y hy).1, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_single (flipK x)]
        · have hp : pauliSiteN 4 k 2 (flipK x) x = if x k then -Complex.I else Complex.I := by
            unfold pauliSiteN pauliN
            rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
            have hrest : ∏ j ∈ Finset.univ.erase k,
                pauli1 (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 2 j) (flipK x j) (x j) = 1 :=
              Finset.prod_eq_one fun j hj => by
                rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                simp [flipK, Function.update_of_ne (Finset.ne_of_mem_erase hj), pauli1]
            rw [hrest, mul_one]; simp only [flipK, Function.update_self]; cases x k <;> simp [pauli1]
          rw [hp, mul_comm]
        · intro y _ hy; rw [(h1 y hy).2, mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
    let S_a : Finset Q4 := Finset.univ.filter (fun x : Q4 => if k = 0 then isBlk01 x = true else isBlk10 x = true)
    set zc : ℂ := ∑ x ∈ S_a, R x (flipK x)
    have htrX : ((R * pauliSiteN 4 k 1).trace).re = 2 * zc.re := by
      have h1 : (R * pauliSiteN 4 k 1).trace = ∑ x : Q4, R x (flipK x) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ => (hXY x).1
      rw [h1, Complex.re_sum]
      have h2 : ∑ x : Q4, (R x (flipK x)).re =
          (∑ x ∈ S_a, (R x (flipK x)).re) + (∑ x ∈ S_a, (R (flipK x) x).re) := by
        let S_b := Finset.univ.filter (fun x : Q4 => isBlk11 x = true)
        have hdisj : Disjoint S_a S_b := by
          rw [Finset.disjoint_left]; intro x ha hb
          simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          exact flipK_disj_blk11 k hk x ha hb
        have hrest0 : ∀ x : Q4, x ∉ S_a ∪ S_b → R x (flipK x) = 0 := by
          intro x hx
          simp only [Finset.mem_union, S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and,
            not_or] at hx
          dsimp only [R]
          by_cases hc : isCore x = true
          · rw [hv_core x hc, zero_mul]
          · have hfc : isCore (flipK x) = true := flipK_core_of_not_ab k hk x hc hx.1 hx.2
            rw [hv_core (flipK x) hfc, star_zero, mul_zero]
        have hsum_ab : ∑ x : Q4, (R x (flipK x)).re =
            ∑ x ∈ S_a ∪ S_b, (R x (flipK x)).re := by
          symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          rw [hrest0 x hx]; simp
        rw [hsum_ab, Finset.sum_union hdisj]; congr 1
        refine Finset.sum_bij (fun x _ => flipK x) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact flipK_maps_b_to_a k hk x hx
        · intro x1 _ x2 _ h
          ext j; have := congrFun h j
          by_cases hjk : j = k
          · subst hjk; simp only [flipK, Function.update_self, Bool.not_inj_iff] at this; exact this
          · simpa [flipK, Function.update_of_ne hjk] using this
        · intro y hy
          refine ⟨flipK y, ?_, ?_⟩
          · simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact flipK_maps_a_to_b k hk y hy
          · ext j; by_cases hjk : j = k
            · subst hjk; simp [flipK]
            · simp [flipK, Function.update_of_ne hjk]
        · intro x _
          have hff : flipK (flipK x) = x := by
            ext j; by_cases hjk : j = k
            · subst hjk; simp [flipK]
            · simp [flipK, Function.update_of_ne hjk]
          rw [hff]
      have hconj : ∀ x : Q4, (R (flipK x) x).re = (R x (flipK x)).re := by
        intro x
        have h := congr_fun (congr_fun hRH x) (flipK x)
        rw [Matrix.conjTranspose_apply] at h; rw [← h]; simp
      rw [h2]; simp_rw [hconj]; dsimp only [zc]; rw [Complex.re_sum]; ring
    have htrY : ((R * pauliSiteN 4 k 2).trace).re = -2 * zc.im := by
      have h1 : (R * pauliSiteN 4 k 2).trace =
          ∑ x : Q4, (if x k then -Complex.I else Complex.I) * R x (flipK x) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun x _ => (hXY x).2
      rw [h1, Complex.re_sum]
      let S_b := Finset.univ.filter (fun x : Q4 => isBlk11 x = true)
      have hdisj : Disjoint S_a S_b := by
        rw [Finset.disjoint_left]; intro x ha hb
        simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact flipK_disj_blk11 k hk x ha hb
      have hrest0 : ∀ x : Q4, x ∉ S_a ∪ S_b → R x (flipK x) = 0 := by
        intro x hx
        simp only [Finset.mem_union, S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hx
        dsimp only [R]
        by_cases hc : isCore x = true
        · rw [hv_core x hc, zero_mul]
        · have hfc : isCore (flipK x) = true := flipK_core_of_not_ab k hk x hc hx.1 hx.2
          rw [hv_core (flipK x) hfc, star_zero, mul_zero]
      have hsum_ab : ∑ x : Q4, ((if x k then -Complex.I else Complex.I) * R x (flipK x)).re =
          ∑ x ∈ S_a ∪ S_b, ((if x k then -Complex.I else Complex.I) * R x (flipK x)).re := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
        rw [hrest0 x hx]; simp
      rw [hsum_ab, Finset.sum_union hdisj]
      have hSa : ∑ x ∈ S_a, ((if x k then -Complex.I else Complex.I) * R x (flipK x)).re =
          ∑ x ∈ S_a, -(R x (flipK x)).im := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxk : x k = false := by
          simp only [S_a, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          exact flipK_xk_false_of_a k hk x hx
        simp [hxk]
      have hSb : ∑ x ∈ S_b, ((if x k then -Complex.I else Complex.I) * R x (flipK x)).re =
          ∑ x ∈ S_a, -(R x (flipK x)).im := by
        refine Finset.sum_bij (fun x _ => flipK x) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact flipK_maps_b_to_a k hk x hx
        · intro x1 _ x2 _ h
          ext j; have := congrFun h j
          by_cases hjk : j = k
          · subst hjk; simp only [flipK, Function.update_self, Bool.not_inj_iff] at this; exact this
          · simpa [flipK, Function.update_of_ne hjk] using this
        · intro y hy
          refine ⟨flipK y, ?_, ?_⟩
          · simp only [S_a, S_b, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact flipK_maps_a_to_b k hk y hy
          · ext j; by_cases hjk : j = k
            · subst hjk; simp [flipK]
            · simp [flipK, Function.update_of_ne hjk]
        · intro x hx
          have hxk : x k = true := by
            simp only [S_b, Finset.mem_filter, Finset.mem_univ, true_and] at hx
            exact flipK_xk_true_of_b k hk x hx
          have hff : flipK (flipK x) = x := by
            ext j; by_cases hjk : j = k
            · subst hjk; simp [flipK]
            · simp [flipK, Function.update_of_ne hjk]
          have hconj := congr_fun (congr_fun hRH (flipK x)) x
          rw [Matrix.conjTranspose_apply] at hconj
          rw [hff, hxk]; simp only [↓reduceIte, neg_mul, Complex.neg_re, Complex.I_mul_re, neg_neg]
          have him := congrArg Complex.im hconj
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
      rw [hSa, hSb, Finset.sum_neg_distrib]; dsimp only [zc]; rw [Complex.im_sum]; ring
    rw [htrX, htrY]
    have hnorm_zc : (2 * zc.re) ^ 2 + (-2 * zc.im) ^ 2 = 4 * ‖zc‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnorm_zc]
    have hzc_le : ‖zc‖ ^ 2 ≤ (if k = 0 then r1 else r2) * r3 := by
      have h1 : ‖zc‖ ≤ ∑ x ∈ S_a, ‖v x‖ * ‖v (flipK x)‖ := by
        dsimp only [zc, R]
        calc ‖∑ x ∈ S_a, v x * star (v (flipK x))‖
            ≤ ∑ x ∈ S_a, ‖v x * star (v (flipK x))‖ := norm_sum_le _ _
          _ = ∑ x ∈ S_a, ‖v x‖ * ‖v (flipK x)‖ :=
              Finset.sum_congr rfl fun x _ => by rw [norm_mul, norm_star]
      have h2 := Finset.sum_mul_sq_le_sq_mul_sq S_a (fun x => ‖v x‖) (fun x => ‖v (flipK x)‖)
      have hA_eq : ∑ x ∈ S_a, ‖v x‖ ^ 2 = if k = 0 then r1 else r2 := by
        rcases hk with rfl | rfl <;> simp [S_a, r1, r2]
      have hB_eq : ∑ x ∈ S_a, ‖v (flipK x)‖ ^ 2 = r3 := by
        dsimp only [r3]
        refine Finset.sum_bij (fun x _ => flipK x) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [S_a, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact flipK_maps_a_to_b k hk x hx
        · intro x1 _ x2 _ h
          ext j; have := congrFun h j
          by_cases hjk : j = k
          · subst hjk; simp only [flipK, Function.update_self, Bool.not_inj_iff] at this; exact this
          · simpa [flipK, Function.update_of_ne hjk] using this
        · intro y hy
          refine ⟨flipK y, ?_, ?_⟩
          · simp only [S_a, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
            exact flipK_maps_b_to_a k hk y hy
          · ext j; by_cases hjk : j = k
            · subst hjk; simp [flipK]
            · simp [flipK, Function.update_of_ne hjk]
        · intro _ _; rfl
      rw [hA_eq, hB_eq] at h2
      have hsq := mul_self_le_mul_self (norm_nonneg _) h1
      rw [← sq, ← sq] at hsq
      exact le_trans hsq h2
    linarith
  -- Bound `|r1 - r2| ≤ (m 0 - m 1) / 2 + δ`
  have hr12_bound : |r1 - r2| ≤ (m 0 - m 1) / 2 + δ := by
    have hdiff : m 0 - m 1 = 2 * (q11 - q22) + 2 * (r1 - r2) := by
      have hP_eq : P = Q + R := by dsimp only [Q]; abel
      have hC : (P * pauliSiteN 4 0 3).trace - (P * pauliSiteN 4 1 3).trace =
          (Q * (pauliSiteN 4 0 3 - pauliSiteN 4 1 3)).trace +
          (R * (pauliSiteN 4 0 3 - pauliSiteN 4 1 3)).trace := by
        rw [← Matrix.trace_sub, ← mul_sub, hP_eq, add_mul, Matrix.trace_add]
      have hre := congrArg Complex.re hC
      simp only [Complex.sub_re, Complex.add_re] at hre
      have hQdiff : ((Q * (pauliSiteN 4 0 3 - pauliSiteN 4 1 3)).trace).re = 2 * (q11 - q22) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
        have h1 : ∀ x : Q4, (∑ y : Q4, Q x y * (pauliSiteN 4 0 3 - pauliSiteN 4 1 3) y x).re =
            if isBlk01 x = true then 2 * (Q x x).re else if isBlk10 x = true then -2 * (Q x x).re else 0 := by
          intro x
          rw [Finset.sum_eq_single x]
          · rw [Z0_sub_Z1_apply]; simp only [↓reduceIte]
            split_ifs <;> simp [Complex.mul_re] <;> ring
          · intro y _ hy; rw [Z0_sub_Z1_apply]; simp [hy]
          · intro h; exact absurd (Finset.mem_univ x) h
        simp_rw [h1]
        dsimp only [q11, q22]; simp only [Finset.sum_filter, Finset.mul_sum]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [isBlk01, isBlk10]
        exact bool_qdiff_term (x 0) (x 1) (Q x x).re
      have hRdiff : ((R * (pauliSiteN 4 0 3 - pauliSiteN 4 1 3)).trace).re = 2 * (r1 - r2) := by
        rw [mul_sub, Matrix.trace_sub, Complex.sub_re, hZ0R, hZ1R]; ring
      dsimp only [m]; linarith [hre, hQdiff, hRdiff]
    have hq12_abs : |q11 - q22| ≤ δ := by
      rw [abs_le]; constructor <;> linarith [hq_ext_sum, hq11_nn, hq22_nn, hq33_nn]
    rw [abs_le] at hq12_abs ⊢
    constructor <;> linarith [hdiff, hq12_abs.1, hq12_abs.2, hm_ge]
  let B01 : M4 := maskMat (fun x y => (isCore x && isBlk01 y) || (isBlk01 x && isCore y)) Q
  let B02 : M4 := maskMat (fun x y => (isCore x && isBlk10 y) || (isBlk10 x && isCore y)) Q
  let B03 : M4 := maskMat (fun x y => (isCore x && isBlk11 y) || (isBlk11 x && isCore y)) Q
  let B : M4 := B01 + B02 + B03
  let T00 : M4 := maskMat (fun x y => isCore x && isCore y) (Q - cornerP0)
  let Xmat : M4 := maskMat (fun x y => !isCore x && !isCore y) Q
  let T : M4 := T00 + Xmat
  have hQP0_eq : Q - cornerP0 = B + T := by
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, B, B01, B02, B03, T, T00, Xmat, maskMat,
      cornerP0, Matrix.diagonal_apply, isCore, isBlk01, isBlk10, isBlk11]
    exact corner_decomp_entry (x 0) (x 1) (y 0) (y 1) (x = y) (Q x y)
  -- Sites 2 and 3: `‖r_k(R)‖ ≤ m k + 2 δ` via `psd_bloch_norm_le_trace` on `Xmat` and `Amat`
  have hsite23_R : ∀ k : Fin 4, k = 2 ∨ k = 3 →
      (((R * pauliSiteN 4 k 1).trace).re) ^ 2 +
      (((R * pauliSiteN 4 k 2).trace).re) ^ 2 +
      (((R * pauliSiteN 4 k 3).trace).re) ^ 2 ≤ (m k + 2 * δ) ^ 2 := by
    intro k hk
    let GA : M4 := (1 - Q) * cornerP0
    let GX : M4 := Q * (1 - cornerP0)
    have hA_psd : -T00 = GAᴴ * GA := by
      dsimp only [T00, GA]
      have h1mQ2 : (1 - Q) * (1 - Q) = 1 - Q := by
        calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
          _ = 1 - Q := by rw [hQ2]; abel
      rw [Matrix.conjTranspose_mul, hc0.1, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH]
      have h1 : cornerP0 * (1 - Q) * ((1 - Q) * cornerP0) = cornerP0 * (1 - Q) * cornerP0 := by
        calc cornerP0 * (1 - Q) * ((1 - Q) * cornerP0)
            = cornerP0 * ((1 - Q) * (1 - Q)) * cornerP0 := by simp [Matrix.mul_assoc]
          _ = cornerP0 * (1 - Q) * cornerP0 := by rw [h1mQ2]
      rw [h1]; ext x y
      simp only [Matrix.neg_apply, maskMat, Matrix.sub_apply, Matrix.mul_apply, cornerP0,
        Matrix.diagonal_apply, isCore, Bool.and_eq_true, Bool.not_eq_true']
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : x 0 = false ∧ x 1 = false
          · by_cases hy : y 0 = false ∧ y 1 = false
            · by_cases hxy : x = y <;> simp [hx, hy, hxy] <;> ring
            · simp [hx, hy]
          · simp [hx]
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hX_psd : Xmat = GXᴴ * GX := by
      dsimp only [Xmat, GX]
      have h1cH : (1 - cornerP0)ᴴ = 1 - cornerP0 := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hc0.1]
      rw [Matrix.conjTranspose_mul, h1cH, hQH]
      have h1 : (1 - cornerP0) * Q * (Q * (1 - cornerP0)) = (1 - cornerP0) * Q * (1 - cornerP0) := by
        calc (1 - cornerP0) * Q * (Q * (1 - cornerP0))
            = (1 - cornerP0) * (Q * Q) * (1 - cornerP0) := by simp [Matrix.mul_assoc]
          _ = (1 - cornerP0) * Q * (1 - cornerP0) := by rw [hQ2]
      rw [h1]; ext x y
      simp only [maskMat, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, cornerP0,
        Matrix.diagonal_apply, isCore, Bool.and_eq_true, Bool.not_eq_true']
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : x 0 = false ∧ x 1 = false
          · simp [hx]
          · by_cases hy : y 0 = false ∧ y 1 = false <;> simp [hx, hy]
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    -- `B` has zero trace against `pauliSiteN 4 k a` for `k ∈ {2, 3}`
    have hB_tr0 : ∀ a : Fin 4, (B * pauliSiteN 4 k a).trace = 0 := by
      intro a
      have h0k : (0 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
      have h1k : (1 : Fin 4) ≠ k := by rcases hk with rfl | rfl <;> decide
      rw [Matrix.trace_mul_comm]
      refine trace_pauli4_zero_of_entry_cond B _ fun x y hB => ?_
      have hne01 : x 0 ≠ y 0 ∨ x 1 ≠ y 1 := by
        simp only [B, B01, B02, B03, maskMat, Matrix.add_apply, isCore, isBlk01, isBlk10,
          isBlk11] at hB
        exact maskB_ne01_bool (x 0) (x 1) (y 0) (y 1) (Q x y) hB
      rcases hne01 with h0 | h1
      · exact pauli4_zero_of_site _ y x 0 (by
          have : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 0 = 0 := by simp [h0k]
          rw [this]; exact pauli1_eq_zero_of_ne_iz 0 (y 0) (x 0) (Ne.symm h0) (Or.inl rfl))
      · exact pauli4_zero_of_site _ y x 1 (by
          have : Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a 1 = 0 := by simp [h1k]
          rw [this]; exact pauli1_eq_zero_of_ne_iz 0 (y 1) (x 1) (Ne.symm h1) (Or.inl rfl))
    have hP0_tr0 : ∀ a : Fin 4, a = 1 ∨ a = 2 ∨ a = 3 → (cornerP0 * pauliSiteN 4 k a).trace = 0 := by
      intro a ha
      rcases ha with rfl | rfl | rfl
      · exact (hc0.2.2.2.2.2.1 k).1
      · exact (hc0.2.2.2.2.2.1 k).2
      · have hre : ((cornerP0 * pauliSiteN 4 k 3).trace).re = 0 := by
          rcases hk with rfl | rfl
          · exact hc0.2.2.2.2.2.2.2.2.1
          · exact hc0.2.2.2.2.2.2.2.2.2.1
        have him : ((cornerP0 * pauliSiteN 4 k 3).trace).im = 0 := by
          have hH : (cornerP0 * pauliSiteN 4 k 3).trace = star ((cornerP0 * pauliSiteN 4 k 3).trace) := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pauliSiteN, pauliN_herm,
              hc0.1, Matrix.trace_mul_comm]
          have := congrArg Complex.im hH; simp at this; linarith
        exact Complex.ext hre him
    have hR_tr_eq : ∀ a : Fin 4, a = 1 ∨ a = 2 ∨ a = 3 →
        ((R * pauliSiteN 4 k a).trace).re =
        ((P * pauliSiteN 4 k a).trace).re -
        (((GXᴴ * GX * pauliSiteN 4 k a).trace).re - ((GAᴴ * GA * pauliSiteN 4 k a).trace).re) := by
      intro a ha
      have hR_eq : R = P - cornerP0 - (B + (Xmat - (-T00))) := by
        have hT : T = Xmat - (-T00) := by dsimp only [T]; abel
        have h1 : Q = cornerP0 + B + T := by
          calc Q = cornerP0 + (Q - cornerP0) := by abel
            _ = cornerP0 + (B + T) := by rw [hQP0_eq]
            _ = cornerP0 + B + T := by abel
        dsimp only [Q] at h1 ⊢
        rw [hT] at h1
        have : P - R = cornerP0 + B + (Xmat - (-T00)) := h1
        calc R = P - (P - R) := by abel
          _ = P - (cornerP0 + B + (Xmat - (-T00))) := by rw [this]
          _ = P - cornerP0 - (B + (Xmat - (-T00))) := by abel
      rw [hR_eq, ← hA_psd, ← hX_psd]
      simp only [sub_mul, add_mul, Matrix.trace_sub, Matrix.trace_add, hB_tr0 a, hP0_tr0 a ha,
        sub_zero, zero_add, Complex.sub_re]
    have hX_tr : ((GXᴴ * GX).trace).re = δ := by
      rw [← hX_psd]; simp only [Xmat, maskMat, Matrix.trace, Matrix.diag_apply, Complex.re_sum,
        Bool.and_self]
      have h1 : ∑ x : Q4, (if (!isCore x) = true then Q x x else 0).re = q11 + q22 + q33 := by
        dsimp only [q11, q22, q33]; simp only [Finset.sum_filter]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [isCore, isBlk01, isBlk10, isBlk11]
        exact bool_xtr_term (x 0) (x 1) (Q x x)
      linarith [h1, hq_ext_sum]
    have hA_tr : ((GAᴴ * GA).trace).re = δ := by
      rw [← hA_psd]; simp only [T00, maskMat, Matrix.neg_apply, Matrix.sub_apply, Matrix.trace,
        Matrix.diag_apply, Complex.re_sum, cornerP0, Matrix.diagonal_apply, ↓reduceIte]
      have hcard : (Finset.univ.filter (fun x : Q4 => isCore x = true)).card = 4 := by decide
      have h4 : (4 : ℝ) = ∑ x : Q4, if isCore x = true then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, hcard]; norm_num
      have h1' : ∑ x : Q4, (-(if (isCore x && isCore x) = true then
          Q x x - (if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) else 0)).re = 4 - q00 := by
        dsimp only [q00]; rw [Finset.sum_filter, h4, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [isCore, Bool.and_self, Bool.and_eq_true, Bool.not_eq_true']
        by_cases hx : x 0 = false ∧ x 1 = false <;> simp [hx]
      linarith [h1', hq00_eq]
    have hX_bloch := psd_bloch_norm_le_trace GX k
    have hA_bloch := psd_bloch_norm_le_trace GA k
    rw [hX_tr] at hX_bloch; rw [hA_tr] at hA_bloch
    set x1 := ((GXᴴ * GX * pauliSiteN 4 k 1).trace).re
    set x2 := ((GXᴴ * GX * pauliSiteN 4 k 2).trace).re
    set x3 := ((GXᴴ * GX * pauliSiteN 4 k 3).trace).re
    set a1 := ((GAᴴ * GA * pauliSiteN 4 k 1).trace).re
    set a2 := ((GAᴴ * GA * pauliSiteN 4 k 2).trace).re
    set a3 := ((GAᴴ * GA * pauliSiteN 4 k 3).trace).re
    rw [hR_tr_eq 1 (Or.inl rfl), hR_tr_eq 2 (Or.inr (Or.inl rfl)),
      hR_tr_eq 3 (Or.inr (Or.inr rfl)), (halign k).1, (halign k).2]
    simp only [Complex.zero_re, zero_sub]
    -- Triangle inequality in `ℝ³`: `‖(0,0,m k) - (x - a)‖ ≤ m k + ‖x‖ + ‖a‖ ≤ m k + 2δ`
    have hmk_nn : 0 ≤ m k := by rcases hk with rfl | rfl <;> assumption
    exact site23_bloch_bound (m k) δ x1 x2 x3 a1 a2 a3 hmk_nn hδ_nn hX_bloch hA_bloch
  -- Sum all 4 sites and maximize the convex quadratic in `δ ∈ [0, h]`!
  rw [hA1_split, Fin.sum_univ_four]
  have ht0 := htrans_R 0 (Or.inl rfl); simp only [↓reduceIte] at ht0
  have ht1 := htrans_R 1 (Or.inr rfl); simp only [show (1 : Fin 4) ≠ 0 by decide, ↓reduceIte] at ht1
  have hs2 := hsite23_R 2 (Or.inl rfl)
  have hs3 := hsite23_R 3 (Or.inr rfl)
  have h01 : (((R * pauliSiteN 4 0 1).trace).re) ^ 2 + (((R * pauliSiteN 4 0 2).trace).re) ^ 2 +
      (((R * pauliSiteN 4 0 3).trace).re) ^ 2 +
      ((((R * pauliSiteN 4 1 1).trace).re) ^ 2 + (((R * pauliSiteN 4 1 2).trace).re) ^ 2 +
      (((R * pauliSiteN 4 1 3).trace).re) ^ 2) ≤
      2 * ((m 0 - m 1) / 2 + δ) ^ 2 + 4 * (h - δ) := by
    rw [hZ0R, hZ1R]
    exact site01_residual_bound (m 0) (m 1) h δ r1 r2 r3
      ((((R * pauliSiteN 4 0 1).trace).re) ^ 2 + (((R * pauliSiteN 4 0 2).trace).re) ^ 2)
      ((((R * pauliSiteN 4 1 1).trace).re) ^ 2 + (((R * pauliSiteN 4 1 2).trace).re) ^ 2)
      hm_ge hδ_nn hr_sum (by linarith [hr3_le_pm, hpm_eq]) hr12_bound ht0 ht1
  have hquad_δ : 2 * ((m 0 - m 1) / 2 + δ) ^ 2 + 4 * (h - δ) +
      (m 2 + 2 * δ) ^ 2 + (m 3 + 2 * δ) ^ 2 ≤ B1 :=
    convex_quad_delta_bound (m 0) (m 1) (m 2) (m 3) h δ rfl hδ_nn (by linarith [hpm_eq, hpm_nn])
  linarith [h01, hs2, hs3, hquad_δ]

end

end IsotropicZeroErrorSchmidt.ParityCorner
