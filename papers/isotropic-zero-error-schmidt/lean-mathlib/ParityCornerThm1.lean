import Mathlib
import TwoSidedResolventWitness
import SpinFlipSpectral
import SpinFlipPauliN
import SpinFlipThm1
import ShiftedSpinFlipThm1
import CornerCompressionThm1
import ParityCornerCore
import ParityCornerResidual

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.SpinFlipRankClipping
open IsotropicZeroErrorSchmidt.ShiftedSpinFlip
open IsotropicZeroErrorSchmidt.CornerCompression

namespace IsotropicZeroErrorSchmidt.ParityCorner

noncomputable section

private lemma corner_QP0_entry (a0 a1 b0 b1 : Bool) (hxy : Prop) [Decidable hxy]
    (himp : hxy → a0 = b0 ∧ a1 = b1) (q : ℂ) :
    q - (if hxy then if a0 = false ∧ a1 = false then (1 : ℂ) else 0 else 0) =
      (if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then q else 0) +
      (if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then q else 0) +
      (if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then q else 0) +
      ((if ((!a0 && !a1) && (!b0 && !b1)) = true then
          q - (if hxy then if a0 = false ∧ a1 = false then 1 else 0 else 0) else 0) +
       (if (!(!a0 && !a1) && !(!b0 && !b1)) = true then q else 0)) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> by_cases h : hxy <;> simp_all

private lemma corner_T_entry (a0 a1 b0 b1 : Bool) (hxy : Prop) [Decidable hxy]
    (himp : hxy → a0 = b0 ∧ a1 = b1) (q : ℂ) :
    (if ((!a0 && !a1) && (!b0 && !b1)) = true then
        q - (if hxy then if a0 = false ∧ a1 = false then (1 : ℂ) else 0 else 0) else 0) +
    (if (!(!a0 && !a1) && !(!b0 && !b1)) = true then q else 0) =
      (if ((((!a0 && !a1) && (!b0 && !b1) || (!a0 && a1) && (!b0 && b1)) ||
            (a0 && !a1) && (b0 && !b1)) || (a0 && a1) && (b0 && b1)) = true then
        q - (if hxy then if a0 = false ∧ a1 = false then 1 else 0 else 0) else 0) +
      (if ((a0 && !a1) && (b0 && b1) || (a0 && a1) && (b0 && !b1)) = true then q else 0) +
      (if ((!a0 && a1) && (b0 && b1) || (a0 && a1) && (!b0 && b1)) = true then q else 0) +
      (if ((!a0 && a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && b1)) = true then q else 0) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> by_cases h : hxy <;> simp_all

private lemma bool_disj_norm_sq (a b : Bool) (z : ℂ) (h : ¬(a = true ∧ b = true)) :
    ‖if (a || b) = true then z else 0‖ ^ 2 =
      (if a = true then ‖z‖ ^ 2 else 0) + (if b = true then ‖z‖ ^ 2 else 0) := by
  cases a <;> cases b <;> simp_all

private lemma blk_B_sum_norm_sq (a0 a1 b0 b1 : Bool) (z : ℂ) :
    ‖((if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then z else 0) +
      (if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then z else 0)) +
      (if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then z else 0)‖ ^ 2 =
    ‖if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then z else 0‖ ^ 2 +
    ‖if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then z else 0‖ ^ 2 +
    ‖if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then z else 0‖ ^ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp

private lemma blk_B_split_norm_sq (a0 a1 b0 b1 : Bool) (z : ℂ) :
    ‖((if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then z else 0) +
      (if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then z else 0)) +
      (if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then z else 0)‖ ^ 2 =
    (if (!(!a0 && !a1) && (!b0 && !b1)) = true then ‖z‖ ^ 2 else 0) +
    (if ((!a0 && !a1) && !(!b0 && !b1)) = true then ‖z‖ ^ 2 else 0) := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp

private lemma bool_not_core_split (a b : Bool) (z : ℂ) :
    (if !a = true then ‖z‖ ^ 2 else 0) =
    (if (!a && b) = true then ‖z‖ ^ 2 else 0) + ‖if (!a && !b) = true then z else 0‖ ^ 2 := by
  cases a <;> cases b <;> simp

private lemma blk_BT_norm_sq (a0 a1 b0 b1 : Bool) (z w : ℂ) :
    ‖(((if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then z else 0) +
       (if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then z else 0)) +
       (if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then z else 0)) +
      ((if ((!a0 && !a1) && (!b0 && !b1)) = true then w else 0) +
       (if (!(!a0 && !a1) && !(!b0 && !b1)) = true then z else 0))‖ ^ 2 =
    ‖((if ((!a0 && !a1) && (!b0 && b1) || (!a0 && a1) && (!b0 && !b1)) = true then z else 0) +
      (if ((!a0 && !a1) && (b0 && !b1) || (a0 && !a1) && (!b0 && !b1)) = true then z else 0)) +
      (if ((!a0 && !a1) && (b0 && b1) || (a0 && a1) && (!b0 && !b1)) = true then z else 0)‖ ^ 2 +
    ‖(if ((!a0 && !a1) && (!b0 && !b1)) = true then w else 0) +
     (if (!(!a0 && !a1) && !(!b0 && !b1)) = true then z else 0)‖ ^ 2 := by
  cases a0 <;> cases a1 <;> cases b0 <;> cases b1 <;> simp

private lemma sqrt_mul_add_sqrt_mul_le (a1 a2 b1 b2 : ℝ)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) :
    Real.sqrt (a1 * b1) + Real.sqrt (a2 * b2) ≤ Real.sqrt ((a1 + a2) * (b1 + b2)) := by
  have hsq : (Real.sqrt (a1 * b1) + Real.sqrt (a2 * b2)) ^ 2 ≤ (a1 + a2) * (b1 + b2) := by
    rw [add_sq, Real.sq_sqrt (mul_nonneg ha1 hb1), Real.sq_sqrt (mul_nonneg ha2 hb2)]
    have h1 : Real.sqrt (a1 * b1) * Real.sqrt (a2 * b2) =
        Real.sqrt (a1 * b2) * Real.sqrt (a2 * b1) := by
      rw [← Real.sqrt_mul (mul_nonneg ha1 hb1), ← Real.sqrt_mul (mul_nonneg ha1 hb2)]
      congr 1; ring
    have h2 : 2 * (Real.sqrt (a1 * b2) * Real.sqrt (a2 * b1)) ≤ a1 * b2 + a2 * b1 := by
      nlinarith [sq_nonneg (Real.sqrt (a1 * b2) - Real.sqrt (a2 * b1)),
        Real.sq_sqrt (mul_nonneg ha1 hb2), Real.sq_sqrt (mul_nonneg ha2 hb1)]
    linarith [h1, h2]
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact Real.sqrt_le_sqrt hsq

private lemma bool_ext_split (a b : Bool) (r : ℝ) :
    (if (!decide ((!a && !b) = true)) = true then r else 0) =
      ((if (!a && b) = true then r else 0) + (if (a && !b) = true then r else 0)) +
        (if (a && b) = true then r else 0) := by
  cases a <;> cases b <;> simp

private lemma maskMat_conjTranspose_eq (f : Q4 → Q4 → Bool) (M : M4)
    (hf : ∀ x y, f y x = f x y) (hMH : Mᴴ = M) :
    (maskMat f M)ᴴ = maskMat f M := by
  ext x y
  have hM : star (M y x) = M x y := by
    have h := congr_fun (congr_fun hMH x) y
    simpa [Matrix.conjTranspose_apply] using h
  simp only [Matrix.conjTranspose_apply, maskMat, hf y x]
  split_ifs <;> simp [hM]

private lemma trace_sub_mul_sub (X A X' A' : M4) :
    ((X - A) * (X' - A')).trace =
      (X * X').trace - (X * A').trace - (A * X').trace + (A * A').trace := by
  rw [sub_mul, mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub]; ring

private lemma spinFlipN_sub (A B : M4) :
    spinFlipN 4 (A - B) = spinFlipN 4 A - spinFlipN 4 B := by
  unfold spinFlipN; rw [Matrix.transpose_sub, mul_sub, sub_mul]

set_option maxHeartbeats 1600000 in
private lemma parity_corner_odd_T_bound
    (Q : M4) (hQH : Qᴴ = Q) (hQ2 : Q * Q = Q)
    (hc0H : cornerP0ᴴ = cornerP0)
    (δ pm q00 q33 : ℝ)
    (hδ_nn : 0 ≤ δ) (hq00_eq : q00 = 4 - δ) (hq33_le_pm : q33 ≤ pm)
    (hq00_def : q00 = ∑ x ∈ Finset.univ.filter (fun x : Q4 => isCore x = true), (Q x x).re)
    (hq33_def : q33 = ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true), (Q x x).re)
    (hT_norm : hsNormSq (maskMat (fun x y => isCore x && isCore y) (Q - cornerP0) +
        maskMat (fun x y => !isCore x && !isCore y) Q) =
      2 * hsNormSq (maskMat (fun x y => !isCore x && !isCore y) Q)) :
    pauliEnergy (Finset.univ.filter (fun w : W4 => Odd (pauliWeight w)))
        (maskMat (fun x y => isCore x && isCore y) (Q - cornerP0) +
          maskMat (fun x y => !isCore x && !isCore y) Q) ≤
      16 * (hsNormSq (maskMat (fun x y => !isCore x && !isCore y) Q) + δ * pm) := by
  let Sodd := Finset.univ.filter (fun w : W4 => Odd (pauliWeight w))
  let T00 : M4 := maskMat (fun x y => isCore x && isCore y) (Q - cornerP0)
  let Xmat : M4 := maskMat (fun x y => !isCore x && !isCore y) Q
  let T : M4 := T00 + Xmat
  change pauliEnergy Sodd T ≤ 16 * (hsNormSq Xmat + δ * pm)
  have hcmmH : cornerPmmᴴ = cornerPmm := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp only [Matrix.conjTranspose_apply, cornerPmm, Matrix.diagonal_apply, ite_true]
      split_ifs <;> simp
    · simp [Matrix.conjTranspose_apply, cornerPmm, Matrix.diagonal_apply, hxy, Ne.symm hxy]
  have hTH : Tᴴ = T := by
    dsimp only [T, T00, Xmat]
    rw [Matrix.conjTranspose_add,
      maskMat_conjTranspose_eq _ _ (fun x y => Bool.and_comm _ _)
        (by rw [Matrix.conjTranspose_sub, hQH, hc0H]),
      maskMat_conjTranspose_eq _ _ (fun x y => Bool.and_comm _ _) hQH]
  have hTsp_H : (spinFlipN 4 T)ᴴ = spinFlipN 4 T := by
    unfold spinFlipN
    have hYH : (Y_all 4)ᴴ = Y_all 4 := pauliN_herm 4 _
    have hTth : Tᵀᴴ = Tᵀ := by
      ext x y; simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
      have h := congr_fun (congr_fun hTH y) x; simpa [Matrix.conjTranspose_apply] using h
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hYH, hTth, Matrix.mul_assoc]
  have hTsp_norm : hsNormSq (spinFlipN 4 T) = hsNormSq T := by
    rw [hsNormSq_eq_trace_re, hsNormSq_eq_trace_re, hTsp_H, hTH]
    unfold spinFlipN
    have h1 : (Y_all 4 * Tᵀ * Y_all 4 * (Y_all 4 * Tᵀ * Y_all 4)).trace = (T * T).trace := by
      calc (Y_all 4 * Tᵀ * Y_all 4 * (Y_all 4 * Tᵀ * Y_all 4)).trace
          = (Y_all 4 * Tᵀ * (Y_all 4 * Y_all 4) * Tᵀ * Y_all 4).trace := by simp [Matrix.mul_assoc]
        _ = (Y_all 4 * (Tᵀ * Tᵀ) * Y_all 4).trace := by rw [Y_all_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = ((Tᵀ * Tᵀ) * (Y_all 4 * Y_all 4)).trace := by
            rw [Matrix.mul_assoc (Y_all 4), Matrix.trace_mul_comm (Y_all 4), ← Matrix.mul_assoc]
        _ = ((T * T)ᵀ).trace := by rw [Y_all_sq, Matrix.mul_one, Matrix.transpose_mul]
        _ = (T * T).trace := Matrix.trace_transpose _
    rw [h1]
  have hodd_double : ∀ w ∈ Sodd,
      ((T - spinFlipN 4 T) * pauli4 w).trace = 2 * (T * pauli4 w).trace := by
    intro w hw
    have hwodd : Odd (pauliWeight w) := (Finset.mem_filter.mp hw).2
    have hsp : (spinFlipN 4 T * pauli4 w).trace = -(T * pauli4 w).trace := by
      have hWsp : Y_all 4 * (pauli4 w)ᵀ * Y_all 4 = (-1 : ℂ) • pauli4 w := by
        have h1 : ∀ a : Fin 4, pauli1 2 * (pauli1 a)ᵀ * pauli1 2 =
            (if a = 0 then (1 : ℂ) else -1) • pauli1 a := by
          intro a; fin_cases a <;> ext i j <;>
            simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
              Fintype.sum_bool] <;> cases i <;> cases j <;> simp [pauli1]
        have htrans : (pauli4 w)ᵀ = fun x y => ∏ k : Fin 4, (pauli1 (w k))ᵀ (x k) (y k) := by
          ext x y; simp [pauli4, Matrix.transpose_apply]
        have hmul1 : Y_all 4 * (pauli4 w)ᵀ =
            fun x y => ∏ k : Fin 4, (pauli1 2 * (pauli1 (w k))ᵀ) (x k) (y k) := by
          ext x y; rw [Matrix.mul_apply, htrans]; unfold Y_all pauliN
          simp only [Matrix.mul_apply]; rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun z _ => by rw [Finset.prod_mul_distrib]
        ext x y; rw [Matrix.mul_apply, hmul1]; unfold Y_all pauliN
        have hprod : (∑ z : Q4, (∏ k : Fin 4, (pauli1 2 * (pauli1 (w k))ᵀ) (x k) (z k)) *
            (∏ k : Fin 4, pauli1 2 (z k) (y k))) =
            ∏ k : Fin 4, (pauli1 2 * (pauli1 (w k))ᵀ * pauli1 2) (x k) (y k) := by
          simp only [Matrix.mul_apply]; rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun z _ => by rw [← Finset.prod_mul_distrib]
        rw [hprod]
        simp_rw [h1, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]
        have hsign : (∏ k : Fin 4, if w k = 0 then (1 : ℂ) else -1) = -1 := by
          have h2 : (∏ k : Fin 4, if w k = 0 then (1 : ℂ) else -1) = (-1 : ℂ) ^ pauliWeight w := by
            unfold pauliWeight
            rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
          rw [h2, Odd.neg_one_pow hwodd]
        rw [hsign]; rfl
      have hYt : (Y_all 4)ᵀ = Y_all 4 := by
        ext x y; simp only [Matrix.transpose_apply, Y_all, pauliN]
        have h1 : ∀ k : Fin 4, pauli1 2 (y k) (x k) = -pauli1 2 (x k) (y k) := by
          intro k; cases x k <;> cases y k <;> simp [pauli1]
        simp_rw [h1, Finset.prod_neg]; norm_num
      calc (spinFlipN 4 T * pauli4 w).trace
          = (Y_all 4 * Tᵀ * Y_all 4 * pauli4 w).trace := rfl
        _ = (Tᵀ * (Y_all 4 * pauli4 w * Y_all 4)).trace := by
            rw [Matrix.mul_assoc (Y_all 4) Tᵀ, Matrix.mul_assoc (Y_all 4),
              Matrix.trace_mul_comm (Y_all 4), ← Matrix.mul_assoc, Matrix.mul_assoc Tᵀ]
        _ = ((Tᵀ * (Y_all 4 * pauli4 w * Y_all 4))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = ((Y_all 4)ᵀ * (pauli4 w)ᵀ * (Y_all 4)ᵀ * T).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (Y_all 4 * (pauli4 w)ᵀ * Y_all 4 * T).trace := by rw [hYt]
        _ = (((-1 : ℂ) • pauli4 w) * T).trace := by rw [hWsp]
        _ = -(T * pauli4 w).trace := by
            rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]; ring
    rw [sub_mul, Matrix.trace_sub, hsp]; ring
  have h4E : 4 * pauliEnergy Sodd T ≤ 16 * hsNormSq (T - spinFlipN 4 T) := by
    have h1 : pauliEnergy Sodd (T - spinFlipN 4 T) = 4 * pauliEnergy Sodd T := by
      unfold pauliEnergy; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [Matrix.trace_mul_comm (pauli4 w), hodd_double w hw,
        Matrix.trace_mul_comm T, norm_mul, Complex.norm_ofNat]; ring
    rw [← h1]
    exact pauliEnergy_le_univ Sodd (T - spinFlipN 4 T)
  have hdiff_norm : hsNormSq (T - spinFlipN 4 T) = 2 * hsNormSq T - 2 * ((T * spinFlipN 4 T).trace).re := by
    rw [hsNormSq_eq_trace_re (T - spinFlipN 4 T)]
    have hexp : ((T - spinFlipN 4 T)ᴴ * (T - spinFlipN 4 T)).trace =
        (Tᴴ * T).trace + ((spinFlipN 4 T)ᴴ * spinFlipN 4 T).trace -
        2 * (T * spinFlipN 4 T).trace := by
      rw [Matrix.conjTranspose_sub, hTH, hTsp_H, sub_mul, mul_sub, mul_sub,
        Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub,
        Matrix.trace_mul_comm (spinFlipN 4 T) T]
      ring
    rw [hexp, Complex.sub_re, Complex.add_re, ← hsNormSq_eq_trace_re T,
      ← hsNormSq_eq_trace_re (spinFlipN 4 T), hTsp_norm]
    have h2re : (2 * (T * spinFlipN 4 T).trace).re = 2 * ((T * spinFlipN 4 T).trace).re := by
      simp [Complex.mul_re]
    rw [h2re]; ring
  have hT_sf_ge : -2 * δ * pm ≤ ((T * spinFlipN 4 T).trace).re := by
    let Amat : M4 := -T00
    have hT_sub : T = Xmat - Amat := by dsimp only [T, Amat]; abel
    let GA : M4 := (1 - Q) * cornerP0
    let GX : M4 := Q * (1 - cornerP0)
    let G3 : M4 := Q * cornerPmm
    have hA_psd : Amat = GAᴴ * GA := by
      dsimp only [Amat, T00, GA]
      have h1mQ2 : (1 - Q) * (1 - Q) = 1 - Q := by
        calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
          _ = 1 - Q := by rw [hQ2]; abel
      rw [Matrix.conjTranspose_mul, hc0H, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH]
      have h1 : cornerP0 * (1 - Q) * ((1 - Q) * cornerP0) = cornerP0 * (1 - Q) * cornerP0 := by
        calc cornerP0 * (1 - Q) * ((1 - Q) * cornerP0)
            = cornerP0 * ((1 - Q) * (1 - Q)) * cornerP0 := by simp [Matrix.mul_assoc]
          _ = cornerP0 * (1 - Q) * cornerP0 := by rw [h1mQ2]
      rw [h1]
      ext x y
      simp only [Matrix.neg_apply, maskMat, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply,
        cornerP0, Matrix.diagonal_apply, isCore, Bool.and_eq_true, Bool.not_eq_true']
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : x 0 = false ∧ x 1 = false
          · by_cases hy : y 0 = false ∧ y 1 = false
            · by_cases hxy : x = y <;> simp [hx, hy, hxy]
            · simp [hy]
          · simp [hx]
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hX_psd : Xmat = GXᴴ * GX := by
      dsimp only [Xmat, GX]
      have h1cH : (1 - cornerP0)ᴴ = 1 - cornerP0 := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hc0H]
      rw [Matrix.conjTranspose_mul, h1cH, hQH]
      have h1 : (1 - cornerP0) * Q * (Q * (1 - cornerP0)) = (1 - cornerP0) * Q * (1 - cornerP0) := by
        calc (1 - cornerP0) * Q * (Q * (1 - cornerP0))
            = (1 - cornerP0) * (Q * Q) * (1 - cornerP0) := by simp [Matrix.mul_assoc]
          _ = (1 - cornerP0) * Q * (1 - cornerP0) := by rw [hQ2]
      rw [h1]
      ext x y
      simp only [maskMat, Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply, cornerP0,
        Matrix.diagonal_apply, isCore, Bool.and_eq_true, Bool.not_eq_true']
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : x 0 = false ∧ x 1 = false
          · simp [hx]
          · by_cases hy : y 0 = false ∧ y 1 = false
            · simp [hy]
            · simp [hx, hy]
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hsf_psd : ∀ N : M4, ∃ M : M4, spinFlipN 4 (Nᴴ * N) = Mᴴ * M ∧
        ((Mᴴ * M).trace).re = ((Nᴴ * N).trace).re := by
      intro N
      let Nbar : M4 := Matrix.of fun x y => star (N x y)
      let M : M4 := Nbar * Y_all 4
      have hYH : (Y_all 4)ᴴ = Y_all 4 := pauliN_herm 4 _
      have h1 : (Nᴴ * N)ᵀ = Nᵀ * Nbar := by
        ext x y
        simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Nbar,
          Matrix.of_apply]
        exact Finset.sum_congr rfl fun z _ => mul_comm _ _
      have h2 : Nbarᴴ = Nᵀ := by
        ext x y
        simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, Nbar, Matrix.of_apply,
          star_star]
      refine ⟨M, ?_, ?_⟩
      · unfold spinFlipN
        dsimp only [M]
        rw [h1, Matrix.conjTranspose_mul, hYH, h2]
        simp only [Matrix.mul_assoc]
      · dsimp only [M]
        have htr : ((Nbar * Y_all 4)ᴴ * (Nbar * Y_all 4)).trace = (Nᴴ * N).trace := by
          rw [Matrix.conjTranspose_mul, hYH, h2]
          calc (Y_all 4 * Nᵀ * (Nbar * Y_all 4)).trace
              = (Y_all 4 * (Nᵀ * Nbar) * Y_all 4).trace := by simp [Matrix.mul_assoc]
            _ = ((Nᴴ * N)ᵀ * (Y_all 4 * Y_all 4)).trace := by
                rw [← h1, Matrix.mul_assoc (Y_all 4), Matrix.trace_mul_comm (Y_all 4),
                  ← Matrix.mul_assoc]
            _ = (Nᴴ * N).trace := by rw [Y_all_sq, Matrix.mul_one, Matrix.trace_transpose]
        rw [htr]
    have hY_entry : ∀ x y : Q4, Y_all 4 x y ≠ 0 → ∀ k : Fin 4, y k = !(x k) := by
      intro x y hne k
      by_contra h
      apply hne
      unfold Y_all pauliN
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      cases hx : x k <;> cases hy : y k <;> simp_all [pauli1]
    have hAA0 : (Amat * spinFlipN 4 Amat).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hA : Amat x y = 0
      · rw [hA, zero_mul]
      · have hxcore : isCore x = true := by
          simp only [Amat, T00, maskMat, Matrix.neg_apply] at hA
          by_contra hc; simp [hc] at hA
        have hsf0 : spinFlipN 4 Amat y x = 0 := by
          unfold spinFlipN
          simp only [Matrix.mul_apply, Matrix.transpose_apply]
          refine Finset.sum_eq_zero fun u _ => ?_
          by_cases hY2 : Y_all 4 u x = 0
          · rw [hY2, mul_zero]
          · have hu := hY_entry u x hY2
            refine mul_eq_zero_of_left (Finset.sum_eq_zero fun v _ => ?_) _
            have hAu : Amat u v = 0 := by
              simp only [Amat, T00, maskMat, Matrix.neg_apply, isCore, Bool.and_eq_true,
                Bool.not_eq_true'] at hxcore ⊢
              have hu0 : u 0 = true := by
                have h0 := hu 0; rw [hxcore.1] at h0; simpa using h0.symm
              simp [hu0]
            rw [hAu, mul_zero]
        rw [hsf0, mul_zero]
    have hQ33_eq : G3ᴴ * G3 = maskMat (fun x y => isBlk11 x && isBlk11 y) Q := by
      dsimp only [G3]
      rw [Matrix.conjTranspose_mul, hcmmH, hQH]
      have h1 : cornerPmm * Q * (Q * cornerPmm) = cornerPmm * Q * cornerPmm := by
        calc cornerPmm * Q * (Q * cornerPmm)
            = cornerPmm * (Q * Q) * cornerPmm := by simp [Matrix.mul_assoc]
          _ = cornerPmm * Q * cornerPmm := by rw [hQ2]
      rw [h1]; ext x y
      simp only [maskMat, Matrix.mul_apply, cornerPmm, Matrix.diagonal_apply, isBlk11,
        Bool.and_eq_true]
      rw [Finset.sum_eq_single y]
      · rw [Finset.sum_eq_single x]
        · by_cases hx : x 0 = true ∧ x 1 = true
          · by_cases hy : y 0 = true ∧ y 1 = true
            · simp [hx, hy]
            · simp [hy]
          · simp [hx]
        · intro z _ hz; simp [Ne.symm hz]
        · intro h; exact absurd (Finset.mem_univ x) h
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ y) h
    have hAX_entry : ∀ x y : Q4, isCore x = true → isCore y = true →
        spinFlipN 4 Xmat y x = spinFlipN 4 (G3ᴴ * G3) y x := by
      intro x y hx hy
      rw [hQ33_eq]
      unfold spinFlipN
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hY2 : Y_all 4 u x = 0
      · simp [hY2]
      · refine congrArg (· * Y_all 4 u x) ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hY1 : Y_all 4 y v = 0
        · simp [hY1]
        · refine congrArg (Y_all 4 y v * ·) ?_
          have hu := hY_entry u x hY2
          have hv := hY_entry y v hY1
          simp only [Xmat, maskMat, isCore, isBlk11, Bool.and_eq_true, Bool.not_eq_true'] at hx hy ⊢
          have hu0 : u 0 = true := by
            have h0 := hu 0; rw [hx.1] at h0; simpa using h0.symm
          have hu1 : u 1 = true := by
            have h1 := hu 1; rw [hx.2] at h1; simpa using h1.symm
          have hv0 : v 0 = true := by
            have h0 := hv 0; rw [hy.1] at h0; simpa using h0
          have hv1 : v 1 = true := by
            have h1 := hv 1; rw [hy.2] at h1; simpa using h1
          simp [hu0, hu1, hv0, hv1]
    have hAX_eq : (Amat * spinFlipN 4 Xmat).trace = (Amat * spinFlipN 4 (G3ᴴ * G3)).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases hxy : isCore x = true ∧ isCore y = true
      · rw [hAX_entry x y hxy.1 hxy.2]
      · have hA0 : Amat x y = 0 := by
          simp only [Amat, T00, maskMat, Matrix.neg_apply, Bool.and_eq_true]
          simp [hxy]
        rw [hA0, zero_mul, zero_mul]
    have hXA_eq : (Xmat * spinFlipN 4 Amat).trace = (Amat * spinFlipN 4 Xmat).trace := by
      unfold spinFlipN
      have hYt : (Y_all 4)ᵀ = Y_all 4 := by
        ext x y; simp only [Matrix.transpose_apply, Y_all, pauliN]
        have h1 : ∀ k : Fin 4, pauli1 2 (y k) (x k) = -pauli1 2 (x k) (y k) := by
          intro k; cases x k <;> cases y k <;> simp [pauli1]
        simp_rw [h1, Finset.prod_neg]; norm_num
      calc (Xmat * (Y_all 4 * Amatᵀ * Y_all 4)).trace
          = ((Xmat * (Y_all 4 * Amatᵀ * Y_all 4))ᵀ).trace := (Matrix.trace_transpose _).symm
        _ = ((Y_all 4)ᵀ * Amat * (Y_all 4)ᵀ * Xmatᵀ).trace := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = (Y_all 4 * Amat * Y_all 4 * Xmatᵀ).trace := by rw [hYt]
        _ = (Amat * (Y_all 4 * Xmatᵀ * Y_all 4)).trace := by
            rw [Matrix.mul_assoc (Y_all 4) Amat, Matrix.mul_assoc (Y_all 4),
              Matrix.trace_mul_comm (Y_all 4), ← Matrix.mul_assoc, Matrix.mul_assoc Amat]
    obtain ⟨MX, hMX, _⟩ := hsf_psd GX
    obtain ⟨M3, hM3, hM3tr⟩ := hsf_psd G3
    have hXX_nn : 0 ≤ ((Xmat * spinFlipN 4 Xmat).trace).re := by
      rw [hX_psd, hMX]; exact (trace_mul_psd_bounds GX MX).1
    have hA3_ub : ((Amat * spinFlipN 4 (G3ᴴ * G3)).trace).re ≤ δ * pm := by
      rw [hA_psd, hM3]
      have h1 := (trace_mul_psd_bounds GA M3).2
      rw [hM3tr] at h1
      have hAtr : ((GAᴴ * GA).trace).re = δ := by
        rw [← hA_psd]
        simp only [Amat, T00, maskMat, Matrix.neg_apply, Matrix.sub_apply, Matrix.trace,
          Matrix.diag_apply, Complex.re_sum, cornerP0, Matrix.diagonal_apply, ↓reduceIte]
        have h1' : ∑ x : Q4, (-(if (isCore x && isCore x) = true then
            Q x x - (if x 0 = false ∧ x 1 = false then (1 : ℂ) else 0) else 0)).re =
            4 - q00 := by
          have hcard : (Finset.univ.filter (fun x : Q4 => isCore x = true)).card = 4 := by decide
          rw [hq00_def, Finset.sum_filter]
          have h4 : (4 : ℝ) = ∑ x : Q4, if isCore x = true then (1 : ℝ) else 0 := by
            rw [← Finset.sum_filter, Finset.sum_const, hcard]; norm_num
          rw [h4, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun x _ => ?_
          simp only [isCore, Bool.and_self, Bool.and_eq_true, Bool.not_eq_true']
          by_cases hx : x 0 = false ∧ x 1 = false <;> simp [hx]
        linarith only [h1', hq00_eq]
      have h3tr : ((G3ᴴ * G3).trace).re = q33 := by
        rw [hQ33_eq]
        simp only [maskMat, Matrix.trace, Matrix.diag_apply, Complex.re_sum, Bool.and_self]
        rw [hq33_def, Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hAtr, h3tr] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_left hq33_le_pm hδ_nn)
    have hexp : (T * spinFlipN 4 T).trace =
        (Xmat * spinFlipN 4 Xmat).trace - 2 * (Amat * spinFlipN 4 (G3ᴴ * G3)).trace := by
      have hgen : ∀ (M1 M2 M3 M4' : M4),
          M1 = M2 - M3 →
          (M3 * spinFlipN 4 M3).trace = 0 →
          (M2 * spinFlipN 4 M3).trace = (M3 * spinFlipN 4 M2).trace →
          (M3 * spinFlipN 4 M2).trace = (M3 * spinFlipN 4 M4').trace →
          (M1 * spinFlipN 4 M1).trace =
            (M2 * spinFlipN 4 M2).trace - 2 * (M3 * spinFlipN 4 M4').trace := by
        intro M1 M2 M3 M4' h1 h2 h3 h4
        rw [h1, spinFlipN_sub, trace_sub_mul_sub, h2, h3, h4]; ring
      exact hgen T Xmat Amat (G3ᴴ * G3) hT_sub hAA0 hXA_eq hAX_eq
    rw [hexp, Complex.sub_re]
    have h2re : (2 * (Amat * spinFlipN 4 (G3ᴴ * G3)).trace).re =
        2 * ((Amat * spinFlipN 4 (G3ᴴ * G3)).trace).re := by simp [Complex.mul_re]
    rw [h2re]; linarith only [hXX_nn, hA3_ub]
  change hsNormSq T = 2 * hsNormSq Xmat at hT_norm
  linarith only [h4E, hdiff_norm, hT_norm, hT_sf_ge]

set_option maxHeartbeats 2400000 in
theorem thm1_parity_resolved_corner_bounds (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (hm_ge : ((P * pauliSiteN 4 0 3).trace).re ≥ ((P * pauliSiteN 4 1 3).trace).re)
    (hm2_nn : 0 ≤ ((P * pauliSiteN 4 2 3).trace).re)
    (hm3_nn : 0 ≤ ((P * pauliSiteN 4 3 3).trace).re) :
    let m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
    let s : ℝ := m 0 + m 1
    let h : ℝ := (8 - s) / 2
    let z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
    let E : ℝ := 4 * Real.sqrt (2 * h)
    let E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
    let Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
    let B1 : ℝ := max ((m 0 - m 1) ^ 2 / 2 + 4 * h + m 2 ^ 2 + m 3 ^ 2)
                      (2 * (4 - m 1) ^ 2 + (m 2 + 2 * h) ^ 2 + (m 3 + 2 * h) ^ 2)
    let Uo : ℝ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + Eo) ^ 2)
    let U1 : ℝ := min 4 (min Uo (min B1 ((z + E) ^ 2)))
    (max 0 (m 2 - 2 * h) ^ 2 + max 0 (m 3 - 2 * h) ^ 2 ≤ A_sec 3 P) ∧
    (max 0 (Real.sqrt (max 1 (9 - U1 - Uo / 2)) - E4) ≤ Real.sqrt (A_sec 4 P)) ∧
    (h ≤ 1 / 4 →
      let E4' := min E4 (4 * (Real.sqrt (h - h ^ 2) + Real.sqrt 2 * h))
      let Eo' := min Eo (4 * (Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h))
      let Uo' := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + Eo') ^ 2)
      let U1' := min 4 (min Uo' (min B1 ((z + E) ^ 2)))
      max 0 (Real.sqrt (max 1 (9 - U1' - Uo' / 2)) - E4') ≤ Real.sqrt (A_sec 4 P)) := by
  dsimp only
  set m : Fin 4 → ℝ := fun k => ((P * pauliSiteN 4 k 3).trace).re
  set s : ℝ := m 0 + m 1
  set h : ℝ := (8 - s) / 2
  set z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
  set E : ℝ := 4 * Real.sqrt (2 * h)
  set E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
  set Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
  set B1 : ℝ := max ((m 0 - m 1) ^ 2 / 2 + 4 * h + m 2 ^ 2 + m 3 ^ 2)
                    (2 * (4 - m 1) ^ 2 + (m 2 + 2 * h) ^ 2 + (m 3 + 2 * h) ^ 2)
  have hA3_lb : max 0 (m 2 - 2 * h) ^ 2 + max 0 (m 3 - 2 * h) ^ 2 ≤ A_sec 3 P :=
    direct_A3_lower_bound P hPH hP2
  have hc0 := cornerP0_properties
  -- Choose unit vector `v ∈ ran P ∩ ker P₀`, set `R = v v*` and `Q = P - R`
  obtain ⟨v, hv_unit, hv_ran, hv_ker⟩ := exists_unit_in_range_inter_ker P hPH hP2 hPtr
  let R : M4 := fun x y => v x * star (v y)
  have hR := pure_state_complementary_purity v hv_unit
  have hRH : Rᴴ = R := hR.1
  have hR2 : R * R = R := hR.2.1
  have hRtr : R.trace = 1 := hR.2.2.1
  have hPR : P * R = R := by
    ext x y; rw [Matrix.mul_apply]
    have hPvx : (P *ᵥ v) x = v x := congrFun hv_ran x
    calc ∑ z : Q4, P x z * (v z * star (v y))
        = (∑ z : Q4, P x z * v z) * star (v y) := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (P *ᵥ v) x * star (v y) := rfl
      _ = v x * star (v y) := by rw [hPvx]
  have hRP : R * P = R := by
    calc R * P = Rᴴ * Pᴴ := by rw [hRH, hPH]
      _ = (P * R)ᴴ := (Matrix.conjTranspose_mul P R).symm
      _ = R := by rw [hPR, hRH]
  have hP0R : cornerP0 * R = 0 := by
    ext x y; rw [Matrix.mul_apply]
    have h0x : (cornerP0 *ᵥ v) x = 0 := congrFun hv_ker x
    calc ∑ z : Q4, cornerP0 x z * (v z * star (v y))
        = (∑ z : Q4, cornerP0 x z * v z) * star (v y) := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ = (cornerP0 *ᵥ v) x * star (v y) := rfl
      _ = 0 := by rw [h0x, zero_mul]
  have hRP0 : R * cornerP0 = 0 := by
    calc R * cornerP0 = Rᴴ * cornerP0ᴴ := by rw [hRH, hc0.1]
      _ = (cornerP0 * R)ᴴ := (Matrix.conjTranspose_mul cornerP0 R).symm
      _ = 0 := by rw [hP0R, Matrix.conjTranspose_zero]
  have hv_core : ∀ x : Q4, isCore x = true → v x = 0 := by
    intro x hx
    have h0x := congrFun hv_ker x
    simp only [Matrix.mulVec, dotProduct, cornerP0, Matrix.diagonal_apply] at h0x
    rw [Finset.sum_eq_single x] at h0x
    · simp only [isCore, Bool.and_eq_true, Bool.not_eq_true'] at hx
      simpa [hx.1, hx.2] using h0x
    · intro y _ hy; simp [Ne.symm hy]
    · intro hx'; exact absurd (Finset.mem_univ x) hx'
  let Q : M4 := P - R
  have hQH : Qᴴ = Q := by rw [Matrix.conjTranspose_sub, hPH, hRH]
  have hQ2 : Q * Q = Q := by
    dsimp only [Q]; rw [sub_mul, mul_sub, mul_sub, hP2, hPR, hRP, hR2]; abel
  have hQtr : Q.trace = 4 := by
    dsimp only [Q]; rw [Matrix.trace_sub, hPtr, hRtr]; norm_num
  have hQP0_tr : (Q * cornerP0).trace = (P * cornerP0).trace := by
    dsimp only [Q]; rw [sub_mul, Matrix.trace_sub, hRP0, Matrix.trace_zero, sub_zero]
  -- Define `δ = 4 - (Tr(P P₀)).re`, `p_m = (Tr(P P_{--})).re = h - δ`
  set δ : ℝ := 4 - ((P * cornerP0).trace).re
  set pm : ℝ := ((P * cornerPmm).trace).re
  have hcmmH : cornerPmmᴴ = cornerPmm := by
    ext x y; simp only [Matrix.conjTranspose_apply, cornerPmm, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  have hcmm2 : cornerPmm * cornerPmm = cornerPmm := by
    ext x y; simp only [cornerPmm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
    split_ifs <;> simp
  have hpm_eq : pm = h - δ := by
    have hZ := hc0.2.2.2.2.1
    have hC : (P * pauliSiteN 4 0 3).trace + (P * pauliSiteN 4 1 3).trace =
        2 * (P * cornerP0).trace - 2 * (P * cornerPmm).trace := by
      rw [← Matrix.trace_add, ← mul_add, hZ, mul_smul_comm, Matrix.trace_smul, smul_eq_mul,
        mul_sub, Matrix.trace_sub]; ring
    have hre := congrArg Complex.re hC
    simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero] at hre
    dsimp only [pm, h, s, m, δ]; linarith
  -- Diagonal entries of `Q` and `P` are real and nonnegative
  have hQ_diag_nn : ∀ x : Q4, 0 ≤ (Q x x).re ∧ (Q x x).im = 0 := by
    intro x
    have hxx : Q x x = ∑ z : Q4, star (Q z x) * Q z x := by
      have h := congr_fun (congr_fun hQ2 x) x
      rw [Matrix.mul_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun hQH x) z
      rw [Matrix.conjTranspose_apply] at hzx
      rw [← hzx]
    rw [hxx]
    have hC : (∑ z : Q4, star (Q z x) * Q z x) = ((∑ z : Q4, ‖Q z x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, rfl⟩
  have hQ_diag_le1 : ∀ x : Q4, (Q x x).re ≤ 1 := by
    intro x
    have h1mQ2 : (1 - Q) * (1 - Q) = 1 - Q := by
      calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
        _ = 1 - Q := by rw [hQ2]; abel
    have h1mQH : (1 - Q)ᴴ = 1 - Q := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hQH]
    have hxx : (1 - Q) x x = ∑ z : Q4, star ((1 - Q) z x) * (1 - Q) z x := by
      have h := congr_fun (congr_fun h1mQ2 x) x
      rw [Matrix.mul_apply] at h; rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun h1mQH x) z
      rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
    have hC : (∑ z : Q4, star ((1 - Q) z x) * (1 - Q) z x) =
        ((∑ z : Q4, ‖(1 - Q) z x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hre := congrArg Complex.re (hxx.trans hC)
    rw [Matrix.sub_apply, Matrix.one_apply_eq, Complex.sub_re, Complex.one_re,
      Complex.ofReal_re] at hre
    have hnn : 0 ≤ ∑ z : Q4, ‖(1 - Q) z x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith
  have hQ_minor : ∀ x y : Q4, ‖Q x y‖ ^ 2 ≤ (Q x x).re * (Q y y).re := by
    intro x y
    have hxy : Q x y = ∑ z : Q4, star (Q z x) * Q z y := by
      have h := congr_fun (congr_fun hQ2 x) y
      rw [Matrix.mul_apply] at h; rw [← h]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hzx := congr_fun (congr_fun hQH x) z
      rw [Matrix.conjTranspose_apply] at hzx; rw [← hzx]
    have hxx : (Q x x).re = ∑ z : Q4, ‖Q z x‖ ^ 2 := by
      have h := congr_fun (congr_fun hQ2 x) x
      rw [Matrix.mul_apply] at h
      have h1 : Q x x = ((∑ z : Q4, ‖Q z x‖ ^ 2 : ℝ) : ℂ) := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hzx := congr_fun (congr_fun hQH x) z
        rw [Matrix.conjTranspose_apply] at hzx
        rw [← hzx, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re]
    have hyy : (Q y y).re = ∑ z : Q4, ‖Q z y‖ ^ 2 := by
      have h := congr_fun (congr_fun hQ2 y) y
      rw [Matrix.mul_apply] at h
      have h1 : Q y y = ((∑ z : Q4, ‖Q z y‖ ^ 2 : ℝ) : ℂ) := by
        rw [← h, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hzy := congr_fun (congr_fun hQH y) z
        rw [Matrix.conjTranspose_apply] at hzy
        rw [← hzy, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [h1, Complex.ofReal_re]
    rw [hxy, hxx, hyy]
    have h1 : ‖∑ z : Q4, star (Q z x) * Q z y‖ ≤ ∑ z : Q4, ‖Q z x‖ * ‖Q z y‖ := by
      calc ‖∑ z : Q4, star (Q z x) * Q z y‖
          ≤ ∑ z : Q4, ‖star (Q z x) * Q z y‖ := norm_sum_le _ _
        _ = ∑ z : Q4, ‖Q z x‖ * ‖Q z y‖ :=
            Finset.sum_congr rfl fun z _ => by rw [norm_mul, norm_star]
    have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z => ‖Q z x‖) (fun z => ‖Q z y‖)
    have hsq := mul_self_le_mul_self (norm_nonneg _) h1
    have hsq' : ‖∑ z : Q4, star (Q z x) * Q z y‖ ^ 2 ≤ (∑ z : Q4, ‖Q z x‖ * ‖Q z y‖) ^ 2 := by
      simpa [sq] using hsq
    exact le_trans hsq' h2
  -- Traces of blocks of `Q`: `q00 = 4 - δ`, `q11 + q22 + q33 = δ`, `q33 ≤ pm = h - δ`
  set q00 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isCore x = true), (Q x x).re
  set q11 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk01 x = true), (Q x x).re
  set q22 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk10 x = true), (Q x x).re
  set q33 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true), (Q x x).re
  have hq00_eq : q00 = 4 - δ := by
    have htr : ((Q * cornerP0).trace).re = q00 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerP0, Complex.re_sum]
      rw [show q00 = ∑ x : Q4, if isCore x = true then (Q x x).re else 0 by
        dsimp only [q00]; rw [Finset.sum_filter]]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [Matrix.diagonal_apply_eq, isCore, Bool.and_eq_true, Bool.not_eq_true']
        split_ifs <;> simp
      · intro y _ hy; simp [hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    dsimp only [δ]; rw [← hQP0_tr, htr]; ring
  have hq_sum : q00 + q11 + q22 + q33 = 4 := by
    have h4 : (Q.trace).re = 4 := by rw [hQtr]; rfl
    rw [Matrix.trace, Complex.re_sum] at h4
    simp only [Matrix.diag_apply] at h4
    have hpart : ∑ x : Q4, (Q x x).re = q00 + q11 + q22 + q33 := by
      dsimp only [q00, q11, q22, q33]
      simp only [Finset.sum_filter]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [isCore, isBlk01, isBlk10, isBlk11]
      have hquad : ∀ (a b : Bool) (r : ℝ), r =
          (if (!a && !b) = true then r else 0) + (if (!a && b) = true then r else 0) +
          (if (a && !b) = true then r else 0) + (if (a && b) = true then r else 0) := by
        intro a b r; cases a <;> cases b <;> simp
      exact hquad (x 0) (x 1) (Q x x).re
    linarith
  have hq_ext_sum : q11 + q22 + q33 = δ := by linarith [hq00_eq, hq_sum]
  have hq11_nn : 0 ≤ q11 := Finset.sum_nonneg fun x _ => (hQ_diag_nn x).1
  have hq22_nn : 0 ≤ q22 := Finset.sum_nonneg fun x _ => (hQ_diag_nn x).1
  have hq33_nn : 0 ≤ q33 := Finset.sum_nonneg fun x _ => (hQ_diag_nn x).1
  have hδ_nn : 0 ≤ δ := by linarith
  -- `pm = q33 + ∑_{isBlk11} |v x|^2 ≥ q33`
  set r1 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk01 x = true), ‖v x‖ ^ 2
  set r2 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk10 x = true), ‖v x‖ ^ 2
  set r3 : ℝ := ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true), ‖v x‖ ^ 2
  have hr1_nn : 0 ≤ r1 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr3_nn : 0 ≤ r3 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr_sum : r1 + r2 + r3 = 1 := by
    dsimp only [r1, r2, r3]
    simp only [Finset.sum_filter]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have h1 : ∑ x : Q4, ‖v x‖ ^ 2 = 1 := hv_unit
    rw [← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hc : isCore x = true
    · have hv0 : v x = 0 := hv_core x hc
      simp only [isCore, isBlk01, isBlk10, isBlk11, Bool.and_eq_true, Bool.not_eq_true'] at hc ⊢
      simp [hc.1, hc.2, hv0]
    · simp only [isCore, isBlk01, isBlk10, isBlk11] at hc ⊢
      have htri : ∀ (a b : Bool) (r : ℝ), ¬(!a && !b) = true →
          (if (!a && b) = true then r else 0) + (if (a && !b) = true then r else 0) +
          (if (a && b) = true then r else 0) = r := by
        intro a b r h; cases a <;> cases b <;> simp_all
      exact htri (x 0) (x 1) (‖v x‖ ^ 2) hc
  have hpm_decomp : pm = q33 + r3 := by
    have hP_eq : P = Q + R := by dsimp only [Q]; abel
    have htr : ((P * cornerPmm).trace).re =
        ∑ x ∈ Finset.univ.filter (fun x : Q4 => isBlk11 x = true), (P x x).re := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, cornerPmm, Complex.re_sum,
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp only [Matrix.diagonal_apply_eq, isBlk11, Bool.and_eq_true]; split_ifs <;> simp
      · intro y _ hy; simp [hy]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    dsimp only [pm]; rw [htr, hP_eq]
    dsimp only [q33, r3]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Matrix.add_apply, Complex.add_re]
    dsimp only [R]
    have hvv : (v x * star (v x)).re = ‖v x‖ ^ 2 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    rw [hvv]
  have hq33_le_pm : q33 ≤ pm := by linarith
  have hr3_le_pm : r3 ≤ pm := by linarith
  have hpm_nn : 0 ≤ pm := by linarith
  have hδ_le_h : δ ≤ h := by linarith [hpm_eq, hpm_nn]
  have hh_nn : 0 ≤ h := by linarith
  -- Decompose `Q - cornerP0 = B + T` where `B = B01 + B02 + B03` and `T = Tdiag + T23 + T13 + T12`
  let B01 : M4 := maskMat (fun x y => (isCore x && isBlk01 y) || (isBlk01 x && isCore y)) Q
  let B02 : M4 := maskMat (fun x y => (isCore x && isBlk10 y) || (isBlk10 x && isCore y)) Q
  let B03 : M4 := maskMat (fun x y => (isCore x && isBlk11 y) || (isBlk11 x && isCore y)) Q
  let B : M4 := B01 + B02 + B03
  let T00 : M4 := maskMat (fun x y => isCore x && isCore y) (Q - cornerP0)
  let Xmat : M4 := maskMat (fun x y => !isCore x && !isCore y) Q
  let T : M4 := T00 + Xmat
  let Tdiag : M4 := maskMat (fun x y => (isCore x && isCore y) || (isBlk01 x && isBlk01 y) ||
    (isBlk10 x && isBlk10 y) || (isBlk11 x && isBlk11 y)) (Q - cornerP0)
  let T23 : M4 := maskMat (fun x y => (isBlk10 x && isBlk11 y) || (isBlk11 x && isBlk10 y)) Q
  let T13 : M4 := maskMat (fun x y => (isBlk01 x && isBlk11 y) || (isBlk11 x && isBlk01 y)) Q
  let T12 : M4 := maskMat (fun x y => (isBlk01 x && isBlk10 y) || (isBlk10 x && isBlk01 y)) Q
  have hQP0_eq : Q - cornerP0 = B + T := by
    ext x y
    simp only [B, B01, B02, B03, T, T00, Xmat, maskMat, Matrix.add_apply, Matrix.sub_apply,
      cornerP0, Matrix.diagonal_apply, isCore, isBlk01, isBlk10, isBlk11]
    exact corner_QP0_entry (x 0) (x 1) (y 0) (y 1) (x = y)
      (fun h => by subst h; exact ⟨rfl, rfl⟩) (Q x y)
  have hT_eq : T = Tdiag + T23 + T13 + T12 := by
    ext x y
    simp only [T, T00, Xmat, Tdiag, T23, T13, T12, maskMat, Matrix.add_apply, Matrix.sub_apply,
      cornerP0, Matrix.diagonal_apply, isCore, isBlk01, isBlk10, isBlk11]
    exact corner_T_entry (x 0) (x 1) (y 0) (y 1) (x = y)
      (fun h => by subst h; exact ⟨rfl, rfl⟩) (Q x y)
  -- Frobenius norm identities: `λ = hsNormSq Xmat ≤ δ^2`, `hsNormSq B01 + hsNormSq B02 + hsNormSq B03 = 2(δ - λ)`, `hsNormSq T = 2λ`
  set lam : ℝ := hsNormSq Xmat
  have hlam_nn : 0 ≤ lam := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlam_le : lam ≤ δ ^ 2 := by
    dsimp only [lam, hsNormSq, Xmat, maskMat]
    have hpt : ∀ x y : Q4, ‖if (!isCore x && !isCore y) = true then Q x y else 0‖ ^ 2 ≤
        (if !isCore x = true then (Q x x).re else 0) * (if !isCore y = true then (Q y y).re else 0) := by
      intro x y
      by_cases hx : isCore x = false <;> by_cases hy : isCore y = false
      · have hx' : (!decide (isCore x = true)) = true := by simp [hx]
        have hy' : (!decide (isCore y = true)) = true := by simp [hy]
        have hxy' : (!isCore x && !isCore y) = true := by simp [hx, hy]
        simp only [hx', hy', hxy', ↓reduceIte]; exact hQ_minor x y
      · simp [hx, hy]
      · simp [hx, hy]
      · simp [hx, hy]
    calc ∑ x : Q4, ∑ y : Q4, ‖if (!isCore x && !isCore y) = true then Q x y else 0‖ ^ 2
        ≤ ∑ x : Q4, ∑ y : Q4,
            (if !isCore x = true then (Q x x).re else 0) * (if !isCore y = true then (Q y y).re else 0) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hpt x y
      _ = (∑ x : Q4, if !isCore x = true then (Q x x).re else 0) ^ 2 := by
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = δ ^ 2 := by
          congr 1
          have h1 : ∑ x : Q4, (if !isCore x = true then (Q x x).re else 0) = q11 + q22 + q33 := by
            dsimp only [q11, q22, q33]; simp only [Finset.sum_filter]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x _ => ?_
            simp only [isCore, isBlk01, isBlk10, isBlk11]
            exact bool_ext_split (x 0) (x 1) (Q x x).re
          linarith [h1, hq_ext_sum]
  -- Off-diagonal block norm squared `n0a := ∑_{isCore x, isBlka y} |Q x y|^2`, so `hsNormSq B0a = 2 n0a`
  have hQ_sym_norm : ∀ x y : Q4, ‖Q x y‖ ^ 2 = ‖Q y x‖ ^ 2 := by
    intro x y
    have h := congr_fun (congr_fun hQH x) y
    rw [Matrix.conjTranspose_apply] at h
    rw [← h, norm_star]
  -- From `Q^2 = Q`, sum over exterior `x` of `(Q x x).re = ∑ y, |Q x y|^2` gives `lam + (hsNormSq B) / 2 = δ`
  have hB_norm_sum : hsNormSq B = hsNormSq B01 + hsNormSq B02 + hsNormSq B03 := by
    unfold hsNormSq
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [B, B01, B02, B03, maskMat, Matrix.add_apply, isCore, isBlk01, isBlk10, isBlk11]
    exact blk_B_sum_norm_sq (x 0) (x 1) (y 0) (y 1) (Q x y)
  have hB_plus_lam : hsNormSq B / 2 + lam = δ := by
    have hQ2_ext : ∑ x : Q4, (if !isCore x = true then (Q x x).re else 0) =
        ∑ x : Q4, ∑ y : Q4, if !isCore x = true then ‖Q x y‖ ^ 2 else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hcx : isCore x = true
      · simp [hcx]
      · have hcf : isCore x = false := Bool.eq_false_iff.mpr hcx
        have hnt : (!decide (isCore x = true)) = true := by simp [hcf]
        simp only [hnt, ↓reduceIte]
        have h := congr_fun (congr_fun hQ2 x) x
        rw [Matrix.mul_apply] at h
        have hC : Q x x = ((∑ y : Q4, ‖Q x y‖ ^ 2 : ℝ) : ℂ) := by
          rw [← h, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hyx := congr_fun (congr_fun hQH y) x
          rw [Matrix.conjTranspose_apply] at hyx
          rw [← hyx, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hC, Complex.ofReal_re]
    have hLHS : ∑ x : Q4, (if !isCore x = true then (Q x x).re else 0) = δ := by
      have h1 : ∑ x : Q4, (if !isCore x = true then (Q x x).re else 0) = q11 + q22 + q33 := by
        dsimp only [q11, q22, q33]; simp only [Finset.sum_filter]
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [isCore, isBlk01, isBlk10, isBlk11]
        exact bool_ext_split (x 0) (x 1) (Q x x).re
      linarith [h1, hq_ext_sum]
    have hB_half : hsNormSq B = 2 * ∑ x : Q4, ∑ y : Q4,
        if (!isCore x && isCore y) = true then ‖Q x y‖ ^ 2 else 0 := by
      have hsplit : hsNormSq B =
          (∑ x : Q4, ∑ y : Q4, if (!isCore x && isCore y) = true then ‖Q x y‖ ^ 2 else 0) +
          (∑ x : Q4, ∑ y : Q4, if (isCore x && !isCore y) = true then ‖Q x y‖ ^ 2 else 0) := by
        unfold hsNormSq
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp only [B, B01, B02, B03, maskMat, Matrix.add_apply, isCore, isBlk01, isBlk10, isBlk11]
        exact blk_B_split_norm_sq (x 0) (x 1) (y 0) (y 1) (Q x y)
      have hswap : (∑ x : Q4, ∑ y : Q4, if (isCore x && !isCore y) = true then ‖Q x y‖ ^ 2 else 0) =
          ∑ x : Q4, ∑ y : Q4, if (!isCore x && isCore y) = true then ‖Q x y‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : (!isCore x && isCore y) = true
        · have h2 : (isCore y && !isCore x) = true := by simpa [Bool.and_comm] using h1
          simp [h1, h2, hQ_sym_norm]
        · have h2 : (isCore y && !isCore x) ≠ true := by simpa [Bool.and_comm] using h1
          simp [h1, h2]
      linarith
    have hRHS : ∑ x : Q4, ∑ y : Q4, (if !isCore x = true then ‖Q x y‖ ^ 2 else 0) =
        (∑ x : Q4, ∑ y : Q4, if (!isCore x && isCore y) = true then ‖Q x y‖ ^ 2 else 0) + lam := by
      dsimp only [lam, hsNormSq, Xmat, maskMat]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      exact bool_not_core_split (isCore x) (isCore y) (Q x y)
    linarith [hQ2_ext, hLHS, hRHS, hB_half]
  -- `hsNormSq (Q - cornerP0) = 2δ` and `hsNormSq T = 2λ`
  have hQP0_norm : hsNormSq (Q - cornerP0) = 2 * δ := by
    rw [hsNormSq_eq_trace_re (Q - cornerP0)]
    have htr : ((Q - cornerP0)ᴴ * (Q - cornerP0)).trace = 8 - 2 * (P * cornerP0).trace := by
      rw [Matrix.conjTranspose_sub, hQH, hc0.1, sub_mul, mul_sub Q Q cornerP0,
        mul_sub cornerP0 Q cornerP0, hQ2, hc0.2.1,
        Matrix.trace_sub (Q - Q * cornerP0), Matrix.trace_sub Q, Matrix.trace_sub (cornerP0 * Q),
        hQtr, hc0.2.2.1, Matrix.trace_mul_comm cornerP0 Q, hQP0_tr]; ring
    rw [htr, Complex.sub_re]
    have h8 : ((8 : ℂ)).re = 8 := rfl
    have h2 : (2 * (P * cornerP0).trace).re = 2 * ((P * cornerP0).trace).re := by
      simp [Complex.mul_re]
    rw [h8, h2]; dsimp only [δ]; ring
  have hT_norm : hsNormSq T = 2 * lam := by
    have hsplit : hsNormSq (Q - cornerP0) = hsNormSq B + hsNormSq T := by
      rw [hQP0_eq]; unfold hsNormSq
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [B, B01, B02, B03, T, T00, Xmat, maskMat, Matrix.add_apply,
        isCore, isBlk01, isBlk10, isBlk11]
      exact blk_BT_norm_sq (x 0) (x 1) (y 0) (y 1) (Q x y) ((Q - cornerP0) x y)
    linarith [hQP0_norm, hsplit, hB_plus_lam]
  -- Bound `w = hsNormSq B03 / 2 ≤ min(δ - lam, pm)`
  set w : ℝ := hsNormSq B03 / 2
  have hw_nn : 0 ≤ w := by
    dsimp only [w, hsNormSq]
    exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (by norm_num)
  have hw_le_dlam : w ≤ δ - lam := by
    have h1 : 0 ≤ hsNormSq B01 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have h2 : 0 ≤ hsNormSq B02 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    dsimp only [w]
    linarith [hB_norm_sum, hB_plus_lam, h1, h2]
  have hw_le_pm : w ≤ pm := by
    have hw_eq : hsNormSq B03 = 2 * ∑ x : Q4, ∑ y : Q4,
        if (isBlk11 x && isCore y) = true then ‖Q x y‖ ^ 2 else 0 := by
      have hsplit : hsNormSq B03 =
          (∑ x : Q4, ∑ y : Q4, if (isBlk11 x && isCore y) = true then ‖Q x y‖ ^ 2 else 0) +
          (∑ x : Q4, ∑ y : Q4, if (isCore x && isBlk11 y) = true then ‖Q x y‖ ^ 2 else 0) := by
        unfold hsNormSq; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [B03, maskMat]
        rw [add_comm]
        refine bool_disj_norm_sq (isCore x && isBlk11 y) (isBlk11 x && isCore y) (Q x y) ?_
        rintro ⟨h1, h2⟩
        simp only [isCore, isBlk11, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
        simp [h1.1.1] at h2
      have hswap : (∑ x : Q4, ∑ y : Q4, if (isCore x && isBlk11 y) = true then ‖Q x y‖ ^ 2 else 0) =
          ∑ x : Q4, ∑ y : Q4, if (isBlk11 x && isCore y) = true then ‖Q x y‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : (isBlk11 x && isCore y) = true
        · have h2 : (isCore y && isBlk11 x) = true := by simpa [Bool.and_comm] using h1
          simp [h1, h2, hQ_sym_norm]
        · have h2 : (isCore y && isBlk11 x) ≠ true := by simpa [Bool.and_comm] using h1
          simp [h1, h2]
      linarith
    have hle_q33 : ∑ x : Q4, ∑ y : Q4,
        (if (isBlk11 x && isCore y) = true then ‖Q x y‖ ^ 2 else 0) ≤ q33 := by
      dsimp only [q33]; rw [Finset.sum_filter]
      refine Finset.sum_le_sum fun x _ => ?_
      by_cases hx : isBlk11 x = true
      · simp only [hx, Bool.true_and, ↓reduceIte]
        have h := congr_fun (congr_fun hQ2 x) x
        rw [Matrix.mul_apply] at h
        have hC : Q x x = ((∑ y : Q4, ‖Q x y‖ ^ 2 : ℝ) : ℂ) := by
          rw [← h, Complex.ofReal_sum]
          refine Finset.sum_congr rfl fun y _ => ?_
          have hyx := congr_fun (congr_fun hQH y) x
          rw [Matrix.conjTranspose_apply] at hyx
          rw [← hyx, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [hC, Complex.ofReal_re]
        exact Finset.sum_le_sum fun y _ => by split_ifs <;> [exact le_refl _; exact sq_nonneg _]
      · simp [hx]
    dsimp only [w]
    linarith [hw_eq, hle_q33, hq33_le_pm]
  -- Bounds on `T23, T13, T12` Frobenius norms
  have hT23_13_norm : hsNormSq T23 + hsNormSq T13 ≤ 2 * δ * pm := by
    have hsub : ∀ p : Q4 → Bool, (∀ x, p x = true → isBlk01 x = true ∨ isBlk10 x = true) →
        hsNormSq (maskMat (fun x y => (p x && isBlk11 y) || (isBlk11 x && p y)) Q) ≤
        2 * (∑ x : Q4, if p x = true then (Q x x).re else 0) * q33 := by
      intro p hp
      have hsplit : hsNormSq (maskMat (fun x y => (p x && isBlk11 y) || (isBlk11 x && p y)) Q) =
          (∑ x : Q4, ∑ y : Q4, if (p x && isBlk11 y) = true then ‖Q x y‖ ^ 2 else 0) +
          (∑ x : Q4, ∑ y : Q4, if (isBlk11 x && p y) = true then ‖Q x y‖ ^ 2 else 0) := by
        unfold hsNormSq; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ => ?_
        dsimp only [maskMat]
        refine bool_disj_norm_sq (p x && isBlk11 y) (isBlk11 x && p y) (Q x y) ?_
        rintro ⟨h1, h2⟩
        simp only [Bool.and_eq_true] at h1 h2
        have hpx := hp x h1.1
        simp only [isBlk01, isBlk10, isBlk11, Bool.and_eq_true, Bool.not_eq_true'] at hpx h2
        rcases hpx with ⟨h0, _⟩ | ⟨_, h1'⟩
        · simp [h0] at h2
        · simp [h1'] at h2
      have hswap : (∑ x : Q4, ∑ y : Q4, if (isBlk11 x && p y) = true then ‖Q x y‖ ^ 2 else 0) =
          ∑ x : Q4, ∑ y : Q4, if (p x && isBlk11 y) = true then ‖Q x y‖ ^ 2 else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : (p x && isBlk11 y) = true
        · have h2 : (isBlk11 y && p x) = true := by simpa [Bool.and_comm] using h1
          simp [h1, h2, hQ_sym_norm]
        · have h2 : (isBlk11 y && p x) ≠ true := by simpa [Bool.and_comm] using h1
          simp [h1, h2]
      have hle : (∑ x : Q4, ∑ y : Q4, if (p x && isBlk11 y) = true then ‖Q x y‖ ^ 2 else 0) ≤
          (∑ x : Q4, if p x = true then (Q x x).re else 0) * q33 := by
        dsimp only [q33]; rw [Finset.sum_filter, Finset.sum_mul]
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        by_cases hpx : p x = true <;> by_cases h3y : isBlk11 y = true
        · simp only [hpx, h3y, ↓reduceIte]; exact hQ_minor x y
        · simp [h3y]
        · simp [hpx]
        · simp [h3y]
      linarith
    have h23 := hsub isBlk10 (fun _ hx => Or.inr hx)
    have h13 := hsub isBlk01 (fun _ hx => Or.inl hx)
    have hq10 : (∑ x : Q4, if isBlk10 x = true then (Q x x).re else 0) = q22 := by
      dsimp only [q22]; rw [Finset.sum_filter]
    have hq01 : (∑ x : Q4, if isBlk01 x = true then (Q x x).re else 0) = q11 := by
      dsimp only [q11]; rw [Finset.sum_filter]
    rw [hq10] at h23; rw [hq01] at h13
    have h1 : 2 * (q11 + q22) * q33 ≤ 2 * δ * pm := by nlinarith [hq_ext_sum, hq33_le_pm, hq33_nn]
    linarith
  have hT12_norm : hsNormSq T12 ≤ δ ^ 2 / 2 := by
    have hsplit : hsNormSq T12 =
        (∑ x : Q4, ∑ y : Q4, if (isBlk01 x && isBlk10 y) = true then ‖Q x y‖ ^ 2 else 0) +
        (∑ x : Q4, ∑ y : Q4, if (isBlk10 x && isBlk01 y) = true then ‖Q x y‖ ^ 2 else 0) := by
      unfold hsNormSq; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [T12, maskMat]
      refine bool_disj_norm_sq (isBlk01 x && isBlk10 y) (isBlk10 x && isBlk01 y) (Q x y) ?_
      rintro ⟨h1, h2⟩
      simp only [isBlk01, isBlk10, Bool.and_eq_true, Bool.not_eq_true'] at h1 h2
      simp [h1.1.1] at h2
    have hswap : (∑ x : Q4, ∑ y : Q4, if (isBlk10 x && isBlk01 y) = true then ‖Q x y‖ ^ 2 else 0) =
        ∑ x : Q4, ∑ y : Q4, if (isBlk01 x && isBlk10 y) = true then ‖Q x y‖ ^ 2 else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      by_cases h1 : (isBlk01 x && isBlk10 y) = true
      · have h2 : (isBlk10 y && isBlk01 x) = true := by simpa [Bool.and_comm] using h1
        simp [h1, h2, hQ_sym_norm]
      · have h2 : (isBlk10 y && isBlk01 x) ≠ true := by simpa [Bool.and_comm] using h1
        simp [h1, h2]
    have hle : (∑ x : Q4, ∑ y : Q4, if (isBlk01 x && isBlk10 y) = true then ‖Q x y‖ ^ 2 else 0) ≤
        q11 * q22 := by
      dsimp only [q11, q22]; rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h1 : isBlk01 x = true <;> by_cases h2 : isBlk10 y = true
      · simp only [h1, h2, ↓reduceIte]; exact hQ_minor x y
      · simp [h2]
      · simp [h1]
      · simp [h2]
    have ham : 2 * (q11 * q22) ≤ (q11 + q22) ^ 2 / 2 := by nlinarith [sq_nonneg (q11 - q22)]
    have hq12 : q11 + q22 ≤ δ := by linarith [hq_ext_sum, hq33_nn]
    nlinarith [hsplit, hswap, hle, ham, hq12, hq11_nn, hq22_nn]
  -- Support lemmas for `B01, B02, B03, Tdiag, T23, T13, T12`
  have hS_B01 : ∀ w, isFlip1W w = false → (pauli4 w * B01).trace = 0 :=
    support_flip1 B01 fun x y h => by
      simp only [B01, maskMat, isCore, isBlk01] at h
      split_ifs at h with hm
      · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
      · exact absurd rfl h
  have hS_B02 : ∀ w, isFlip0W w = false → (pauli4 w * B02).trace = 0 :=
    support_flip0 B02 fun x y h => by
      simp only [B02, maskMat, isCore, isBlk10] at h
      split_ifs at h with hm
      · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
      · exact absurd rfl h
  have hS_B03 : ∀ w, isFlip01W w = false → (pauli4 w * B03).trace = 0 :=
    support_flip01 B03 fun x y h => by
      simp only [B03, maskMat, isCore, isBlk11] at h
      split_ifs at h with hm
      · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
      · exact absurd rfl h
  have hS_T23 : ∀ w, isFlip1W w = false → (pauli4 w * T23).trace = 0 :=
    support_flip1 T23 fun x y h => by
      simp only [T23, maskMat, isBlk10, isBlk11] at h
      split_ifs at h with hm
      · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
      · exact absurd rfl h
  have hS_T13 : ∀ w, isFlip0W w = false → (pauli4 w * T13).trace = 0 :=
    support_flip0 T13 fun x y h => by
      simp only [T13, maskMat, isBlk01, isBlk11] at h
      split_ifs at h with hm
      · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
      · exact absurd rfl h
  have hS_T12 : ∀ w, isFlip01W w = false → (pauli4 w * T12).trace = 0 :=
    support_flip01 T12 fun x y h => by
      simp only [T12, maskMat, isBlk01, isBlk10] at h
      split_ifs at h with hm
      · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
      · exact absurd rfl h
  have hS_Tdiag : ∀ w, (isFlip1W w = true ∨ isFlip0W w = true ∨ isFlip01W w = true) →
      (pauli4 w * Tdiag).trace = 0 :=
    support_diag Tdiag fun x y h => by
      simp only [Tdiag, maskMat, isCore, isBlk01, isBlk10, isBlk11] at h
      split_ifs at h with hm
      · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
      · exact absurd rfl h
  -- Mutual disjointness of `isFlip1W`, `isFlip0W`, `isFlip01W`
  have hdisj_W : ∀ w : W4,
      ¬(isFlip1W w = true ∧ isFlip0W w = true) ∧
      ¬(isFlip1W w = true ∧ isFlip01W w = true) ∧
      ¬(isFlip0W w = true ∧ isFlip01W w = true) := by
    intro w; unfold isFlip1W isFlip0W isFlip01W
    generalize w 0 = a; generalize w 1 = b; fin_cases a <;> fin_cases b <;> decide
  -- Projected `B` energy and `B`-`T` cross-term bound for any `S ∈ {S4, Sodd}`
  have hBT_sector : ∀ S : Finset W4,
      (∀ (k : Fin 4) (w : W4), w ∈ S → (w k = 0 ∨ w k = 3) →
        Function.update w k (if w k = 0 then 3 else 0) ∉ S) →
      pauliEnergy S B ≤ 16 * (h - lam) ∧
      pauliEnergy S (B + T) ≤
        pauliEnergy S B + pauliEnergy S T + 16 * ((11 / 8 : ℝ) * h * Real.sqrt h) := by
    intro S hS
    -- Half-energy on `B01, B02, T23, T13`
    have hE_B01 : pauliEnergy S B01 ≤ 8 * hsNormSq B01 :=
      half_energy_single_flip B01 0 false (fun x y h => by
        simp only [B01, maskMat, isCore, isBlk01] at h
        split_ifs at h with hm
        · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
        · exact absurd rfl h)
        S (hS 0)
    have hE_B02 : pauliEnergy S B02 ≤ 8 * hsNormSq B02 :=
      half_energy_single_flip B02 1 false (fun x y h => by
        simp only [B02, maskMat, isCore, isBlk10] at h
        split_ifs at h with hm
        · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
        · exact absurd rfl h)
        S (hS 1)
    have hE_B03 : pauliEnergy S B03 ≤ 16 * hsNormSq B03 := pauliEnergy_le_univ S B03
    have hE_T23 : pauliEnergy S T23 ≤ 8 * hsNormSq T23 :=
      half_energy_single_flip T23 0 true (fun x y h => by
        simp only [T23, maskMat, isBlk10, isBlk11] at h
        split_ifs at h with hm
        · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
        · exact absurd rfl h)
        S (hS 0)
    have hE_T13 : pauliEnergy S T13 ≤ 8 * hsNormSq T13 :=
      half_energy_single_flip T13 1 true (fun x y h => by
        simp only [T13, maskMat, isBlk01, isBlk11] at h
        split_ifs at h with hm
        · clear h; revert hm; cases x 0 <;> cases x 1 <;> cases y 0 <;> cases y 1 <;> decide
        · exact absurd rfl h)
        S (hS 1)
    have hE_T12 : pauliEnergy S T12 ≤ 16 * hsNormSq T12 := pauliEnergy_le_univ S T12
    -- Orthogonality of `B01, B02, B03` on `S`
    have hEB_eq : pauliEnergy S B = pauliEnergy S B01 + pauliEnergy S B02 + pauliEnergy S B03 := by
      unfold pauliEnergy
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hadd : (pauli4 w * B).trace =
          (pauli4 w * B01).trace + (pauli4 w * B02).trace + (pauli4 w * B03).trace := by
        dsimp only [B]; simp only [mul_add, Matrix.trace_add]
      rw [hadd]
      by_cases h1 : isFlip1W w = true
      · have h2 : isFlip0W w = false := Bool.eq_false_iff.mpr fun h => (hdisj_W w).1 ⟨h1, h⟩
        have h3 : isFlip01W w = false := Bool.eq_false_iff.mpr fun h => (hdisj_W w).2.1 ⟨h1, h⟩
        rw [hS_B02 w h2, hS_B03 w h3]; simp
      · have h1f : isFlip1W w = false := Bool.eq_false_iff.mpr h1
        by_cases h2 : isFlip0W w = true
        · have h3 : isFlip01W w = false := Bool.eq_false_iff.mpr fun h => (hdisj_W w).2.2 ⟨h2, h⟩
          rw [hS_B01 w h1f, hS_B03 w h3]; simp
        · have h2f : isFlip0W w = false := Bool.eq_false_iff.mpr h2
          rw [hS_B01 w h1f, hS_B02 w h2f]; simp
    have hEB_le : pauliEnergy S B ≤ 16 * (h - lam) := by
      have h1 : pauliEnergy S B ≤ 8 * (hsNormSq B01 + hsNormSq B02) + 16 * hsNormSq B03 := by
        linarith [hEB_eq, hE_B01, hE_B02, hE_B03]
      have h2 : 8 * (hsNormSq B01 + hsNormSq B02) + 16 * hsNormSq B03 =
          16 * (δ - lam + w) := by
        dsimp only [w]; linarith [hB_norm_sum, hB_plus_lam]
      linarith [h1, h2, hw_le_pm, hpm_eq]
    -- Orthogonality of `Tdiag, T23, T13, T12` and cross term `B` vs `T`
    have hEBT_le : pauliEnergy S (B + T) ≤
        pauliEnergy S B + pauliEnergy S T + 16 * ((11 / 8 : ℝ) * h * Real.sqrt h) := by
      have hpt : ∀ w ∈ S, ‖(pauli4 w * (B + T)).trace‖ ^ 2 ≤
          ‖(pauli4 w * B).trace‖ ^ 2 + ‖(pauli4 w * T).trace‖ ^ 2 +
          2 * (‖(pauli4 w * B01).trace‖ * ‖(pauli4 w * T23).trace‖ +
               ‖(pauli4 w * B02).trace‖ * ‖(pauli4 w * T13).trace‖ +
               ‖(pauli4 w * B03).trace‖ * ‖(pauli4 w * T12).trace‖) := by
        intro w _
        have hB_w : (pauli4 w * B).trace =
            (pauli4 w * B01).trace + (pauli4 w * B02).trace + (pauli4 w * B03).trace := by
          dsimp only [B]; simp only [mul_add, Matrix.trace_add]
        have hT_w : (pauli4 w * T).trace =
            (pauli4 w * Tdiag).trace + (pauli4 w * T23).trace +
            (pauli4 w * T13).trace + (pauli4 w * T12).trace := by
          rw [hT_eq]; simp only [mul_add, Matrix.trace_add]
        rw [mul_add, Matrix.trace_add, hB_w, hT_w]
        by_cases h1 : isFlip1W w = true
        · have h2 : isFlip0W w = false := Bool.eq_false_iff.mpr fun h => (hdisj_W w).1 ⟨h1, h⟩
          have h3 : isFlip01W w = false := Bool.eq_false_iff.mpr fun h => (hdisj_W w).2.1 ⟨h1, h⟩
          rw [hS_B02 w h2, hS_B03 w h3, hS_T13 w h2, hS_T12 w h3, hS_Tdiag w (Or.inl h1)]
          simp only [add_zero, zero_add, norm_zero, mul_zero]
          have htri := norm_add_le (pauli4 w * B01).trace (pauli4 w * T23).trace
          have hsq := mul_self_le_mul_self (norm_nonneg _) htri
          nlinarith [hsq]
        · have h1f : isFlip1W w = false := Bool.eq_false_iff.mpr h1
          by_cases h2 : isFlip0W w = true
          · have h3 : isFlip01W w = false := Bool.eq_false_iff.mpr fun h => (hdisj_W w).2.2 ⟨h2, h⟩
            rw [hS_B01 w h1f, hS_B03 w h3, hS_T23 w h1f, hS_T12 w h3, hS_Tdiag w (Or.inr (Or.inl h2))]
            simp only [add_zero, zero_add, norm_zero, mul_zero]
            have htri := norm_add_le (pauli4 w * B02).trace (pauli4 w * T13).trace
            have hsq := mul_self_le_mul_self (norm_nonneg _) htri
            nlinarith [hsq]
          · have h2f : isFlip0W w = false := Bool.eq_false_iff.mpr h2
            by_cases h3 : isFlip01W w = true
            · rw [hS_B01 w h1f, hS_B02 w h2f, hS_T23 w h1f, hS_T13 w h2f,
                hS_Tdiag w (Or.inr (Or.inr h3))]
              simp only [add_zero, zero_add, norm_zero, mul_zero]
              have htri := norm_add_le (pauli4 w * B03).trace (pauli4 w * T12).trace
              have hsq := mul_self_le_mul_self (norm_nonneg _) htri
              nlinarith [hsq]
            · have h3f : isFlip01W w = false := Bool.eq_false_iff.mpr h3
              rw [hS_B01 w h1f, hS_B02 w h2f, hS_B03 w h3f,
                hS_T23 w h1f, hS_T13 w h2f, hS_T12 w h3f]
              simp
      have hsum := Finset.sum_le_sum hpt
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      -- Cauchy-Schwarz on single-flip cross term and double-flip cross term
      have hcs1 : ∑ w ∈ S, ‖(pauli4 w * B01).trace‖ * ‖(pauli4 w * T23).trace‖ ≤
          Real.sqrt (pauliEnergy S B01 * pauliEnergy S T23) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
      have hcs2 : ∑ w ∈ S, ‖(pauli4 w * B02).trace‖ * ‖(pauli4 w * T13).trace‖ ≤
          Real.sqrt (pauliEnergy S B02 * pauliEnergy S T13) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
      have hcs3 : ∑ w ∈ S, ‖(pauli4 w * B03).trace‖ * ‖(pauli4 w * T12).trace‖ ≤
          Real.sqrt (pauliEnergy S B03 * pauliEnergy S T12) := by
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq S _ _)
      -- Combine `√(a1 b1) + √(a2 b2) ≤ √((a1 + a2)(b1 + b2))`
      have hcs12 : Real.sqrt (pauliEnergy S B01 * pauliEnergy S T23) +
          Real.sqrt (pauliEnergy S B02 * pauliEnergy S T13) ≤
          Real.sqrt ((pauliEnergy S B01 + pauliEnergy S B02) *
                     (pauliEnergy S T23 + pauliEnergy S T13)) :=
        sqrt_mul_add_sqrt_mul_le _ _ _ _ (pauliEnergy_nonneg _ _) (pauliEnergy_nonneg _ _)
          (pauliEnergy_nonneg _ _) (pauliEnergy_nonneg _ _)
      have hsingle_prod : (pauliEnergy S B01 + pauliEnergy S B02) *
          (pauliEnergy S T23 + pauliEnergy S T13) ≤
          (16 * (δ - w)) * (16 * (δ * pm)) := by
        have hB12 : pauliEnergy S B01 + pauliEnergy S B02 ≤ 16 * (δ - w) := by
          have : 8 * (hsNormSq B01 + hsNormSq B02) = 16 * (δ - lam - w) := by
            dsimp only [w]; linarith [hB_norm_sum, hB_plus_lam]
          linarith [hE_B01, hE_B02, this, hlam_nn]
        have hT12' : pauliEnergy S T23 + pauliEnergy S T13 ≤ 16 * (δ * pm) := by
          linarith [hE_T23, hE_T13, hT23_13_norm]
        exact mul_le_mul hB12 hT12' (add_nonneg (pauliEnergy_nonneg _ _) (pauliEnergy_nonneg _ _))
          (by linarith [hw_le_dlam, hlam_nn])
      have hdouble_prod : pauliEnergy S B03 * pauliEnergy S T12 ≤ (32 * w) * (8 * δ ^ 2) := by
        have h1 : pauliEnergy S B03 ≤ 32 * w := by dsimp only [w]; linarith [hE_B03]
        have h2 : pauliEnergy S T12 ≤ 8 * δ ^ 2 := by linarith [hE_T12, hT12_norm]
        exact mul_le_mul h1 h2 (pauliEnergy_nonneg _ _) (by linarith)
      have hrt1 : Real.sqrt ((16 * (δ - w)) * (16 * (δ * pm))) =
          16 * Real.sqrt ((δ - w) * δ * pm) := by
        rw [show (16 * (δ - w)) * (16 * (δ * pm)) = (16 * 16) * ((δ - w) * δ * pm) by ring,
          Real.sqrt_mul (by norm_num), show Real.sqrt (16 * 16) = 16 by norm_num]
      have hrt2 : Real.sqrt ((32 * w) * (8 * δ ^ 2)) = 16 * (δ * Real.sqrt w) := by
        rw [show (32 * w) * (8 * δ ^ 2) = (16 * δ) ^ 2 * w by ring,
          Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        ring
      have hct := cross_term_bound h δ w hh_nn hδ_nn hδ_le_h hw_nn (by linarith [hw_le_pm, hpm_eq])
        (by linarith [hw_le_dlam, hlam_nn])
      rw [← hpm_eq] at hct
      have h1_le := le_trans hcs12 (le_trans (Real.sqrt_le_sqrt hsingle_prod) (le_of_eq hrt1))
      have h2_le := le_trans hcs3 (le_trans (Real.sqrt_le_sqrt hdouble_prod) (le_of_eq hrt2))
      unfold pauliEnergy
      linarith [hsum, hcs1, hcs2, h1_le, h2_le, hct]
    exact ⟨hEB_le, hEBT_le⟩
  -- Apply `hBT_sector` to `S4` and `Sodd`
  let S4 := Finset.univ.filter (fun w : W4 => pauliWeight w = 4)
  let Sodd := Finset.univ.filter (fun w : W4 => Odd (pauliWeight w))
  have hBT4 := hBT_sector S4 S4_flipZ_not_mem
  have hBTo := hBT_sector Sodd Sodd_flipZ_not_mem
  -- Bound `pauliEnergy S4 T ≤ 32 * lam`
  have hET4 : pauliEnergy S4 T ≤ 32 * lam := by
    have := pauliEnergy_le_univ S4 T; linarith [hT_norm]
  -- Bound `pauliEnergy Sodd T ≤ 16 * (lam + δ * pm)` via `spinFlipN 4`
  have hETo : pauliEnergy Sodd T ≤ 16 * (lam + δ * pm) :=
    parity_corner_odd_T_bound Q hQH hQ2 hc0.1 δ pm q00 q33 hδ_nn hq00_eq hq33_le_pm rfl rfl hT_norm
  -- Combine `hBT4, hET4, hBTo, hETo` to get sector-resolved `Q - P₀` bounds!
  have hE_all : ∀ S : Finset W4, Real.sqrt (pauliEnergy S (Q - cornerP0)) ≤ E := by
    intro S
    have h1 : pauliEnergy S (Q - cornerP0) ≤ 32 * h := by
      have := pauliEnergy_le_univ S (Q - cornerP0); linarith [hQP0_norm, hδ_le_h]
    have hE_eq : E = Real.sqrt (32 * h) := by
      dsimp only [E]
      rw [show (32 : ℝ) * h = 16 * (2 * h) by ring, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16),
        show Real.sqrt 16 = 4 by norm_num]
    rw [hE_eq]; exact Real.sqrt_le_sqrt h1
  have hE4_bound : Real.sqrt (pauliEnergy S4 (Q - cornerP0)) ≤ E4 := by
    refine le_min (hE_all S4) ?_
    rw [hQP0_eq]
    have h1 : pauliEnergy S4 (B + T) ≤ 16 * (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h) := by
      have hlam_h2 : lam ≤ h ^ 2 := le_trans hlam_le (by nlinarith)
      linarith [hBT4.1, hBT4.2, hET4, hlam_h2]
    have h4eq : 4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h) =
        Real.sqrt (16 * (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
    rw [h4eq]; exact Real.sqrt_le_sqrt h1
  have hEo_bound : Real.sqrt (pauliEnergy Sodd (Q - cornerP0)) ≤ Eo := by
    refine le_min (hE_all Sodd) ?_
    rw [hQP0_eq]
    have h1 : pauliEnergy Sodd (B + T) ≤
        16 * (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h) := by
      have hδpm : δ * pm ≤ (1 / 4 : ℝ) * h ^ 2 := by
        rw [hpm_eq]; nlinarith [sq_nonneg (δ - h / 2)]
      linarith [hBTo.1, hBTo.2, hETo, hδpm]
    have h4eq : 4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h) =
        Real.sqrt (16 * (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h)) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
    rw [h4eq]; exact Real.sqrt_le_sqrt h1
  -- Section 2: Intrinsic residual one-body bound `A_sec 1 R ≤ B1`
  have hA1R_B1 : A_sec 1 R ≤ B1 :=
    residual_one_body_B1_bound P v hPtr halign hm_ge hm2_nn hm3_nn hv_unit hv_core hQH hQ2
  -- Now finish both the main bound and the `h ≤ 1/4` bound using a shared triangle-inequality helper!
  have hA1_diff : A_sec 1 (P - cornerP0) = z ^ 2 := by
    have halign_diff : ∀ k : Fin 4,
        ((P - cornerP0) * pauliSiteN 4 k 1).trace = 0 ∧
        ((P - cornerP0) * pauliSiteN 4 k 2).trace = 0 := by
      intro k; constructor
      · rw [sub_mul, Matrix.trace_sub, (halign k).1, (hc0.2.2.2.2.2.1 k).1, sub_self]
      · rw [sub_mul, Matrix.trace_sub, (halign k).2, (hc0.2.2.2.2.2.1 k).2, sub_self]
    have hH_diff : (P - cornerP0)ᴴ = P - cornerP0 := by
      rw [Matrix.conjTranspose_sub, hPH, hc0.1]
    have h1 : A_sec 1 (P - cornerP0) = A_secN 4 1 (P - cornerP0) := by
      unfold A_sec A_secN
      exact Finset.sum_congr rfl fun w _ => by
        rw [show pauli4 w = pauliN 4 w from rfl, Matrix.trace_mul_comm]
    rw [h1, A_secN_one_eq_sum_sq (P - cornerP0) hH_diff halign_diff, Fin.sum_univ_four]
    have hre_sub : ∀ k : Fin 4,
        (((P - cornerP0) * pauliSiteN 4 k 3).trace).re =
        m k - ((cornerP0 * pauliSiteN 4 k 3).trace).re := fun k => by
      rw [sub_mul, Matrix.trace_sub, Complex.sub_re]
    simp_rw [hre_sub, hc0.2.2.2.2.2.2.1, hc0.2.2.2.2.2.2.2.1, hc0.2.2.2.2.2.2.2.2.1,
      hc0.2.2.2.2.2.2.2.2.2.1]
    rw [Real.sq_sqrt (by positivity)]; ring
  have hR_eq_sub : R = (P - cornerP0) - (Q - cornerP0) := by simp only [Q]; abel
  -- Triangle inequality helper for any `S ⊆ W4`
  have htri_sub : ∀ (S : Finset W4) (A C : M4),
      Real.sqrt (pauliEnergy S (A - C)) ≤
        Real.sqrt (pauliEnergy S A) + Real.sqrt (pauliEnergy S C) := by
    intro S A C
    have h1 : pauliEnergy S (A - C) ≤
        (Real.sqrt (pauliEnergy S A) + Real.sqrt (pauliEnergy S C)) ^ 2 := by
      have hneg : A - C = A + (-C) := sub_eq_add_neg A C
      rw [hneg]
      have hadd := pauliEnergy_add_le S A (-C)
      have hEneg : pauliEnergy S (-C) = pauliEnergy S C := by
        unfold pauliEnergy; refine Finset.sum_congr rfl fun w _ => by
          rw [mul_neg, Matrix.trace_neg, norm_neg]
      rw [hEneg] at hadd
      rw [add_sq, Real.sq_sqrt (pauliEnergy_nonneg S A), Real.sq_sqrt (pauliEnergy_nonneg S C)]
      rw [Real.sqrt_mul (pauliEnergy_nonneg S A)] at hadd
      linarith
    rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    exact Real.sqrt_le_sqrt h1
  -- Weight-1 bound `A_sec 1 R ≤ (z + E)^2`
  have hA1R_zE : A_sec 1 R ≤ (z + E) ^ 2 := by
    let S1 := Finset.univ.filter (fun w : W4 => pauliWeight w = 1)
    have htri := htri_sub S1 (P - cornerP0) (Q - cornerP0)
    rw [← hR_eq_sub] at htri
    have hP0 : pauliEnergy S1 (P - cornerP0) = z ^ 2 := by simpa [pauliEnergy, A_sec, S1] using hA1_diff
    rw [hP0, Real.sqrt_sq (Real.sqrt_nonneg _)] at htri
    have hle : Real.sqrt (A_sec 1 R) ≤ z + E := by
      have hS1R : pauliEnergy S1 R = A_sec 1 R := by simp only [pauliEnergy, A_sec, S1]
      rw [hS1R] at htri
      linarith [hE_all S1]
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rw [Real.mul_self_sqrt (by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
    simpa [sq] using hsq
  -- General conclusion given upper bounds `e4_ub`, `eo_ub` on `√(pauliEnergy S4 (Q-P₀))`, `√(pauliEnergy Sodd (Q-P₀))`
  have hcombine : ∀ (e4_ub eo_ub : ℝ),
      Real.sqrt (pauliEnergy S4 (Q - cornerP0)) ≤ e4_ub →
      Real.sqrt (pauliEnergy Sodd (Q - cornerP0)) ≤ eo_ub →
      let Uo_ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + eo_ub) ^ 2)
      let U1_ := min 4 (min Uo_ (min B1 ((z + E) ^ 2)))
      max 0 (Real.sqrt (max 1 (9 - U1_ - Uo_ / 2)) - e4_ub) ≤ Real.sqrt (A_sec 4 P) := by
    intro e4_ub eo_ub he4 heo
    dsimp only
    set Uo_ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + eo_ub) ^ 2)
    set U1_ := min 4 (min Uo_ (min B1 ((z + E) ^ 2)))
    have hSodd_eq : ∀ M : M4, pauliEnergy Sodd M = A_sec 1 M + A_sec 3 M := by
      intro M
      let S1 := Finset.univ.filter (fun w : W4 => pauliWeight w = 1)
      let S3 := Finset.univ.filter (fun w : W4 => pauliWeight w = 3)
      have hU : Sodd = S1 ∪ S3 := by
        ext w; simp only [Sodd, S1, S3, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        have hle : pauliWeight w ≤ 4 := le_trans (Finset.card_le_univ _) (by simp)
        constructor
        · rintro ⟨k, hk⟩; omega
        · rintro (h | h) <;> [exact ⟨0, by omega⟩; exact ⟨1, by omega⟩]
      have hdisj : Disjoint S1 S3 := by
        rw [Finset.disjoint_left]; intro w h1 h3
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
      unfold pauliEnergy A_sec; rw [hU, Finset.sum_union hdisj]
    have hP0_3 : A_sec 3 (P - cornerP0) = A_sec 3 P := by
      unfold A_sec; refine Finset.sum_congr rfl fun w hw => ?_
      have h0 : (pauli4 w * cornerP0).trace = 0 := by
        rw [Matrix.trace_mul_comm]
        exact hc0.2.2.2.2.2.2.2.2.2.2.1 w (Or.inl (Finset.mem_filter.mp hw).2)
      rw [mul_sub, Matrix.trace_sub, h0, sub_zero]
    have hP0_4 : A_sec 4 (P - cornerP0) = A_sec 4 P := by
      unfold A_sec; refine Finset.sum_congr rfl fun w hw => ?_
      have h0 : (pauli4 w * cornerP0).trace = 0 := by
        rw [Matrix.trace_mul_comm]
        exact hc0.2.2.2.2.2.2.2.2.2.2.1 w (Or.inr (Finset.mem_filter.mp hw).2)
      rw [mul_sub, Matrix.trace_sub, h0, sub_zero]
    have hOR_Uo : A_sec 1 R + A_sec 3 R ≤ Uo_ := by
      refine le_min hR.2.2.2.2.2.2.1 ?_
      have htri := htri_sub Sodd (P - cornerP0) (Q - cornerP0)
      rw [← hR_eq_sub, hSodd_eq R, hSodd_eq (P - cornerP0), hA1_diff, hP0_3] at htri
      have hle : Real.sqrt (A_sec 1 R + A_sec 3 R) ≤ Real.sqrt (z ^ 2 + A_sec 3 P) + eo_ub := by
        linarith
      have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
      rw [Real.mul_self_sqrt (add_nonneg (by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _))] at hsq
      simpa [sq] using hsq
    have hA1R_U1 : A_sec 1 R ≤ U1_ := by
      have hA3R_nn : 0 ≤ A_sec 3 R := by unfold A_sec; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
      exact le_min hR.2.2.2.2.2.1 (le_min (by linarith) (le_min hA1R_B1 hA1R_zE))
    have hA4R_lb : max 1 (9 - U1_ - Uo_ / 2) ≤ A_sec 4 R := by
      apply max_le hR.2.2.2.2.2.2.2.2.2
      linarith [hR.2.2.2.2.2.2.2.2.1, hA1R_U1, hOR_Uo]
    have htri4 := htri_sub S4 (P - cornerP0) (Q - cornerP0)
    rw [← hR_eq_sub] at htri4
    have h4L : pauliEnergy S4 R = A_sec 4 R := by simp only [pauliEnergy, A_sec, S4]
    have h4P : pauliEnergy S4 (P - cornerP0) = A_sec 4 P := by
      simpa [pauliEnergy, A_sec, S4] using hP0_4
    rw [h4L, h4P] at htri4
    have hrt_lb : Real.sqrt (max 1 (9 - U1_ - Uo_ / 2)) ≤ Real.sqrt (A_sec 4 R) :=
      Real.sqrt_le_sqrt hA4R_lb
    exact max_le (Real.sqrt_nonneg _) (by linarith)
  refine ⟨hA3_lb, hcombine E4 Eo hE4_bound hEo_bound, ?_⟩
  intro hh14
  have htri_b := triangle_E4_Eo_bounds h δ lam hh_nn hh14 hδ_nn hδ_le_h hlam_nn hlam_le
  have hE4_tri : Real.sqrt (pauliEnergy S4 (Q - cornerP0)) ≤
      4 * (Real.sqrt (h - h ^ 2) + Real.sqrt 2 * h) := by
    rw [hQP0_eq]
    have h1 : Real.sqrt (pauliEnergy S4 (B + T)) ≤
        Real.sqrt (pauliEnergy S4 B) + Real.sqrt (pauliEnergy S4 T) := by
      have hadd := pauliEnergy_add_le S4 B T
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt (pauliEnergy_nonneg S4 B), Real.sq_sqrt (pauliEnergy_nonneg S4 T)]
      rw [Real.sqrt_mul (pauliEnergy_nonneg S4 B)] at hadd
      linarith
    have hB_rt : Real.sqrt (pauliEnergy S4 B) ≤ 4 * Real.sqrt (h - lam) := by
      have h4 : 4 * Real.sqrt (h - lam) = Real.sqrt (16 * (h - lam)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
      rw [h4]; exact Real.sqrt_le_sqrt hBT4.1
    have hT_rt : Real.sqrt (pauliEnergy S4 T) ≤ 4 * Real.sqrt (2 * lam) := by
      have h4 : 4 * Real.sqrt (2 * lam) = Real.sqrt (32 * lam) := by
        rw [show (32 : ℝ) * lam = 16 * (2 * lam) by ring,
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
      rw [h4]; exact Real.sqrt_le_sqrt hET4
    linarith [h1, hB_rt, hT_rt, htri_b.1]
  have hEo_tri : Real.sqrt (pauliEnergy Sodd (Q - cornerP0)) ≤
      4 * (Real.sqrt (h - (3 / 4 : ℝ) * h ^ 2) + h) := by
    rw [hQP0_eq]
    have h1 : Real.sqrt (pauliEnergy Sodd (B + T)) ≤
        Real.sqrt (pauliEnergy Sodd B) + Real.sqrt (pauliEnergy Sodd T) := by
      have hadd := pauliEnergy_add_le Sodd B T
      rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
      refine Real.sqrt_le_sqrt ?_
      rw [add_sq, Real.sq_sqrt (pauliEnergy_nonneg Sodd B), Real.sq_sqrt (pauliEnergy_nonneg Sodd T)]
      rw [Real.sqrt_mul (pauliEnergy_nonneg Sodd B)] at hadd
      linarith
    have hB_rt : Real.sqrt (pauliEnergy Sodd B) ≤ 4 * Real.sqrt (h - lam) := by
      have h4 : 4 * Real.sqrt (h - lam) = Real.sqrt (16 * (h - lam)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
      rw [h4]; exact Real.sqrt_le_sqrt hBTo.1
    have hT_rt : Real.sqrt (pauliEnergy Sodd T) ≤ 4 * Real.sqrt (lam + δ * (h - δ)) := by
      have h4 : 4 * Real.sqrt (lam + δ * (h - δ)) = Real.sqrt (16 * (lam + δ * (h - δ))) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), show Real.sqrt 16 = 4 by norm_num]
      rw [h4, ← hpm_eq]; exact Real.sqrt_le_sqrt hETo
    linarith [h1, hB_rt, hT_rt, htri_b.2]
  exact hcombine _ _ (le_min hE4_bound hE4_tri) (le_min hEo_bound hEo_tri)

/-- **Permuted Theorem 1 (Arbitrary site permutation `σ : Equiv.Perm (Fin 4)` and sign flip `ε : Fin 4 → Bool`)**:
Allows ordering and signing `m_0 ≥ m_1 ≥ m_2 ≥ m_3 ≥ 0` without loss of generality while
preserving `A_1(P), A_3(P), A_4(P)`. -/
theorem thm1_parity_resolved_corner_permuted (P : M4)
    (hPH : Pᴴ = P) (hP2 : P * P = P) (hPtr : P.trace = 5)
    (halign : ∀ k : Fin 4, (P * pauliSiteN 4 k 1).trace = 0 ∧ (P * pauliSiteN 4 k 2).trace = 0)
    (σ : Equiv.Perm (Fin 4)) (ε : Fin 4 → Bool)
    (hm_ge : (if ε (σ 0) then -((P * pauliSiteN 4 (σ 0) 3).trace).re else ((P * pauliSiteN 4 (σ 0) 3).trace).re) ≥
             (if ε (σ 1) then -((P * pauliSiteN 4 (σ 1) 3).trace).re else ((P * pauliSiteN 4 (σ 1) 3).trace).re))
    (hm2_nn : 0 ≤ if ε (σ 2) then -((P * pauliSiteN 4 (σ 2) 3).trace).re else ((P * pauliSiteN 4 (σ 2) 3).trace).re)
    (hm3_nn : 0 ≤ if ε (σ 3) then -((P * pauliSiteN 4 (σ 3) 3).trace).re else ((P * pauliSiteN 4 (σ 3) 3).trace).re) :
    let m : Fin 4 → ℝ := fun k =>
      if ε (σ k) then -((P * pauliSiteN 4 (σ k) 3).trace).re else ((P * pauliSiteN 4 (σ k) 3).trace).re
    let s : ℝ := m 0 + m 1
    let h : ℝ := (8 - s) / 2
    let z : ℝ := Real.sqrt ((m 0 - 4) ^ 2 + (m 1 - 4) ^ 2 + m 2 ^ 2 + m 3 ^ 2)
    let E : ℝ := 4 * Real.sqrt (2 * h)
    let E4 : ℝ := min E (4 * Real.sqrt (h + h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
    let Eo : ℝ := min E (4 * Real.sqrt (h + (1 / 4 : ℝ) * h ^ 2 + (11 / 8 : ℝ) * h * Real.sqrt h))
    let B1 : ℝ := max ((m 0 - m 1) ^ 2 / 2 + 4 * h + m 2 ^ 2 + m 3 ^ 2)
                      (2 * (4 - m 1) ^ 2 + (m 2 + 2 * h) ^ 2 + (m 3 + 2 * h) ^ 2)
    let Uo : ℝ := min 8 ((Real.sqrt (z ^ 2 + A_sec 3 P) + Eo) ^ 2)
    let U1 : ℝ := min 4 (min Uo (min B1 ((z + E) ^ 2)))
    (max 0 (m 2 - 2 * h) ^ 2 + max 0 (m 3 - 2 * h) ^ 2 ≤ A_sec 3 P) ∧
    (max 0 (Real.sqrt (max 1 (9 - U1 - Uo / 2)) - E4) ≤ Real.sqrt (A_sec 4 P)) := by
  dsimp only
  -- Reindex `P` by `e : Q4 ≃ Q4` sending `x ↦ (fun j => xor (x (σ.symm j)) (ε j))`!
  let e : Q4 ≃ Q4 :=
    { toFun := fun x j => Bool.xor (x (σ.symm j)) (ε j)
      invFun := fun y k => Bool.xor (y (σ k)) (ε (σ k))
      left_inv := fun x => by ext k; simp
      right_inv := fun y => by ext j; simp }
  let P' : M4 := fun x y => P (e x) (e y)
  have hP'H : P'ᴴ = P' := by
    ext x y
    rw [Matrix.conjTranspose_apply]
    dsimp only [P']
    have h := congr_fun (congr_fun hPH (e x)) (e y)
    simpa [Matrix.conjTranspose_apply] using h
  have hP'2 : P' * P' = P' := by
    ext x y
    rw [Matrix.mul_apply]
    dsimp only [P']
    rw [Equiv.sum_comp e (fun z => P (e x) z * P z (e y))]
    have h := congr_fun (congr_fun hP2 (e x)) (e y)
    simpa [Matrix.mul_apply] using h
  have hP'tr : P'.trace = 5 := by
    rw [← hPtr]; simp only [Matrix.trace, Matrix.diag_apply, P']
    exact Equiv.sum_comp e (fun x => P x x)
  have hP'trW' : ∀ w : W4,
      (P' * pauli4 w).trace =
        (∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
        (P * pauli4 (fun j => w (σ.symm j))).trace := by
    intro w
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    dsimp only [P']
    simp only [Finset.mul_sum]
    have h1 : ∀ x y : Q4, pauli4 w y x =
        (∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
        pauli4 (fun j => w (σ.symm j)) (e y) (e x) := by
      intro x y; unfold pauli4
      rw [← Equiv.prod_comp σ (fun j => pauli1 (w (σ.symm j)) (e y j) (e x j)),
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun k _ => ?_
      simp only [Equiv.symm_apply_apply, e, Equiv.coe_fn_mk]
      generalize w k = a; fin_cases a <;> cases ε (σ k) <;> cases y k <;> cases x k <;>
        simp [pauli1]
    trans (∑ x : Q4, ∑ y : Q4, P (e x) (e y) *
      ((∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
       pauli4 (fun j => w (σ.symm j)) (e y) (e x)))
    · exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [h1]
    rw [Equiv.sum_comp e (fun u => ∑ y : Q4, P u (e y) *
      ((∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
       pauli4 (fun j => w (σ.symm j)) (e y) u))]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Equiv.sum_comp e (fun v => P u v *
      ((∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1) *
       pauli4 (fun j => w (σ.symm j)) v u))]
    refine Finset.sum_congr rfl fun v _ => by ring
  have hP'align : ∀ k : Fin 4, (P' * pauliSiteN 4 k 1).trace = 0 ∧ (P' * pauliSiteN 4 k 2).trace = 0 := by
    intro k
    have hupd : ∀ a : Fin 4, (fun j => Function.update (fun _ : Fin 4 => (0 : Fin 4)) k a (σ.symm j)) =
        Function.update (fun _ : Fin 4 => (0 : Fin 4)) (σ k) a := by
      intro a; ext j
      by_cases h : j = σ k
      · subst h; simp
      · have h' : σ.symm j ≠ k := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
        simp [h, h']
    constructor
    · change (P' * pauli4 (Function.update (fun _ => 0) k 1)).trace = 0
      rw [hP'trW', hupd 1]
      change _ * (P * pauliSiteN 4 (σ k) 1).trace = 0
      rw [(halign (σ k)).1, mul_zero]
    · change (P' * pauli4 (Function.update (fun _ => 0) k 2)).trace = 0
      rw [hP'trW', hupd 2]
      change _ * (P * pauliSiteN 4 (σ k) 2).trace = 0
      rw [(halign (σ k)).2, mul_zero]
  have hP'm : ∀ k : Fin 4, ((P' * pauliSiteN 4 k 3).trace).re =
      if ε (σ k) then -((P * pauliSiteN 4 (σ k) 3).trace).re else ((P * pauliSiteN 4 (σ k) 3).trace).re := by
    intro k
    have hupd : (fun j => Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 (σ.symm j)) =
        Function.update (fun _ : Fin 4 => (0 : Fin 4)) (σ k) 3 := by
      ext j; by_cases h : j = σ k
      · subst h; simp
      · have h' : σ.symm j ≠ k := fun hc => h (by rw [← hc, Equiv.apply_symm_apply])
        simp [h, h']
    change ((P' * pauli4 (Function.update (fun _ => 0) k 3)).trace).re = _
    rw [hP'trW', hupd]
    have hprod : (∏ j : Fin 4, if ε (σ j) = true ∧
        (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 2 ∨
         Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 3) then (-1 : ℂ) else 1) =
        if ε (σ k) then (-1 : ℂ) else 1 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k), Function.update_self]
      have hrest : ∏ j ∈ Finset.univ.erase k,
          (if ε (σ j) = true ∧
            (Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 2 ∨
             Function.update (fun _ : Fin 4 => (0 : Fin 4)) k 3 j = 3) then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun j hj => by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]; simp
      rw [hrest, mul_one]; simp
    rw [hprod]
    cases ε (σ k) <;> simp [pauliSiteN] <;> rfl
  have hP'A : ∀ j : ℕ, A_sec j P' = A_sec j P := by
    intro j; unfold A_sec
    let g : W4 ≃ W4 :=
      { toFun := fun w i => w (σ.symm i)
        invFun := fun w k => w (σ k)
        left_inv := fun w => by ext k; simp
        right_inv := fun w => by ext i; simp }
    have hwt : ∀ w : W4, pauliWeight (g w) = pauliWeight w := by
      intro w; unfold pauliWeight
      refine Finset.card_bij (fun i _ => σ.symm i) ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hi ⊢; exact hi
      · intro i1 _ i2 _ h; exact σ.symm.injective h
      · intro k hk; refine ⟨σ k, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g] at hk ⊢; simpa using hk
    refine Finset.sum_bij (fun w _ => g w) ?_ ?_ ?_ ?_
    · intro w hw; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢; rw [hwt, hw]
    · intro w1 _ w2 _ h; exact g.injective h
    · intro w hw; refine ⟨g.symm w, ?_, g.apply_symm_apply w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      have := hwt (g.symm w); rw [g.apply_symm_apply] at this; linarith
    · intro w _
      rw [Matrix.trace_mul_comm (pauli4 w) P', hP'trW' w, Matrix.trace_mul_comm P, norm_mul]
      have hsign_norm : ‖∏ k : Fin 4, if ε (σ k) = true ∧ (w k = 2 ∨ w k = 3) then (-1 : ℂ) else 1‖ = 1 := by
        rw [norm_prod]; refine Finset.prod_eq_one fun k _ => by split_ifs <;> simp
      rw [hsign_norm, one_mul]; rfl
  have hmain := thm1_parity_resolved_corner_bounds P' hP'H hP'2 hP'tr hP'align
    (by rw [hP'm 0, hP'm 1]; exact hm_ge)
    (by rw [hP'm 2]; exact hm2_nn)
    (by rw [hP'm 3]; exact hm3_nn)
  simp only [hP'm, hP'A 3, hP'A 4] at hmain
  exact ⟨hmain.1, hmain.2.1⟩

end

end IsotropicZeroErrorSchmidt.ParityCorner
