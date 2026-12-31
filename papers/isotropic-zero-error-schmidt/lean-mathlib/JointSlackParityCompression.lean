import Mathlib
import SingleSiteNonattainmentCore
import SingleSiteNonattainmentRank23
import JointSlackParitySimplex

/-!
Module 4 (`JointSlackParityCompression`):
Unconditional Lean 4 + Mathlib formalization of the Section 3 corner compression inequalities
of `papers/isotropic-zero-error-schmidt/rank-five-joint-slack-parity/paper.tex`:
- Exact PSD compression `D_P = P₀ - S₀ P S₀ = ((I - P) P₀)ᴴ ((I - P) P₀)` of trace
  `ℓ = ‖(I - S₀) P‖_F²`, giving `|Tr(ZZZ (P - P₀))| ≤ 2 ℓ` (**Eq. (4)**).
- Single-flip four-word compression error bound `‖(P - P₀)_{S₄}‖₂ ≤ (1 + √2) ℓ + 2 √ℓ`
  (**Eq. (5)**).
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap
open IsotropicZeroErrorSchmidt.SingleSiteNonattainment

noncomputable section

namespace IsotropicZeroErrorSchmidt.JointSlackParity

/-! ## Helper Definitions for Section 3 Cube-Corner Compression -/

def Z3_jsp : W3 := fun _ => 3

def uZZX_jsp : W3Pure := fun k => match k with | 0 => 2 | 1 => 2 | 2 => 0
def uZZY_jsp : W3Pure := fun k => match k with | 0 => 2 | 1 => 2 | 2 => 1
def uZXZ_jsp : W3Pure := fun k => match k with | 0 => 2 | 1 => 0 | 2 => 2
def uZYZ_jsp : W3Pure := fun k => match k with | 0 => 2 | 1 => 1 | 2 => 2

def q011_jsp : Q3 := fun k => match k with | 0 => false | 1 => true | 2 => true
def q100_jsp : Q3 := fun k => match k with | 0 => true | 1 => false | 2 => false
def q101_jsp : Q3 := fun k => match k with | 0 => true | 1 => false | 2 => true
def q110_jsp : Q3 := fun k => match k with | 0 => true | 1 => true | 2 => false
def q111_jsp : Q3 := fun k => match k with | 0 => true | 1 => true | 2 => true

lemma q_distinct_jsp :
    q0_3 ≠ q1_3 ∧ q0_3 ≠ q2_3 ∧ q1_3 ≠ q2_3 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := congr_fun h 2; simp [q0_3, q1_3] at this
  · intro h; have := congr_fun h 1; simp [q0_3, q2_3] at this
  · intro h; have := congr_fun h 2; simp [q1_3, q2_3, q0_3] at this

lemma S0_corner_props :
    S0_cornerᴴ = S0_corner ∧ S0_corner * S0_corner = S0_corner ∧ S0_corner.trace = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · ext x y
    simp only [Matrix.conjTranspose_apply, S0_corner, Matrix.of_apply]
    by_cases hxy : y = x
    · subst hxy; simp
    · have hyx : x ≠ y := Ne.symm hxy; simp [hxy, hyx]
  · ext x y
    simp only [S0_corner, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single x]
    · by_cases hxy : x = y
      · subst hxy; by_cases hx : isCorner3 x <;> simp [hx]
      · simp [hxy]
    · intro z _ hzx; simp [Ne.symm hzx]
    · intro h; exact absurd (Finset.mem_univ x) h
  · simp only [Matrix.trace, Matrix.diag_apply, S0_corner, Matrix.of_apply, true_and]
    have hfilt : Finset.univ.filter isCorner3 = {q0_3, q1_3, q2_3} := by
      ext x; simp [isCorner3]
    rw [← Finset.sum_filter, hfilt]
    have ⟨h01, h02, h12⟩ := q_distinct_jsp
    rw [Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
      Finset.sum_singleton]
    norm_num

lemma hsNormSq3_oneSubS0_eq (P : M3) (hPH : Pᴴ = P) (hP2 : P * P = P) :
    hsNormSq3 ((1 - S0_corner) * P) =
      ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (P x x).re := by
  have ⟨hS0H, hS0_2, _⟩ := S0_corner_props
  have h1S0_H : (1 - S0_corner)ᴴ = 1 - S0_corner := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hS0H]
  have h1S0_2 : (1 - S0_corner) * (1 - S0_corner) = 1 - S0_corner := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hS0_2]
    abel
  rw [hsNormSq3_eq_trace_re, Matrix.conjTranspose_mul, hPH, h1S0_H]
  have hmul : P * (1 - S0_corner) * ((1 - S0_corner) * P) =
      P * ((1 - S0_corner) * (1 - S0_corner)) * P := by simp only [Matrix.mul_assoc]
  rw [hmul, h1S0_2, Matrix.trace_mul_cycle, hP2]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
    Matrix.one_apply, S0_corner, Matrix.of_apply]
  have hrow : ∀ x : Q3, ∑ y : Q3, P x y * ((if y = x then (1 : ℂ) else 0) -
      if y = x ∧ isCorner3 y then 1 else 0) = if isCorner3 x then 0 else P x x := fun x => by
    rw [Finset.sum_eq_single x]
    · by_cases hx : isCorner3 x <;> simp [hx]
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ x) h
  simp_rw [hrow]
  rw [Complex.re_sum]
  have hite : ∀ x : Q3, (if isCorner3 x then (0 : ℂ) else P x x).re =
      if ¬isCorner3 x then (P x x).re else 0 := fun x => by
    by_cases hx : isCorner3 x <;> simp [hx]
  simp_rw [hite]
  exact (Finset.sum_filter (fun x => ¬isCorner3 x) (fun x => (P x x).re)).symm

private lemma proj_entry_norm_sq_le (P : M3) (hPH : Pᴴ = P) (hP2 : P * P = P) (x y : Q3) :
    ‖P x y‖ ^ 2 ≤ (P x x).re * (P y y).re := by
  have hmul : P x y = ∑ z : Q3, star (P z x) * P z y := by
    have h := congr_fun (congr_fun hP2 x) y
    rw [← h, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    have hzx := congr_fun (congr_fun hPH x) z
    rw [Matrix.conjTranspose_apply] at hzx
    rw [hzx]
  have hdiag : ∀ a : Q3, (P a a).re = ∑ z : Q3, ‖P z a‖ ^ 2 := fun a => by
    have h := congr_fun (congr_fun hP2 a) a
    have hC : P a a = (∑ z : Q3, ‖P z a‖ ^ 2 : ℝ) := by
      rw [← h, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hza := congr_fun (congr_fun hPH a) z
      rw [Matrix.conjTranspose_apply] at hza
      rw [← hza, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re]
  rw [hmul, hdiag x, hdiag y]
  have h1 : ‖∑ z : Q3, star (P z x) * P z y‖ ≤ ∑ z : Q3, ‖P z x‖ * ‖P z y‖ := by
    calc ‖∑ z : Q3, star (P z x) * P z y‖
        ≤ ∑ z : Q3, ‖star (P z x) * P z y‖ := norm_sum_le _ _
      _ = ∑ z : Q3, ‖P z x‖ * ‖P z y‖ := by
          refine Finset.sum_congr rfl fun z _ => by rw [norm_mul, norm_star]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
  exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun z : Q3 => ‖P z x‖) (fun z : Q3 => ‖P z y‖))

def c_bit2_def (M : M3) : ℂ :=
  M q0_3 q1_3 - M q2_3 q011_jsp - M q100_jsp q101_jsp + M q110_jsp q111_jsp

def c_bit1_def (M : M3) : ℂ :=
  M q0_3 q2_3 - M q1_3 q011_jsp - M q100_jsp q110_jsp + M q101_jsp q111_jsp

private lemma q3_univ_eq :
    (Finset.univ : Finset Q3) =
      {q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp} := by
  ext x
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2
  · left; funext k; fin_cases k <;> simp [q0_3, h0, h1, h2]
  · right; left; funext k; fin_cases k <;> simp [q1_3, q0_3, h0, h1, h2]
  · right; right; left; funext k; fin_cases k <;> simp [q2_3, q0_3, h0, h1, h2]
  · right; right; right; left; funext k; fin_cases k <;> simp [q011_jsp, h0, h1, h2]
  · right; right; right; right; left; funext k; fin_cases k <;> simp [q100_jsp, h0, h1, h2]
  · right; right; right; right; right; left; funext k; fin_cases k <;> simp [q101_jsp, h0, h1, h2]
  · right; right; right; right; right; right; left; funext k; fin_cases k <;> simp [q110_jsp, h0, h1, h2]
  · right; right; right; right; right; right; right; funext k; fin_cases k <;> simp [q111_jsp, h0, h1, h2]

lemma sum_Q3_explicit {α : Type*} [AddCommMonoid α] (f : Q3 → α) :
    ∑ x : Q3, f x =
      f q0_3 + f q1_3 + f q2_3 + f q011_jsp +
      f q100_jsp + f q101_jsp + f q110_jsp + f q111_jsp := by
  rw [q3_univ_eq]
  have hd : q0_3 ∉ ({q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp} : Finset Q3) ∧
      q1_3 ∉ ({q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp} : Finset Q3) ∧
      q2_3 ∉ ({q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp} : Finset Q3) ∧
      q011_jsp ∉ ({q100_jsp, q101_jsp, q110_jsp, q111_jsp} : Finset Q3) ∧
      q100_jsp ∉ ({q101_jsp, q110_jsp, q111_jsp} : Finset Q3) ∧
      q101_jsp ∉ ({q110_jsp, q111_jsp} : Finset Q3) ∧
      q110_jsp ∉ ({q111_jsp} : Finset Q3) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩ <;> try exact ⟨?_, ?_⟩ <;> try exact ⟨?_, ?_⟩ <;> try exact ⟨?_, ?_⟩ <;>
      try exact ⟨?_, ?_⟩ <;> try exact ⟨?_, ?_⟩ <;>
      · intro h
        first
        | (have := congr_fun h 0; simp [q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp] at this)
        | (have := congr_fun h 1; simp [q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp] at this)
        | (have := congr_fun h 2; simp [q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp] at this)
  rw [Finset.sum_insert hd.1, Finset.sum_insert hd.2.1, Finset.sum_insert hd.2.2.1,
    Finset.sum_insert hd.2.2.2.1, Finset.sum_insert hd.2.2.2.2.1,
    Finset.sum_insert hd.2.2.2.2.2.1, Finset.sum_insert hd.2.2.2.2.2.2,
    Finset.sum_singleton]
  simp only [add_assoc]

set_option maxHeartbeats 800000 in
lemma single_flip_traces_eq_complex (M : M3) (hMH : Mᴴ = M) :
    L3_vec M uZZX_jsp ^ 2 + L3_vec M uZZY_jsp ^ 2 = 4 * ‖c_bit2_def M‖ ^ 2 ∧
    L3_vec M uZXZ_jsp ^ 2 + L3_vec M uZYZ_jsp ^ 2 = 4 * ‖c_bit1_def M‖ ^ 2 := by
  have hconj : ∀ x y : Q3, M y x = star (M x y) := fun x y => by
    have h := congr_fun (congr_fun hMH x) y
    simpa [Matrix.conjTranspose_apply] using h.symm
  have hre_pair : ∀ x y : Q3, (M y x + M x y).re = 2 * (M x y).re := fun x y => by
    rw [hconj x y, Complex.add_re, Complex.star_def, Complex.conj_re]; ring
  have him_pair : ∀ x y : Q3, (-(Complex.I * M y x) + Complex.I * M x y).re = -2 * (M x y).im := fun x y => by
    rw [hconj x y, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hZZX : L3_vec M uZZX_jsp = 2 * (c_bit2_def M).re := by
    unfold L3_vec
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [sum_Q3_explicit]
    simp only [pauli3, pureToW3, uZZX_jsp, Fin.prod_univ_three, pauli1,
      q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    norm_num
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, c_bit2_def]
    have h0 := hre_pair q0_3 q1_3
    have h1 := hre_pair q2_3 q011_jsp
    have h2 := hre_pair q100_jsp q101_jsp
    have h3 := hre_pair q110_jsp q111_jsp
    simp only [Complex.add_re] at h0 h1 h2 h3
    linarith
  have hZZY : L3_vec M uZZY_jsp = -2 * (c_bit2_def M).im := by
    unfold L3_vec
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [sum_Q3_explicit]
    simp only [pauli3, pureToW3, uZZY_jsp, Fin.prod_univ_three, pauli1,
      q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    norm_num
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, c_bit2_def, Complex.add_im, Complex.sub_im]
    have h0 := him_pair q0_3 q1_3
    have h1 := him_pair q2_3 q011_jsp
    have h2 := him_pair q100_jsp q101_jsp
    have h3 := him_pair q110_jsp q111_jsp
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im] at h0 h1 h2 h3
    linarith
  have hZXZ : L3_vec M uZXZ_jsp = 2 * (c_bit1_def M).re := by
    unfold L3_vec
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [sum_Q3_explicit]
    simp only [pauli3, pureToW3, uZXZ_jsp, Fin.prod_univ_three, pauli1,
      q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    norm_num
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, c_bit1_def]
    have h0 := hre_pair q0_3 q2_3
    have h1 := hre_pair q1_3 q011_jsp
    have h2 := hre_pair q100_jsp q110_jsp
    have h3 := hre_pair q101_jsp q111_jsp
    simp only [Complex.add_re] at h0 h1 h2 h3
    linarith
  have hZYZ : L3_vec M uZYZ_jsp = -2 * (c_bit1_def M).im := by
    unfold L3_vec
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    simp_rw [sum_Q3_explicit]
    simp only [pauli3, pureToW3, uZYZ_jsp, Fin.prod_univ_three, pauli1,
      q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp,
      Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
    norm_num
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, c_bit1_def, Complex.add_im, Complex.sub_im]
    have h0 := him_pair q0_3 q2_3
    have h1 := him_pair q1_3 q011_jsp
    have h2 := him_pair q100_jsp q110_jsp
    have h3 := him_pair q101_jsp q111_jsp
    simp only [Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re, Complex.I_im] at h0 h1 h2 h3
    linarith
  constructor
  · rw [hZZX, hZZY, Complex.sq_norm, Complex.normSq_apply]; ring
  · rw [hZXZ, hZYZ, Complex.sq_norm, Complex.normSq_apply]; ring

/-! ## Section 3 Shared Corner Compression Theorem (Eqs. (4) and (5)) -/

/-- **Section 3 corner compression bounds (Eqs. (4)–(5))**:
For any orthogonal projector `P` and corner-supported orthogonal projector `P₀` of equal trace
with `P₀ P = S₀ P`, let `ℓ = ‖(I - S₀) P‖_F²`. Then:
1. `|Tr(ZZZ (P - P₀))| ≤ 2 ℓ` (the parity compression bound for Eq. (4)).
2. The four single-flip weight-3 traces `{ZZX, ZZY, ZXZ, ZYZ}` on `P - P₀` have Euclidean norm
   at most `(1 + √2) ℓ + 2 √ℓ` (exact Eq. (5)). -/
theorem sec3_corner_compression_eq4_eq5 (P P0 : M3)
    (hPH : Pᴴ = P) (hP2 : P * P = P)
    (hP0H : P0ᴴ = P0) (hP0_2 : P0 * P0 = P0)
    (hP0_tr : P0.trace = P.trace)
    (hP0_S0_l : S0_corner * P0 = P0) (hP0_S0_r : P0 * S0_corner = P0)
    (hP0_P : P0 * P = S0_corner * P) :
    let ℓ : ℝ := hsNormSq3 ((1 - S0_corner) * P)
    |((pauli3 Z3_jsp * (P - P0)).trace).re| ≤ 2 * ℓ ∧
    Real.sqrt (L3_vec (P - P0) uZZX_jsp ^ 2 + L3_vec (P - P0) uZZY_jsp ^ 2 +
      L3_vec (P - P0) uZXZ_jsp ^ 2 + L3_vec (P - P0) uZYZ_jsp ^ 2) ≤
      (1 + Real.sqrt 2) * ℓ + 2 * Real.sqrt ℓ := by
  intro ℓ
  have hℓ_nn : 0 ≤ ℓ := hsNormSq3_nonneg _
  have ⟨hS0H, hS0_2, _⟩ := S0_corner_props
  -- Exact PSD compression D = P0 - S0 P S0 = ((1 - P) P0)ᴴ ((1 - P) P0):
  let A : M3 := (1 - P) * P0
  let D : M3 := P0 - S0_corner * P * S0_corner
  have hP_P0 : P * P0 = P * S0_corner := by
    have h := congr_arg Matrix.conjTranspose hP0_P
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPH, hP0H, hS0H] at h
    exact h
  have hD_eq : D = Aᴴ * A := by
    dsimp only [D, A]
    rw [Matrix.conjTranspose_mul, hP0H, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
    have h1P2 : (1 - P) * (1 - P) = 1 - P := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP2]; abel
    have hmul : P0 * (1 - P) * ((1 - P) * P0) = P0 * ((1 - P) * (1 - P)) * P0 := by
      simp only [Matrix.mul_assoc]
    rw [hmul, h1P2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hP0_2]
    have hmid : P0 * P * P0 = S0_corner * P * S0_corner := by
      rw [hP0_P, Matrix.mul_assoc, hP_P0, ← Matrix.mul_assoc]
    rw [hmid]
  have hD_diag : ∀ x : Q3, (D x x).re = ∑ z : Q3, ‖A z x‖ ^ 2 := fun x => by
    rw [hD_eq]
    have hC : (Aᴴ * A) x x = (∑ z : Q3, ‖A z x‖ ^ 2 : ℝ) := by
      rw [Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [hC, Complex.ofReal_re]
  have hD_diag_nn : ∀ x : Q3, 0 ≤ (D x x).re := fun x => by
    rw [hD_diag x]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD_cs : ∀ x y : Q3, ‖D x y‖ ^ 2 ≤ (D x x).re * (D y y).re := fun x y => by
    rw [hD_eq, Matrix.mul_apply, hD_diag x, hD_diag y]
    have h1 : ‖∑ z : Q3, Aᴴ x z * A z y‖ ≤ ∑ z : Q3, ‖A z x‖ * ‖A z y‖ := by
      calc ‖∑ z : Q3, Aᴴ x z * A z y‖
          ≤ ∑ z : Q3, ‖Aᴴ x z * A z y‖ := norm_sum_le _ _
        _ = ∑ z : Q3, ‖A z x‖ * ‖A z y‖ := by
            refine Finset.sum_congr rfl fun z _ => by
              rw [Matrix.conjTranspose_apply, norm_mul, norm_star]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact le_trans hsq (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun z : Q3 => ‖A z x‖) (fun z : Q3 => ‖A z y‖))
  have hP0_zero_out : ∀ x y : Q3, (¬isCorner3 x ∨ ¬isCorner3 y) → P0 x y = 0 := by
    intro x y hxy
    rcases hxy with hx | hy
    · have h := congr_fun (congr_fun hP0_S0_l x) y
      rw [← h, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [S0_corner, hx]
    · have h := congr_fun (congr_fun hP0_S0_r x) y
      rw [← h, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [S0_corner, hy]
  have hD_entry_in : ∀ x y : Q3, isCorner3 x → isCorner3 y → D x y = P0 x y - P x y := by
    intro x y hx hy
    dsimp only [D]
    rw [Matrix.sub_apply]
    congr 1
    simp only [Matrix.mul_apply, S0_corner, Matrix.of_apply]
    rw [Finset.sum_eq_single y]
    · simp only [hy, and_true, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single x]
      · simp [hx]
      · intro z _ hzx; simp [Ne.symm hzx]
      · intro h; exact absurd (Finset.mem_univ x) h
    · intro z _ hzy; simp [hzy]
    · intro h; exact absurd (Finset.mem_univ y) h
  have hD_zero_out : ∀ x : Q3, ¬isCorner3 x → D x x = 0 := fun x hx => by
    dsimp only [D]
    rw [Matrix.sub_apply, hP0_zero_out x x (Or.inl hx), zero_sub]
    simp only [Matrix.mul_apply, S0_corner, Matrix.of_apply, hx, and_false, ↓reduceIte,
      mul_zero, Finset.sum_const_zero, neg_zero]
  have hD_trace : ∑ x ∈ Finset.univ.filter isCorner3, (D x x).re = ℓ := by
    have htr_D : (D.trace).re = ℓ := by
      dsimp only [D, ℓ]
      rw [hsNormSq3_oneSubS0_eq P hPH hP2]
      have h1 : (P0 - S0_corner * P * S0_corner).trace =
          P.trace - (S0_corner * P).trace := by
        rw [Matrix.trace_sub, hP0_tr, Matrix.trace_mul_cycle, hS0_2]
      have h2 : ((S0_corner * P).trace).re =
          ∑ x ∈ Finset.univ.filter isCorner3, (P x x).re := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, S0_corner, Matrix.of_apply]
        have hrow : ∀ x : Q3, ∑ y : Q3, (if x = y ∧ isCorner3 x then (1 : ℂ) else 0) * P y x =
            if isCorner3 x then P x x else 0 := fun x => by
          rw [Finset.sum_eq_single x]
          · by_cases hx : isCorner3 x <;> simp [hx]
          · intro y _ hy; simp [Ne.symm hy]
          · intro h; exact absurd (Finset.mem_univ x) h
        simp_rw [hrow, Complex.re_sum]
        have hite : ∀ x : Q3, (if isCorner3 x then P x x else (0 : ℂ)).re =
            if isCorner3 x then (P x x).re else 0 := fun x => by
          by_cases hx : isCorner3 x <;> simp [hx]
        simp_rw [hite]
        exact (Finset.sum_filter isCorner3 (fun x => (P x x).re)).symm
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ isCorner3 (fun x => (P x x).re)
      have hPtr : (P.trace).re = ∑ x : Q3, (P x x).re := by
        simp [Matrix.trace, Matrix.diag_apply]
      rw [h1, Complex.sub_re, hPtr, h2]
      linarith
    rw [← htr_D]
    have hDtr : (D.trace).re = ∑ x : Q3, (D x x).re := by
      simp [Matrix.trace, Matrix.diag_apply]
    rw [hDtr, ← Finset.sum_filter_add_sum_filter_not Finset.univ isCorner3 (fun x => (D x x).re)]
    have h0 : ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (D x x).re = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [hD_zero_out x (Finset.mem_filter.mp hx).2]; simp
    linarith
  have hP_diag_nn : ∀ x : Q3, 0 ≤ (P x x).re := fun x => by
    have hre : (P x x).re = ∑ z : Q3, ‖P z x‖ ^ 2 := by
      have h2 := congr_fun (congr_fun hP2 x) x
      have hC : P x x = (∑ z : Q3, ‖P z x‖ ^ 2 : ℝ) := by
        rw [← h2, Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hzx := congr_fun (congr_fun hPH x) z
        rw [Matrix.conjTranspose_apply] at hzx
        rw [← hzx, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      rw [hC, Complex.ofReal_re]
    rw [hre]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hP_out_sum : ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (P x x).re = ℓ :=
    (hsNormSq3_oneSubS0_eq P hPH hP2).symm
  -- Part 1: Eq. (4) parity compression bound |Tr(ZZZ (P - P0))| ≤ 2 ℓ
  constructor
  · let par : Q3 → ℝ := fun x => ∏ k : Fin 3, if x k then -1 else 1
    have htr_Z3 : ((pauli3 Z3_jsp * (P - P0)).trace).re =
        ∑ x : Q3, par x * ((P x x).re - (P0 x x).re) := by
      have hdiag : ∀ x y : Q3, pauli3 Z3_jsp x y = if x = y then (par x : ℂ) else 0 := fun x y => by
        by_cases hxy : x = y
        · subst hxy
          simp only [↓reduceIte, pauli3, Z3_jsp, par, Complex.ofReal_prod]
          refine Finset.prod_congr rfl fun k _ => by cases x k <;> simp [pauli1]
        · simp only [hxy, ↓reduceIte]
          have hex : ∃ k : Fin 3, x k ≠ y k := by
            by_contra hall; push Not at hall; exact hxy (funext hall)
          rcases hex with ⟨k, hk⟩
          refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
          cases hx : x k <;> cases hy : y k <;> simp_all [Z3_jsp, pauli1]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hdiag]
      have hsum : ∑ x : Q3, ∑ y : Q3, (if x = y then (par x : ℂ) else 0) * (P - P0) y x =
          ∑ x : Q3, (par x : ℂ) * (P - P0) x x := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hy; simp [Ne.symm hy]
        · intro h; exact absurd (Finset.mem_univ x) h
      rw [hsum, Complex.re_sum]
      refine Finset.sum_congr rfl fun x _ => by
        rw [Matrix.sub_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re]
        ring
    rw [htr_Z3]
    calc |∑ x : Q3, par x * ((P x x).re - (P0 x x).re)|
        ≤ ∑ x : Q3, |par x * ((P x x).re - (P0 x x).re)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x : Q3, |(P x x).re - (P0 x x).re| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hp1 : |par x| = 1 := by
            dsimp only [par]; rw [Finset.abs_prod]
            exact Finset.prod_eq_one fun k _ => by cases x k <;> norm_num
          rw [abs_mul, hp1, one_mul]
      _ = ∑ x ∈ Finset.univ.filter isCorner3, |(P x x).re - (P0 x x).re| +
          ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), |(P x x).re - (P0 x x).re| :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ isCorner3 _).symm
      _ = ∑ x ∈ Finset.univ.filter isCorner3, (D x x).re +
          ∑ x ∈ Finset.univ.filter (fun x => ¬isCorner3 x), (P x x).re := by
          congr 1
          · refine Finset.sum_congr rfl fun x hx => ?_
            have hDx := hD_entry_in x x (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hx).2
            have hre : (P x x).re - (P0 x x).re = -(D x x).re := by
              have := congr_arg Complex.re hDx; simp only [Complex.sub_re] at this; linarith
            rw [hre, abs_neg, abs_of_nonneg (hD_diag_nn x)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [hP0_zero_out x x (Or.inl (Finset.mem_filter.mp hx).2), Complex.zero_re, sub_zero,
              abs_of_nonneg (hP_diag_nn x)]
      _ = 2 * ℓ := by rw [hD_trace, hP_out_sum]; ring
  -- Part 2: Eq. (5) single-flip 4-word compression error bound
  · have hM_H : (P - P0)ᴴ = P - P0 := by rw [Matrix.conjTranspose_sub, hPH, hP0H]
    have ⟨hbit2, hbit1⟩ := single_flip_traces_eq_complex (P - P0) hM_H
    have h4eq : L3_vec (P - P0) uZZX_jsp ^ 2 + L3_vec (P - P0) uZZY_jsp ^ 2 +
        L3_vec (P - P0) uZXZ_jsp ^ 2 + L3_vec (P - P0) uZYZ_jsp ^ 2 =
        4 * (‖c_bit2_def (P - P0)‖ ^ 2 + ‖c_bit1_def (P - P0)‖ ^ 2) := by linarith
    rw [h4eq, Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 from by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    -- Decompose c_bit2(P - P0) and c_bit1(P - P0) into internal + crossing + outside:
    have hnot_out : ¬isCorner3 q011_jsp ∧ ¬isCorner3 q100_jsp ∧ ¬isCorner3 q101_jsp ∧
        ¬isCorner3 q110_jsp ∧ ¬isCorner3 q111_jsp := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      · simp only [isCorner3, not_or]
        refine ⟨?_, ?_, ?_⟩ <;>
        · intro h
          first
          | (have := congr_fun h 0; simp [q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp] at this)
          | (have := congr_fun h 1; simp [q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp] at this)
          | (have := congr_fun h 2; simp [q0_3, q1_3, q2_3, q011_jsp, q100_jsp, q101_jsp, q110_jsp, q111_jsp] at this)
    let a1 : ℂ := -D q0_3 q1_3
    let a2 : ℂ := -D q0_3 q2_3
    let b1 : ℂ := -P q2_3 q011_jsp
    let b2 : ℂ := -P q1_3 q011_jsp
    let c1 : ℂ := -P q100_jsp q101_jsp + P q110_jsp q111_jsp
    let c2 : ℂ := -P q100_jsp q110_jsp + P q101_jsp q111_jsp
    have hc2_eq : c_bit2_def (P - P0) = a1 + b1 + c1 := by
      dsimp only [c_bit2_def, a1, b1, c1]
      simp only [Matrix.sub_apply]
      have h01 := hD_entry_in q0_3 q1_3 (Or.inl rfl) (Or.inr (Or.inl rfl))
      rw [hP0_zero_out q2_3 q011_jsp (Or.inr hnot_out.1),
        hP0_zero_out q100_jsp q101_jsp (Or.inl hnot_out.2.1),
        hP0_zero_out q110_jsp q111_jsp (Or.inl hnot_out.2.2.2.1), h01]
      ring
    have hc1_eq : c_bit1_def (P - P0) = a2 + b2 + c2 := by
      dsimp only [c_bit1_def, a2, b2, c2]
      simp only [Matrix.sub_apply]
      have h02 := hD_entry_in q0_3 q2_3 (Or.inl rfl) (Or.inr (Or.inr rfl))
      rw [hP0_zero_out q1_3 q011_jsp (Or.inr hnot_out.1),
        hP0_zero_out q100_jsp q110_jsp (Or.inl hnot_out.2.1),
        hP0_zero_out q101_jsp q111_jsp (Or.inl hnot_out.2.2.1), h02]
      ring
    -- 2D Euclidean triangle inequality helper:
    have htri2 : ∀ (x1 x2 y1 y2 : ℂ),
        Real.sqrt (‖x1 + y1‖ ^ 2 + ‖x2 + y2‖ ^ 2) ≤
          Real.sqrt (‖x1‖ ^ 2 + ‖x2‖ ^ 2) + Real.sqrt (‖y1‖ ^ 2 + ‖y2‖ ^ 2) := by
      intro x1 x2 y1 y2
      rw [Real.sqrt_le_left (by positivity)]
      have hcs : (‖x1‖ * ‖y1‖ + ‖x2‖ * ‖y2‖) ^ 2 ≤
          (‖x1‖ ^ 2 + ‖x2‖ ^ 2) * (‖y1‖ ^ 2 + ‖y2‖ ^ 2) := by
        nlinarith [sq_nonneg (‖x1‖ * ‖y2‖ - ‖x2‖ * ‖y1‖)]
      have hrt : ‖x1‖ * ‖y1‖ + ‖x2‖ * ‖y2‖ ≤
          Real.sqrt (‖x1‖ ^ 2 + ‖x2‖ ^ 2) * Real.sqrt (‖y1‖ ^ 2 + ‖y2‖ ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
        exact Real.le_sqrt_of_sq_le hcs
      have h1 : ‖x1 + y1‖ ^ 2 ≤ (‖x1‖ + ‖y1‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have h2 : ‖x2 + y2‖ ^ 2 ≤ (‖x2‖ + ‖y2‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      have hsq : (Real.sqrt (‖x1‖ ^ 2 + ‖x2‖ ^ 2) + Real.sqrt (‖y1‖ ^ 2 + ‖y2‖ ^ 2)) ^ 2 =
          ‖x1‖ ^ 2 + ‖x2‖ ^ 2 + ‖y1‖ ^ 2 + ‖y2‖ ^ 2 +
            2 * (Real.sqrt (‖x1‖ ^ 2 + ‖x2‖ ^ 2) * Real.sqrt (‖y1‖ ^ 2 + ‖y2‖ ^ 2)) := by
        rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      nlinarith
    have htri_all : Real.sqrt (‖c_bit2_def (P - P0)‖ ^ 2 + ‖c_bit1_def (P - P0)‖ ^ 2) ≤
        Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) + Real.sqrt (‖b1‖ ^ 2 + ‖b2‖ ^ 2) +
          Real.sqrt (‖c1‖ ^ 2 + ‖c2‖ ^ 2) := by
      rw [hc2_eq, hc1_eq]
      have h1 := htri2 (a1 + b1) (a2 + b2) c1 c2
      have h2 := htri2 a1 a2 b1 b2
      linarith
    -- 1) Internal bound: √(‖a1‖² + ‖a2‖²) ≤ ℓ / 2
    have ha_ub : Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) ≤ ℓ / 2 := by
      have ⟨h01, h02, h12⟩ := q_distinct_jsp
      have hfilt : Finset.univ.filter isCorner3 = {q0_3, q1_3, q2_3} := by
        ext x; simp [isCorner3]
      have hsumD : (D q0_3 q0_3).re + (D q1_3 q1_3).re + (D q2_3 q2_3).re = ℓ := by
        rw [← hD_trace, hfilt, Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]), Finset.sum_singleton]; ring
      have hsq : ‖a1‖ ^ 2 + ‖a2‖ ^ 2 ≤ (ℓ / 2) ^ 2 := by
        dsimp only [a1, a2]
        rw [norm_neg, norm_neg]
        have h1 := hD_cs q0_3 q1_3
        have h2 := hD_cs q0_3 q2_3
        nlinarith [sq_nonneg ((D q0_3 q0_3).re - ((D q1_3 q1_3).re + (D q2_3 q2_3).re))]
      calc Real.sqrt (‖a1‖ ^ 2 + ‖a2‖ ^ 2) ≤ Real.sqrt ((ℓ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = ℓ / 2 := Real.sqrt_sq (by linarith)
    -- 2) Crossing bound: √(‖b1‖² + ‖b2‖²) ≤ √ℓ
    have hb_ub : Real.sqrt (‖b1‖ ^ 2 + ‖b2‖ ^ 2) ≤ Real.sqrt ℓ := by
      refine Real.sqrt_le_sqrt ?_
      have hP011 : ‖P q2_3 q011_jsp‖ ^ 2 + ‖P q1_3 q011_jsp‖ ^ 2 ≤ (P q011_jsp q011_jsp).re := by
        have hre : (P q011_jsp q011_jsp).re = ∑ z : Q3, ‖P z q011_jsp‖ ^ 2 := by
          have h2 := congr_fun (congr_fun hP2 q011_jsp) q011_jsp
          have hC : P q011_jsp q011_jsp = (∑ z : Q3, ‖P z q011_jsp‖ ^ 2 : ℝ) := by
            rw [← h2, Matrix.mul_apply, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun z _ => ?_
            have hz := congr_fun (congr_fun hPH q011_jsp) z
            rw [Matrix.conjTranspose_apply] at hz
            rw [← hz, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          rw [hC, Complex.ofReal_re]
        rw [hre, sum_Q3_explicit]
        have hnn : ∀ z : Q3, 0 ≤ ‖P z q011_jsp‖ ^ 2 := fun _ => sq_nonneg _
        linarith [hnn q0_3, hnn q011_jsp, hnn q100_jsp, hnn q101_jsp, hnn q110_jsp, hnn q111_jsp]
      have hle_ℓ : (P q011_jsp q011_jsp).re ≤ ℓ := by
        rw [← hP_out_sum]
        exact Finset.single_le_sum (f := fun x => (P x x).re)
          (fun x _ => hP_diag_nn x) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot_out.1⟩)
      dsimp only [b1, b2]; rw [norm_neg, norm_neg]; linarith
    -- 3) Outside bound: √(‖c1‖² + ‖c2‖²) ≤ √2 * ℓ / 2
    have hc_ub : Real.sqrt (‖c1‖ ^ 2 + ‖c2‖ ^ 2) ≤ Real.sqrt 2 * ℓ / 2 := by
      have hout4 : (P q100_jsp q100_jsp).re + (P q101_jsp q101_jsp).re +
          (P q110_jsp q110_jsp).re + (P q111_jsp q111_jsp).re ≤ ℓ := by
        rw [← hP_out_sum]
        have hsub : ({q100_jsp, q101_jsp, q110_jsp, q111_jsp} : Finset Q3) ⊆
            Finset.univ.filter (fun x => ¬isCorner3 x) := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl | rfl | rfl
          · exact hnot_out.2.1
          · exact hnot_out.2.2.1
          · exact hnot_out.2.2.2.1
          · exact hnot_out.2.2.2.2
        have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hP_diag_nn x
        have hd1 : q100_jsp ∉ ({q101_jsp, q110_jsp, q111_jsp} : Finset Q3) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
          · have := congr_fun h 2; simp [q100_jsp, q101_jsp] at this
          · have := congr_fun h 1; simp [q100_jsp, q110_jsp] at this
          · have := congr_fun h 1; simp [q100_jsp, q111_jsp] at this
        have hd2 : q101_jsp ∉ ({q110_jsp, q111_jsp} : Finset Q3) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have := congr_fun h 1; simp [q101_jsp, q110_jsp] at this
          · have := congr_fun h 1; simp [q101_jsp, q111_jsp] at this
        have hd3 : q110_jsp ∉ ({q111_jsp} : Finset Q3) := by
          simp only [Finset.mem_singleton]
          intro h; have := congr_fun h 2; simp [q110_jsp, q111_jsp] at this
        rw [Finset.sum_insert hd1, Finset.sum_insert hd2, Finset.sum_insert hd3,
          Finset.sum_singleton] at hsum_le
        linarith
      have hamgm : ∀ x y : Q3, ‖P x y‖ ≤ ((P x x).re + (P y y).re) / 2 := fun x y => by
        have h1 := proj_entry_norm_sq_le P hPH hP2 x y
        have h2 : ‖P x y‖ ^ 2 ≤ (((P x x).re + (P y y).re) / 2) ^ 2 := by
          nlinarith [sq_nonneg ((P x x).re - (P y y).re)]
        have hnn : 0 ≤ ((P x x).re + (P y y).re) / 2 := by linarith [hP_diag_nn x, hP_diag_nn y]
        calc ‖P x y‖ = Real.sqrt (‖P x y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
          _ ≤ Real.sqrt ((((P x x).re + (P y y).re) / 2) ^ 2) := Real.sqrt_le_sqrt h2
          _ = ((P x x).re + (P y y).re) / 2 := Real.sqrt_sq hnn
      have hc1_le : ‖c1‖ ≤ ℓ / 2 := by
        dsimp only [c1]
        calc ‖-P q100_jsp q101_jsp + P q110_jsp q111_jsp‖
            ≤ ‖-P q100_jsp q101_jsp‖ + ‖P q110_jsp q111_jsp‖ := norm_add_le _ _
          _ = ‖P q100_jsp q101_jsp‖ + ‖P q110_jsp q111_jsp‖ := by rw [norm_neg]
          _ ≤ ((P q100_jsp q100_jsp).re + (P q101_jsp q101_jsp).re) / 2 +
              ((P q110_jsp q110_jsp).re + (P q111_jsp q111_jsp).re) / 2 :=
              add_le_add (hamgm _ _) (hamgm _ _)
          _ ≤ ℓ / 2 := by linarith
      have hc2_le : ‖c2‖ ≤ ℓ / 2 := by
        dsimp only [c2]
        calc ‖-P q100_jsp q110_jsp + P q101_jsp q111_jsp‖
            ≤ ‖-P q100_jsp q110_jsp‖ + ‖P q101_jsp q111_jsp‖ := norm_add_le _ _
          _ = ‖P q100_jsp q110_jsp‖ + ‖P q101_jsp q111_jsp‖ := by rw [norm_neg]
          _ ≤ ((P q100_jsp q100_jsp).re + (P q110_jsp q110_jsp).re) / 2 +
              ((P q101_jsp q101_jsp).re + (P q111_jsp q111_jsp).re) / 2 :=
              add_le_add (hamgm _ _) (hamgm _ _)
          _ ≤ ℓ / 2 := by linarith
      have hsq : ‖c1‖ ^ 2 + ‖c2‖ ^ 2 ≤ (Real.sqrt 2 * ℓ / 2) ^ 2 := by
        have h1 : ‖c1‖ ^ 2 ≤ (ℓ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc1_le 2
        have h2 : ‖c2‖ ^ 2 ≤ (ℓ / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc2_le 2
        have hrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        nlinarith [hrt2]
      calc Real.sqrt (‖c1‖ ^ 2 + ‖c2‖ ^ 2)
          ≤ Real.sqrt ((Real.sqrt 2 * ℓ / 2) ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * ℓ / 2 := Real.sqrt_sq (by positivity)
    linarith

end IsotropicZeroErrorSchmidt.JointSlackParity
