import Mathlib
import ReweightedSymmetryGapCore
import SingleSiteNonattainmentCore
import JointSlackParityTree

/-!
Module 3 (`JointSlackParitySimplex`):
Unconditional Lean 4 + Mathlib formalization of Sections 1, 2 (Eq. 3), and 4 of
`papers/isotropic-zero-error-schmidt/rank-five-joint-slack-parity/paper.tex`:
- **Section 1 angular cancellation Eq. (2)**: `sec1_angular_cancellation_eq2` and matrix-level
  `sec1_matrix_angular_cancellation` showing that the leading `z²` term cancels identically
  (`(b - 1)² + 2(b - 1) - (b² - 1) = 0`), yielding `t ≤ (h + √(κ/4 + r k² z⁴/4)) / 2`.
- **Section 2 sharper diagonal rounding Eq. (3)**: `sec2_diagonal_rounding_eq3` proving that for
  any rank-4 diagonal `d : Q3 → ℝ` with `∑ d_x (1 - d_x) ≤ L < 1/2`, the nearest-integer rounding
  has sum `4` and total error `D ≤ 1 - √(1 - 2 L)`.
- **Section 4 exact shared-budget simplex certificates**:
  - 31-leaf pure-integer certificate (`r1Tree`, `r1Tree_valid` by `rfl`) proving
    `sec4_r1_simplex_contradiction` on the entire `(1, 4)` deficit simplex (Eq. 1).
  - 14-leaf pure-integer certificate (`r2Tree`, `r2Tree_valid` by `rfl`) proving
    `sec4_r2_simplex_contradiction` on the entire `(2, 3)` deficit simplex (Eq. 1).

Note: The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open and is
not claimed here.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap
open IsotropicZeroErrorSchmidt.SingleSiteNonattainment

namespace IsotropicZeroErrorSchmidt.JointSlackParity

/-! ## Section 1: Angular Cancellation Eq. (2) -/

/-- For all `u ≥ 0`, `1 + u / 2 - u² / 8 ≤ √(1 + u)`. -/
lemma sqrt_one_add_ge_quad (u : ℝ) (hu : 0 ≤ u) :
    1 + u / 2 - u ^ 2 / 8 ≤ Real.sqrt (1 + u) := by
  by_cases hneg : 1 + u / 2 - u ^ 2 / 8 ≤ 0
  · exact le_trans hneg (Real.sqrt_nonneg _)
  · push Not at hneg
    have hu8 : u ≤ 8 := by nlinarith
    have hsq : (1 + u / 2 - u ^ 2 / 8) ^ 2 ≤ 1 + u := by
      have hid : 1 + u - (1 + u / 2 - u ^ 2 / 8) ^ 2 = u ^ 3 * (8 - u) / 64 := by ring
      have hnn : 0 ≤ u ^ 3 * (8 - u) / 64 := by positivity
      linarith
    exact Real.le_sqrt_of_sq_le hsq

/-- **Section 1 scalar angular cancellation Eq. (2)**:
If `2 t² - 2 h t ≤ (b - 1) r z² - r (√(1 + k z²) - 1) + κ / 8` where `k = b² - 1` and
`h = (b - 1) √r z`, then the `z²` term under the discriminant cancels identically and
`t ≤ (h + √(κ / 4 + r k² z⁴ / 4)) / 2`. -/
theorem sec1_angular_cancellation_eq2 (r z t κ : ℝ)
    (hr : 0 ≤ r) (_hz : 0 ≤ z) (_hκ : 0 ≤ κ)
    (hquad : 2 * t ^ 2 - 2 * ((b_rw - 1) * Real.sqrt r * z) * t ≤
      (b_rw - 1) * r * z ^ 2 - r * (Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2) - 1) + κ / 8) :
    t ≤ ((b_rw - 1) * Real.sqrt r * z +
      Real.sqrt (κ / 4 + r * (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2 := by
  set k : ℝ := b_rw ^ 2 - 1
  set h : ℝ := (b_rw - 1) * Real.sqrt r * z
  have hk_nn : 0 ≤ k := by unfold k b_rw; norm_num
  have hu_nn : 0 ≤ k * z ^ 2 := mul_nonneg hk_nn (sq_nonneg z)
  have hrt := sqrt_one_add_ge_quad (k * z ^ 2) hu_nn
  have hcancel : (b_rw - 1) ^ 2 + 2 * (b_rw - 1) - k = 0 := by
    dsimp only [k]; ring
  have hsr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have hsq_le : (2 * t - h) ^ 2 ≤ κ / 4 + r * k ^ 2 * z ^ 4 / 4 := by
    have h1 : r * (k * z ^ 2 / 2 - (k * z ^ 2) ^ 2 / 8) ≤ r * (Real.sqrt (1 + k * z ^ 2) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hr
    have hh2 : h ^ 2 = (b_rw - 1) ^ 2 * r * z ^ 2 := by
      dsimp only [h]; rw [mul_pow, mul_pow, hsr2]
    have hcomb : (2 * t - h) ^ 2 = 4 * t ^ 2 - 4 * h * t + h ^ 2 := by ring
    have hlin : 4 * t ^ 2 - 4 * h * t + h ^ 2 ≤
        (2 * (b_rw - 1) + (b_rw - 1) ^ 2 - k) * r * z ^ 2 + r * k ^ 2 * z ^ 4 / 4 + κ / 4 := by
      nlinarith [hquad, h1, hh2]
    nlinarith [hcomb, hlin, hcancel]
  have hsub : 2 * t - h ≤ Real.sqrt (κ / 4 + r * k ^ 2 * z ^ 4 / 4) := by
    by_cases hneg : 2 * t - h ≤ 0
    · exact le_trans hneg (Real.sqrt_nonneg _)
    · exact Real.le_sqrt_of_sq_le hsq_le
  linarith

/-- **Section 1 matrix-level angular cancellation**:
For orthogonal projections `R, S` of ranks `r, s` on three qubits with spin-flip operator norm
at most `z ≥ 0` and cross deficit `κ = C_max - C ≥ 0`, `t = ‖(I - S) R‖_F` obeys Eq. (2). -/
theorem sec1_matrix_angular_cancellation (R S : M3) (r s z κ : ℝ)
    (hRH : Rᴴ = R) (hR2 : R * R = R) (hRr : R.trace = (r : ℂ)) (hr : 0 ≤ r)
    (hSH : Sᴴ = S) (hS2 : S * S = S) (hz : 0 ≤ z) (hκ : 0 ≤ κ)
    (hop : ∀ v : Q3 → ℂ, vecNormSq ((spinFlip3 S).mulVec (S.mulVec v)) ≤ z ^ 2 * vecNormSq v)
    (hκ_def : 8 * r * (b_rw + Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2)) - 2 * b_rw * r * s -
      (8 * ((b_rw + 1) * (R * S).trace.re + (b_rw - 1) * (R * spinFlip3 S).trace.re) -
        2 * b_rw * r * s) ≤ κ) :
    let t : ℝ := Real.sqrt (hsNormSq3 ((1 - S) * R))
    t ≤ ((b_rw - 1) * Real.sqrt r * z +
      Real.sqrt (κ / 4 + r * (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2 := by
  intro t
  have ⟨htrRS, hSF_nn, hrt, _⟩ :=
    sec1_leakage_bound_eq3 R S r s z hRH hR2 hRr hr hSH hS2 hz hop
  have ht2 : t ^ 2 = hsNormSq3 ((1 - S) * R) := Real.sq_sqrt (hsNormSq3_nonneg _)
  have hSF_le : (R * spinFlip3 S).trace.re ≤ (z * Real.sqrt r + t) ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrt 2
    rwa [Real.sq_sqrt hSF_nn] at h
  have hsr2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
  have hSF_exp : (z * Real.sqrt r + t) ^ 2 = r * z ^ 2 + 2 * (Real.sqrt r * z) * t + t ^ 2 := by
    nlinarith [hsr2]
  have hb1 : 0 ≤ b_rw - 1 := by unfold b_rw; norm_num
  have hquad : 2 * t ^ 2 - 2 * ((b_rw - 1) * Real.sqrt r * z) * t ≤
      (b_rw - 1) * r * z ^ 2 - r * (Real.sqrt (1 + (b_rw ^ 2 - 1) * z ^ 2) - 1) + κ / 8 := by
    nlinarith [htrRS, ht2, hSF_le, hSF_exp, hκ_def, hb1]
  exact sec1_angular_cancellation_eq2 r z t κ hr hz hκ hquad

/-! ## Section 2: Sharper Diagonal Rounding Eq. (3) -/

/-- **Section 2 sharper diagonal rounding Eq. (3)**:
For any `d : Q3 → ℝ` with `0 ≤ d x ≤ 1`, `∑ d x = 4`, and `∑ d x * (1 - d x) ≤ L < 1/2`,
let `r x = if 1/2 ≤ d x then 1 else 0` and `D = ∑ |d x - r x|`. Then `∑ r x = 4` and
`D ≤ 1 - √(1 - 2 L)`. -/
theorem sec2_diagonal_rounding_eq3 (d : Q3 → ℝ) (L : ℝ)
    (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1)
    (hd_sum : ∑ x : Q3, d x = 4)
    (hL_ge : ∑ x : Q3, d x * (1 - d x) ≤ L) (hL_lt : L < 1 / 2) :
    let r : Q3 → ℝ := fun x => if (1 / 2 : ℝ) ≤ d x then 1 else 0
    let D : ℝ := ∑ x : Q3, |d x - r x|
    ∑ x : Q3, r x = 4 ∧ D ≤ 1 - Real.sqrt (1 - 2 * L) := by
  intro r D
  have herr_eq : ∀ x : Q3, |d x - r x| = if (1 / 2 : ℝ) ≤ d x then 1 - d x else d x := fun x => by
    dsimp only [r]
    split_ifs with h
    · rw [abs_of_nonpos (by linarith [hd1 x])]; ring
    · rw [sub_zero, abs_of_nonneg (hd0 x)]
  have herr_le_half : ∀ x : Q3, |d x - r x| ≤ 1 / 2 := fun x => by
    rw [herr_eq x]; split_ifs with h <;> linarith [hd0 x, hd1 x]
  have hprod_eq : ∀ x : Q3, d x * (1 - d x) = |d x - r x| * (1 - |d x - r x|) := fun x => by
    rw [herr_eq x]; split_ifs with h <;> ring
  have hD_le_2L : D ≤ 2 * L := by
    have h1 : D / 2 ≤ ∑ x : Q3, d x * (1 - d x) := by
      dsimp only [D]
      rw [Finset.sum_div]
      refine Finset.sum_le_sum fun x _ => ?_
      rw [hprod_eq x]
      have hnn : 0 ≤ |d x - r x| := abs_nonneg _
      have hle := herr_le_half x
      nlinarith
    linarith
  have hD_lt_1 : D < 1 := by linarith
  -- Sum of rounded bits is an integer strictly within 1 of 4, hence equals 4:
  let rNat : Q3 → ℕ := fun x => if (1 / 2 : ℝ) ≤ d x then 1 else 0
  have hr_cast : ∑ x : Q3, r x = ((∑ x : Q3, rNat x : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ => by
      dsimp only [r, rNat]; split_ifs <;> simp
  have hdiff_lt : |∑ x : Q3, r x - 4| < 1 := by
    have h1 : ∑ x : Q3, r x - 4 = ∑ x : Q3, (r x - d x) := by
      rw [Finset.sum_sub_distrib, hd_sum]
    rw [h1]
    calc |∑ x : Q3, (r x - d x)| ≤ ∑ x : Q3, |r x - d x| := Finset.abs_sum_le_sum_abs _ _
      _ = D := by
        dsimp only [D]; refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _
      _ < 1 := hD_lt_1
  have hr_sum : ∑ x : Q3, r x = 4 := by
    rw [hr_cast] at hdiff_lt ⊢
    set n : ℕ := ∑ x : Q3, rNat x
    have h1 : (n : ℝ) < 5 := by linarith [(abs_lt.mp hdiff_lt).2]
    have h2 : (3 : ℝ) < (n : ℝ) := by linarith [(abs_lt.mp hdiff_lt).1]
    have hn1 : n < 5 := by exact_mod_cast h1
    have hn2 : 3 < n := by exact_mod_cast h2
    have hn4 : n = 4 := by omega
    rw [hn4]; norm_num
  -- Split errors into rounded-up (r x = 1) and rounded-down (r x = 0):
  let posErr : Q3 → ℝ := fun x => if (1 / 2 : ℝ) ≤ d x then 1 - d x else 0
  let negErr : Q3 → ℝ := fun x => if (1 / 2 : ℝ) ≤ d x then 0 else d x
  have hpos_nn : ∀ x, 0 ≤ posErr x := fun x => by
    dsimp only [posErr]; split_ifs <;> linarith [hd1 x]
  have hneg_nn : ∀ x, 0 ≤ negErr x := fun x => by
    dsimp only [negErr]; split_ifs <;> linarith [hd0 x]
  have hP_sub_N : ∑ x : Q3, posErr x - ∑ x : Q3, negErr x = 0 := by
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ x : Q3, posErr x - negErr x = r x - d x := fun x => by
      dsimp only [posErr, negErr, r]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, hr_sum, hd_sum, sub_self]
  have hP_add_N : ∑ x : Q3, posErr x + ∑ x : Q3, negErr x = D := by
    rw [← Finset.sum_add_distrib]
    dsimp only [D]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [herr_eq x]; dsimp only [posErr, negErr]; split_ifs <;> ring
  have hP_eq : ∑ x : Q3, posErr x = D / 2 := by linarith
  have hN_eq : ∑ x : Q3, negErr x = D / 2 := by linarith
  have hsq_le_sq_sum : ∀ f : Q3 → ℝ, (∀ x, 0 ≤ f x) →
      ∑ x : Q3, f x ^ 2 ≤ (∑ x : Q3, f x) ^ 2 := by
    intro f hf
    have h1 : ∀ x : Q3, f x ^ 2 ≤ f x * (∑ y : Q3, f y) := fun x => by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)) (hf x)
    calc ∑ x : Q3, f x ^ 2 ≤ ∑ x : Q3, f x * (∑ y : Q3, f y) :=
          Finset.sum_le_sum fun x _ => h1 x
      _ = (∑ x : Q3, f x) ^ 2 := by rw [← Finset.sum_mul, sq]
  have hsum_sq : ∑ x : Q3, |d x - r x| ^ 2 ≤ D ^ 2 / 2 := by
    have hsplit : ∀ x : Q3, |d x - r x| ^ 2 = posErr x ^ 2 + negErr x ^ 2 := fun x => by
      rw [herr_eq x]; dsimp only [posErr, negErr]; split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hp := hsq_le_sq_sum posErr hpos_nn
    have hn := hsq_le_sq_sum negErr hneg_nn
    rw [hP_eq] at hp; rw [hN_eq] at hn
    nlinarith
  have hL_quad : D - D ^ 2 / 2 ≤ L := by
    have h1 : ∑ x : Q3, d x * (1 - d x) = D - ∑ x : Q3, |d x - r x| ^ 2 := by
      simp_rw [hprod_eq]
      have hpt : ∀ x : Q3, |d x - r x| * (1 - |d x - r x|) = |d x - r x| - |d x - r x| ^ 2 :=
        fun x => by ring
      simp_rw [hpt, Finset.sum_sub_distrib]
      rfl
    linarith
  have h1D : Real.sqrt (1 - 2 * L) ≤ 1 - D := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  exact ⟨hr_sum, by linarith⟩

/-! ## Section 4: Pure-Integer Shared-Budget Simplex Certificates (`r = 1` and `r = 2`) -/

def S_simp : Int := 64
def D_simp : Int := 1000000
def D2_simp : Int := 1000000000

inductive R1Tree where
  | L : Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → R1Tree
  | N : Nat → Int → R1Tree → R1Tree → R1Tree
  deriving Repr

def checkR1Leaf (xl xh yl yh vl vh
    uz2 ud uq0 ukap urz utrad ut udrt u8drt uq ue uL lrad : Int) : Bool :=
  let mx := S_simp - xl
  let my := S_simp - yl
  let mv := S_simp - vl
  0 ≤ uz2 && 0 ≤ ud && 0 ≤ uq0 && 0 ≤ ukap && 0 ≤ urz && 0 ≤ utrad && 0 ≤ ut &&
  0 ≤ udrt && 0 ≤ u8drt && 0 ≤ uq && 0 ≤ ue && 0 ≤ uL && 0 ≤ lrad &&
  1453 * xh * D2_simp ≤ uz2 * 550375 * S_simp &&
  1453 * mx * yh * D2_simp ≤ ud * 197200 * S_simp * S_simp &&
  4359 * mx * my * vh * D_simp * D_simp ≤ uq0 * uq0 * 670810 * S_simp * S_simp * S_simp &&
  4359 * mx * my * mv * D2_simp ≤ ukap * 103600 * S_simp * S_simp * S_simp &&
  uz2 * D_simp * D_simp ≤ urz * urz * D2_simp &&
  4096 * ukap * D2_simp * D_simp * D_simp + 289 * uz2 * uz2 * D_simp * D_simp ≤
    4 * 4096 * utrad * utrad * D2_simp * D2_simp &&
  urz + 8 * utrad ≤ 16 * ut &&
  ud * D_simp * D_simp ≤ udrt * udrt * D2_simp &&
  8 * ud * D_simp * D_simp ≤ u8drt * u8drt * D2_simp &&
  259 * uq0 + 89 * u8drt ≤ 259 * uq &&
  16 * uz2 * D_simp * D_simp + uq * uq * D2_simp ≤ 8 * ue * ue * D2_simp &&
  8 * (ut + udrt + ue) * (ut + udrt + ue) + ue * ue ≤ uL * D_simp &&
  2 * uL < D_simp &&
  lrad * lrad ≤ D_simp * (D_simp - 2 * uL) &&
  259 * (uq + D_simp - lrad) < 89 * D_simp

def checkR1Tree : R1Tree → Int → Int → Int → Int → Int → Int → Bool
  | .L uz2 ud uq0 ukap urz utrad ut udrt u8drt uq ue uL lrad, xl, xh, yl, yh, vl, vh =>
      checkR1Leaf xl xh yl yh vl vh uz2 ud uq0 ukap urz utrad ut udrt u8drt uq ue uL lrad
  | .N ax mid l r, xl, xh, yl, yh, vl, vh =>
      if ax == 0 then
        checkR1Tree l xl mid yl yh vl vh && checkR1Tree r mid xh yl yh vl vh
      else if ax == 1 then
        checkR1Tree l xl xh yl mid vl vh && checkR1Tree r xl xh mid yh vl vh
      else if ax == 2 then
        checkR1Tree l xl xh yl yh vl mid && checkR1Tree r xl xh yl yh mid vh
      else false

open R1Tree in
def r1Tree : R1Tree :=
(N 0 32 (N 1 32 (N 2 32 (N 0 16 (N 1 16 (L 660005 1842039 57001 42075290 25691 102562 52887 42919 121394 98716 50380 173501 808082) (L 660005 3684078 49364 31556468 25691 88821 46017 60697 171676 108357 52799 206343 766364)) (L 1320010 2763058 49364 31556468 36332 88821 46682 52565 148676 100454 62462 213100 757495)) (N 0 16 (N 1 16 (L 660005 1842039 80611 21037645 25691 72522 37867 42919 121394 122326 56485 153938 831939) (L 660005 3684078 69812 15778234 25691 62806 33009 60697 171676 128805 58257 188136 789764)) (L 1320010 2763058 69812 15778234 36332 62806 33674 52565 148676 120902 66837 191926 784950))) (N 2 32 (N 0 16 (N 1 48 (N 2 16 (N 0 8 (L 330003 5526116 28501 21037645 18166 72522 37397 74338 210260 100753 43920 195757 780055) (L 660005 4835352 26660 18407940 25691 67838 35525 69537 196680 94246 49299 193049 783518)) (N 0 8 (L 330003 5526116 40306 15778234 18166 62806 32539 74338 210260 112558 47368 192576 784122) (L 660005 4835352 37703 13805955 25691 58750 30981 69537 196680 105289 52017 188842 788870))) (N 2 16 (N 0 8 (L 330003 7368155 20153 10518823 18166 51281 26776 85838 242787 103582 44735 200071 774505) (L 660005 6447135 18852 9203970 25691 47969 25591 80295 227106 96893 49936 196738 778796)) (N 0 8 (L 330003 7368155 28501 7889117 18166 44411 23341 85838 242787 111930 47181 197814 777413) (L 660005 6447135 26660 6902978 25691 41543 22378 80295 227106 104701 51869 193757 782614)))) (N 1 48 (L 1320010 4144587 34906 15778234 36332 62806 33674 64379 182090 97478 61869 208429 763637) (L 1320010 5526116 24682 7889117 36332 44411 24477 74338 210260 96934 61763 210098 761448))) (N 0 16 (N 1 48 (N 2 48 (N 0 8 (L 330003 5526116 49364 10518823 18166 51281 26776 74338 210260 121616 50089 185408 793211) (L 660005 4835352 46176 9203970 25691 47969 25591 69537 196680 113762 54201 181331 798334)) (L 660005 5526116 57001 5259412 25691 36262 19737 74338 210260 129253 58381 189351 788224)) (N 2 48 (N 0 8 (L 330003 7368155 34906 5259412 18166 36261 19266 85838 242787 118335 49096 192632 784051) (L 660005 6447135 32652 4601985 25691 33920 18566 80295 227106 110693 53401 188322 789528)) (N 0 8 (L 330003 7368155 40306 2629706 18166 25641 13956 85838 242787 123735 50733 183841 795184) (L 660005 6447135 37703 2300993 25691 23985 13599 80295 227106 115744 54723 179691 800386)))) (N 1 48 (L 1320010 4144587 49364 7889117 36332 44411 24477 64379 182090 111936 64856 193226 783293) (L 1320010 5526116 34906 3944559 36332 31404 17973 74338 210260 107158 63839 199138 775708))))) (N 1 32 (N 2 32 (L 2640019 1842039 40306 21037645 51382 72523 39473 42919 121394 82021 78237 212535 758241) (L 2640019 1842039 57001 10518823 51382 51282 28853 42919 121394 98716 80612 192266 784517)) (N 2 32 (N 0 48 (L 1980014 3684078 28501 10518823 44498 51282 28423 60697 171676 87494 70121 207779 764488) (L 2640019 1842039 20153 5259412 51382 36263 21343 42919 121394 61868 75885 162888 821111)) (N 0 48 (L 1980014 3684078 40306 5259412 44498 36262 20913 60697 171676 99299 72060 194109 782164) (L 2640019 1842039 28501 2629706 51382 25643 16033 42919 121394 70216 76788 153300 832706)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000 in
/-- **Exact 31-leaf `(1, 4)` simplex certificate validity** (checked by kernel `rfl`). -/
theorem r1Tree_valid :
    checkR1Tree r1Tree 0 S_simp 0 S_simp 0 S_simp = true := by
  rfl

inductive R2Tree where
  | L : Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → Int → R2Tree
  | N : Nat → Int → R2Tree → R2Tree → R2Tree
  deriving Repr

def checkR2Leaf (xl xh yl yh vl vh
    uz2 ud uq0 ukap urz utrad ut ue1rt us0 us0rt uE lrad : Int) : Bool :=
  let mx := S_simp - xl
  let my := S_simp - yl
  let mv := S_simp - vl
  let e1 := 6 * uz2 + ud
  let uL2rt := ut + us0rt
  let uL2_num := uL2rt * uL2rt
  let lo_num := 89 * D_simp - 259 * uE
  0 ≤ uz2 && 0 ≤ ud && 0 ≤ uq0 && 0 ≤ ukap && 0 ≤ urz && 0 ≤ utrad && 0 ≤ ut &&
  0 ≤ ue1rt && 0 ≤ us0 && 0 ≤ us0rt && 0 ≤ uE && 0 ≤ lrad &&
  4359 * xh * D2_simp ≤ uz2 * 357850 * S_simp &&
  1453 * mx * yh * D2_simp ≤ ud * 197200 * S_simp * S_simp &&
  4359 * mx * my * vh * D_simp * D_simp ≤ uq0 * uq0 * 670810 * S_simp * S_simp * S_simp &&
  4359 * mx * my * mv * D2_simp ≤ ukap * 103600 * S_simp * S_simp * S_simp &&
  2 * uz2 * D_simp * D_simp ≤ urz * urz * D2_simp &&
  4096 * ukap * D2_simp * D_simp * D_simp + 578 * uz2 * uz2 * D_simp * D_simp ≤
    4 * 4096 * utrad * utrad * D2_simp * D2_simp &&
  urz + 8 * utrad ≤ 16 * ut &&
  e1 * D_simp * D_simp ≤ ue1rt * ue1rt * D2_simp &&
  ue1rt < D_simp &&
  e1 * D_simp * D_simp ≤ us0 * 4 * (D_simp - ue1rt) * D2_simp &&
  us0 * D_simp ≤ us0rt * us0rt &&
  uL2rt < D_simp &&
  259 * (uq0 * D_simp + 2 * uL2_num) + 178 * us0 * D_simp ≤ 259 * uE * D_simp &&
  259 * uE < 89 * D_simp &&
  lrad * lrad * 518 * 518 ≤ lo_num * (518 * D_simp - lo_num) &&
  259 * (2414214 * uL2_num + 2 * D_simp * D_simp * uL2rt) +
    89 * (2414214 * us0 * D_simp + 2 * D_simp * D_simp * us0rt) +
    259 * uq0 * D_simp * D_simp < 259 * 2 * lrad * D_simp * D_simp

def checkR2Tree : R2Tree → Int → Int → Int → Int → Int → Int → Bool
  | .L uz2 ud uq0 ukap urz utrad ut ue1rt us0 us0rt uE lrad, xl, xh, yl, yh, vl, vh =>
      checkR2Leaf xl xh yl yh vl vh uz2 ud uq0 ukap urz utrad ut ue1rt us0 us0rt uE lrad
  | .N ax mid l r, xl, xh, yl, yh, vl, vh =>
      if ax == 0 then
        checkR2Tree l xl mid yl yh vl vh && checkR2Tree r mid xh yl yh vl vh
      else if ax == 1 then
        checkR2Tree l xl xh yl mid vl vh && checkR2Tree r xl xh mid yh vl vh
      else if ax == 2 then
        checkR2Tree l xl xh yl yh vl mid && checkR2Tree r xl xh yl yh mid vh
      else false

open R2Tree in
def r2Tree : R2Tree :=
(N 0 32 (N 1 32 (L 6090541 3684078 80611 42075290 110368 102568 58182 200568 12580 112161 147291 297543) (L 6090541 7368155 57001 21037645 110368 72531 43164 209551 13889 117852 118399 316121)) (N 1 32 (N 2 32 (N 0 48 (L 9135812 1842039 40306 21037645 135173 72543 44720 238028 18589 136342 118649 315968) (N 1 16 (N 2 16 (L 12181082 460510 20153 10518823 156084 51332 35422 271196 25229 158837 112965 319422) (L 12181082 460510 28501 7889117 156084 44470 31991 271196 25229 158837 118671 315955)) (L 12181082 921020 24682 7889117 156084 44470 31991 272044 25417 159428 115433 317930))) (N 0 48 (L 9135812 1842039 57001 10518823 135173 51310 34104 238028 18589 136342 127881 310221) (N 1 16 (N 2 48 (L 12181082 460510 34906 5259412 156084 36334 27923 271196 25229 158837 122004 313900) (L 12181082 460510 40306 2629706 156084 25743 22627 271196 25229 158837 123504 312967)) (L 12181082 921020 34906 3944559 156084 31487 25499 272044 25417 159428 120771 314662)))) (N 2 32 (N 0 48 (L 9135812 3684078 28501 10518823 135173 51310 34104 241866 19291 138893 101615 326135) (L 12181082 1842039 20153 5259412 156084 36334 27923 273731 25793 160602 108963 321816)) (N 0 48 (L 9135812 3684078 40306 5259412 135173 36302 26600 241866 19291 138893 108340 322186) (L 12181082 1842039 28501 2629706 156084 25743 22627 273731 25793 160602 113374 319175)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 400000 in
/-- **Exact 14-leaf `(2, 3)` simplex certificate validity** (checked by kernel `rfl`). -/
theorem r2Tree_valid :
    checkR2Tree r2Tree 0 S_simp 0 S_simp 0 S_simp = true := by
  rfl

/-! ## Soundness of Simplex Certificates -/

private lemma simplex_parametrization (A B C E eps : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hE : 0 ≤ E) (heps : 0 < eps)
    (hsum : A + B + C + E ≤ eps) :
    ∃ x y v : ℝ,
      0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ v ∧ v ≤ 1 ∧
      A = eps * x ∧
      B = eps * (1 - x) * y ∧
      C = eps * (1 - x) * (1 - y) * v ∧
      E ≤ eps * (1 - x) * (1 - y) * (1 - v) := by
  let x : ℝ := A / eps
  have hx0 : 0 ≤ x := div_nonneg hA (le_of_lt heps)
  have hx1 : x ≤ 1 := (div_le_one heps).mpr (by linarith)
  have hAeq : A = eps * x := by dsimp only [x]; field_simp
  by_cases hrem1 : eps * (1 - x) = 0
  · refine ⟨x, 0, 0, hx0, hx1, le_rfl, by norm_num, le_rfl, by norm_num, hAeq, ?_, ?_, ?_⟩
    · have h1 : eps - A = 0 := by nlinarith
      have hB0 : B = 0 := by linarith
      rw [hrem1, mul_zero]; exact hB0
    · have h1 : eps - A = 0 := by nlinarith
      have hC0 : C = 0 := by linarith
      rw [hrem1, zero_mul, zero_mul]; exact hC0
    · have h1 : eps - A = 0 := by nlinarith
      have hE0 : E = 0 := by linarith
      rw [hrem1, zero_mul, zero_mul]; exact le_of_eq hE0
  · have hrem1_pos : 0 < eps * (1 - x) := lt_of_le_of_ne (mul_nonneg (le_of_lt heps) (by linarith))
      (Ne.symm hrem1)
    let y : ℝ := B / (eps * (1 - x))
    have hy0 : 0 ≤ y := div_nonneg hB (le_of_lt hrem1_pos)
    have hy1 : y ≤ 1 := (div_le_one hrem1_pos).mpr (by nlinarith)
    have hBeq : B = eps * (1 - x) * y := by
      dsimp only [y]; exact (mul_div_cancel₀ B hrem1).symm
    by_cases hrem2 : eps * (1 - x) * (1 - y) = 0
    · refine ⟨x, y, 0, hx0, hx1, hy0, hy1, le_rfl, by norm_num, hAeq, hBeq, ?_, ?_⟩
      · have h1 : eps - A - B = 0 := by nlinarith
        have hC0 : C = 0 := by linarith
        rw [hrem2, zero_mul]; exact hC0
      · have h1 : eps - A - B = 0 := by nlinarith
        have hE0 : E = 0 := by linarith
        rw [hrem2, zero_mul]; exact le_of_eq hE0
    · have hrem2_pos : 0 < eps * (1 - x) * (1 - y) :=
        lt_of_le_of_ne (mul_nonneg (le_of_lt hrem1_pos) (by linarith)) (Ne.symm hrem2)
      let v : ℝ := C / (eps * (1 - x) * (1 - y))
      have hv0 : 0 ≤ v := div_nonneg hC (le_of_lt hrem2_pos)
      have hv1 : v ≤ 1 := (div_le_one hrem2_pos).mpr (by nlinarith)
      have hCeq : C = eps * (1 - x) * (1 - y) * v := by
        dsimp only [v]; exact (mul_div_cancel₀ C hrem2).symm
      refine ⟨x, y, v, hx0, hx1, hy0, hy1, hv0, hv1, hAeq, hBeq, hCeq, by nlinarith⟩

set_option maxHeartbeats 400000 in
private lemma checkR1Leaf_sound (xl xh yl yh vl vh
    uz2 ud uq0 ukap urz utrad ut udrt u8drt uq ue uL lrad : Int)
    (hchk : checkR1Leaf xl xh yl yh vl vh uz2 ud uq0 ukap urz utrad ut udrt u8drt uq ue uL lrad = true)
    (x y v z δ q0 κ t : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hxl : (xl : ℝ) ≤ (S_simp : ℝ) * x) (hxh : (S_simp : ℝ) * x ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ (S_simp : ℝ) * y) (hyh : (S_simp : ℝ) * y ≤ (yh : ℝ))
    (hvl : (vl : ℝ) ≤ (S_simp : ℝ) * v) (hvh : (S_simp : ℝ) * v ≤ (vh : ℝ))
    (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hq0 : 0 ≤ q0) (hκ : 0 ≤ κ) (ht0 : 0 ≤ t)
    (hz2_le : C1_ssn * z ^ 2 = eps_jsp * x)
    (hδ_le : K_rw * δ = eps_jsp * (1 - x) * y)
    (hq0_le : (p_rw + c_rw) * q0 ^ 2 = eps_jsp * (1 - x) * (1 - y) * v)
    (hκ_le : κ ≤ eps_jsp * (1 - x) * (1 - y) * (1 - v))
    (ht_le : t ≤ ((b_rw - 1) * z + Real.sqrt (κ / 4 + (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2) :
    let q : ℝ := q0 + a_ssn * Real.sqrt (8 * δ)
    let ρ : ℝ := t + Real.sqrt δ
    let e : ℝ := Real.sqrt (2 * z ^ 2 + q ^ 2 / 8)
    let L : ℝ := 8 * (ρ + e) ^ 2 + e ^ 2
    L < 1 / 2 ∧ q + 1 - Real.sqrt (1 - 2 * L) < a_ssn := by
  intro q ρ e L
  unfold checkR1Leaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, h12⟩, hz2_c⟩, hd_c⟩, hq0_c⟩, hkap_c⟩, hrz_c⟩, htrad_c⟩, ht_c⟩, hdrt_c⟩, h8drt_c⟩, hq_c⟩,
    he_c⟩, hL_c⟩, h2L_c⟩, hlrad_c⟩, hfin_c⟩
  have hS : (S_simp : ℝ) = 64 := by unfold S_simp; norm_num
  have hD : (D_simp : ℝ) = 10 ^ 6 := by unfold D_simp; norm_num
  have hD2 : (D2_simp : ℝ) = 10 ^ 9 := by unfold D2_simp; norm_num
  have heps : eps_jsp = 4359 / 103600 := jsp_params_exact.2.1
  have hC1 : C1_ssn = 255 / 16 := by unfold C1_ssn p_rw b_rw; norm_num
  have hK : K_rw = 1479 / 259 := by unfold K_rw p_rw b_rw c_rw; norm_num
  have hpc : p_rw + c_rw = 259 / 40 := by unfold p_rw b_rw c_rw; norm_num
  have ha : a_ssn = 89 / 259 := by unfold a_ssn p_rw b_rw c_rw; norm_num
  have hb1 : b_rw - 1 = 1 / 8 := by unfold b_rw; norm_num
  have hk : b_rw ^ 2 - 1 = 17 / 64 := by unfold b_rw; norm_num
  -- Cast all integer witness inequalities to ℝ:
  have h0R : (0 : ℝ) ≤ uz2 := by exact_mod_cast h0
  have h1R : (0 : ℝ) ≤ ud := by exact_mod_cast h1
  have h2R : (0 : ℝ) ≤ uq0 := by exact_mod_cast h2
  have h3R : (0 : ℝ) ≤ ukap := by exact_mod_cast h3
  have h4R : (0 : ℝ) ≤ urz := by exact_mod_cast h4
  have h5R : (0 : ℝ) ≤ utrad := by exact_mod_cast h5
  have h6R : (0 : ℝ) ≤ ut := by exact_mod_cast h6
  have h7R : (0 : ℝ) ≤ udrt := by exact_mod_cast h7
  have h8R : (0 : ℝ) ≤ u8drt := by exact_mod_cast h8
  have h9R : (0 : ℝ) ≤ uq := by exact_mod_cast h9
  have h10R : (0 : ℝ) ≤ ue := by exact_mod_cast h10
  have h11R : (0 : ℝ) ≤ uL := by exact_mod_cast h11
  have h12R : (0 : ℝ) ≤ lrad := by exact_mod_cast h12
  rw [hS] at hxl hxh hyl hyh hvl hvh
  have hmx : 1 - x ≤ (64 - (xl : ℝ)) / 64 := by linarith
  have hmy : 1 - y ≤ (64 - (yl : ℝ)) / 64 := by linarith
  have hmv : 1 - v ≤ (64 - (vl : ℝ)) / 64 := by linarith
  have hz2_ub : z ^ 2 ≤ (uz2 : ℝ) / 10 ^ 9 := by
    have hc : 1453 * (xh : ℝ) * 10 ^ 9 ≤ (uz2 : ℝ) * 550375 * 64 := by
      have : ((1453 * xh * D2_simp : Int) : ℝ) ≤ ((uz2 * 550375 * S_simp : Int) : ℝ) := by
        exact_mod_cast hz2_c
      push_cast at this; rw [hD2, hS] at this; linarith
    rw [hC1, heps] at hz2_le; linarith
  have hδ_ub : δ ≤ (ud : ℝ) / 10 ^ 9 := by
    have hc : 1453 * (64 - (xl : ℝ)) * (yh : ℝ) * 10 ^ 9 ≤
        (ud : ℝ) * 197200 * 64 * 64 := by
      have : ((1453 * (S_simp - xl) * yh * D2_simp : Int) : ℝ) ≤
          ((ud * 197200 * S_simp * S_simp : Int) : ℝ) := by exact_mod_cast hd_c
      push_cast at this; rw [hD2, hS] at this; linarith
    have hprod : (1 - x) * y ≤ ((64 - (xl : ℝ)) / 64) * ((yh : ℝ) / 64) :=
      mul_le_mul hmx (by linarith) hy0 (by linarith)
    rw [hK, heps] at hδ_le; nlinarith only [hδ_le, hprod, hc]
  have hq0_ub : q0 ≤ (uq0 : ℝ) / 10 ^ 6 := by
    have hc : 4359 * (64 - (xl : ℝ)) * (64 - (yl : ℝ)) * (vh : ℝ) *
        (10 ^ 6) ^ 2 ≤ (uq0 : ℝ) ^ 2 * 670810 * 64 ^ 3 := by
      have : ((4359 * (S_simp - xl) * (S_simp - yl) * vh * D_simp * D_simp : Int) : ℝ) ≤
          ((uq0 * uq0 * 670810 * S_simp * S_simp * S_simp : Int) : ℝ) := by exact_mod_cast hq0_c
      push_cast at this; rw [hD, hS] at this; nlinarith only [this]
    have hprod1 : (1 - x) * (1 - y) ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) :=
      mul_le_mul hmx hmy (by linarith) (by linarith)
    have hprod2 : (1 - x) * (1 - y) * v ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) * ((vh : ℝ) / 64) :=
      mul_le_mul hprod1 (by linarith) hv0 (mul_nonneg (by linarith) (by linarith))
    rw [hpc, heps] at hq0_le
    have hsq : q0 ^ 2 ≤ ((uq0 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith only [hq0_le, hprod2, hc]
    calc q0 = Real.sqrt (q0 ^ 2) := (Real.sqrt_sq hq0).symm
      _ ≤ Real.sqrt (((uq0 : ℝ) / 10 ^ 6) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (uq0 : ℝ) / 10 ^ 6 := Real.sqrt_sq (by positivity)
  have hκ_ub : κ ≤ (ukap : ℝ) / 10 ^ 9 := by
    have hc : 4359 * (64 - (xl : ℝ)) * (64 - (yl : ℝ)) *
        (64 - (vl : ℝ)) * 10 ^ 9 ≤ (ukap : ℝ) * 103600 * 64 ^ 3 := by
      have : ((4359 * (S_simp - xl) * (S_simp - yl) * (S_simp - vl) * D2_simp : Int) : ℝ) ≤
          ((ukap * 103600 * S_simp * S_simp * S_simp : Int) : ℝ) := by exact_mod_cast hkap_c
      push_cast at this; rw [hD2, hS] at this; nlinarith only [this]
    have hprod1 : (1 - x) * (1 - y) ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) :=
      mul_le_mul hmx hmy (by linarith) (by linarith)
    have hprod2 : (1 - x) * (1 - y) * (1 - v) ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) *
        ((64 - (vl : ℝ)) / 64) :=
      mul_le_mul hprod1 hmv (by linarith) (mul_nonneg (by linarith) (by linarith))
    rw [heps] at hκ_le; nlinarith only [hκ_le, hprod2, hc]
  have hz_ub : z ≤ (urz : ℝ) / 10 ^ 6 := by
    have hc : (uz2 : ℝ) * (10 ^ 6) ^ 2 ≤ (urz : ℝ) ^ 2 * 10 ^ 9 := by
      have : ((uz2 * D_simp * D_simp : Int) : ℝ) ≤ ((urz * urz * D2_simp : Int) : ℝ) := by
        exact_mod_cast hrz_c
      push_cast at this; rw [hD, hD2] at this; nlinarith only [this]
    have hsq : z ^ 2 ≤ ((urz : ℝ) / 10 ^ 6) ^ 2 := by nlinarith only [hz2_ub, hc]
    calc z = Real.sqrt (z ^ 2) := (Real.sqrt_sq hz).symm
      _ ≤ Real.sqrt (((urz : ℝ) / 10 ^ 6) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (urz : ℝ) / 10 ^ 6 := Real.sqrt_sq (by positivity)
  have htrad_ub : Real.sqrt (κ / 4 + (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4) ≤ (utrad : ℝ) / 10 ^ 6 := by
    have hc : 4096 * (ukap : ℝ) * 10 ^ 9 * (10 ^ 6) ^ 2 +
        289 * (uz2 : ℝ) ^ 2 * (10 ^ 6) ^ 2 ≤
        4 * 4096 * (utrad : ℝ) ^ 2 * (10 ^ 9) ^ 2 := by
      have : ((4096 * ukap * D2_simp * D_simp * D_simp +
          289 * uz2 * uz2 * D_simp * D_simp : Int) : ℝ) ≤
          ((4 * 4096 * utrad * utrad * D2_simp * D2_simp : Int) : ℝ) := by exact_mod_cast htrad_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    have hz4 : z ^ 4 ≤ ((uz2 : ℝ) / 10 ^ 9) ^ 2 := by
      have hsq : (z ^ 2) ^ 2 ≤ ((uz2 : ℝ) / 10 ^ 9) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg z) hz2_ub 2
      linarith
    rw [hk]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [hκ_ub, hz4, hc]
  have ht_ub : t ≤ (ut : ℝ) / 10 ^ 6 := by
    have hc : (urz : ℝ) + 8 * (utrad : ℝ) ≤ 16 * (ut : ℝ) := by
      have : ((urz + 8 * utrad : Int) : ℝ) ≤ ((16 * ut : Int) : ℝ) := by exact_mod_cast ht_c
      push_cast at this; linarith
    rw [hb1] at ht_le; linarith
  have hdrt_ub : Real.sqrt δ ≤ (udrt : ℝ) / 10 ^ 6 := by
    have hc : (ud : ℝ) * (10 ^ 6) ^ 2 ≤ (udrt : ℝ) ^ 2 * 10 ^ 9 := by
      have : ((ud * D_simp * D_simp : Int) : ℝ) ≤ ((udrt * udrt * D2_simp : Int) : ℝ) := by
        exact_mod_cast hdrt_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hδ_ub, hc]
  have h8drt_ub : Real.sqrt (8 * δ) ≤ (u8drt : ℝ) / 10 ^ 6 := by
    have hc : 8 * (ud : ℝ) * (10 ^ 6) ^ 2 ≤ (u8drt : ℝ) ^ 2 * 10 ^ 9 := by
      have : ((8 * ud * D_simp * D_simp : Int) : ℝ) ≤ ((u8drt * u8drt * D2_simp : Int) : ℝ) := by
        exact_mod_cast h8drt_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hδ_ub, hc]
  have hq_ub : q ≤ (uq : ℝ) / 10 ^ 6 := by
    have hc : 259 * (uq0 : ℝ) + 89 * (u8drt : ℝ) ≤ 259 * (uq : ℝ) := by
      have : ((259 * uq0 + 89 * u8drt : Int) : ℝ) ≤ ((259 * uq : Int) : ℝ) := by exact_mod_cast hq_c
      push_cast at this; linarith
    dsimp only [q]; rw [ha]; linarith
  have hq_nn : 0 ≤ q := by dsimp only [q]; rw [ha]; positivity
  have he_ub : e ≤ (ue : ℝ) / 10 ^ 6 := by
    have hc : 16 * (uz2 : ℝ) * (10 ^ 6) ^ 2 + (uq : ℝ) ^ 2 * 10 ^ 9 ≤
        8 * (ue : ℝ) ^ 2 * 10 ^ 9 := by
      have : ((16 * uz2 * D_simp * D_simp + uq * uq * D2_simp : Int) : ℝ) ≤
          ((8 * ue * ue * D2_simp : Int) : ℝ) := by exact_mod_cast he_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    have hq2 : q ^ 2 ≤ ((uq : ℝ) / 10 ^ 6) ^ 2 := pow_le_pow_left₀ hq_nn hq_ub 2
    dsimp only [e]; rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hz2_ub, hq2, hc]
  have hL_ub : L ≤ (uL : ℝ) / 10 ^ 6 := by
    have hc : 8 * ((ut : ℝ) + (udrt : ℝ) + (ue : ℝ)) ^ 2 + (ue : ℝ) ^ 2 ≤
        (uL : ℝ) * 10 ^ 6 := by
      have : ((8 * (ut + udrt + ue) * (ut + udrt + ue) + ue * ue : Int) : ℝ) ≤
          ((uL * D_simp : Int) : ℝ) := by exact_mod_cast hL_c
      push_cast at this; rw [hD] at this; convert this using 1 <;> ring
    have hpe : ρ + e ≤ ((ut : ℝ) + (udrt : ℝ) + (ue : ℝ)) / 10 ^ 6 := by
      dsimp only [ρ]; linarith
    have hpe2 : (ρ + e) ^ 2 ≤ (((ut : ℝ) + (udrt : ℝ) + (ue : ℝ)) / 10 ^ 6) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [ρ, e]; positivity) hpe 2
    have he2 : e ^ 2 ≤ ((ue : ℝ) / 10 ^ 6) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) he_ub 2
    dsimp only [L]; nlinarith only [hpe2, he2, hc]
  have h2L : (2 * (uL : ℝ)) < 10 ^ 6 := by
    have : ((2 * uL : Int) : ℝ) < (D_simp : ℝ) := by exact_mod_cast h2L_c
    push_cast at this; rw [hD] at this; linarith
  have hL_lt : L < 1 / 2 := by linarith
  have hlrad_le : (lrad : ℝ) / 10 ^ 6 ≤ Real.sqrt (1 - 2 * L) := by
    have hc : (lrad : ℝ) ^ 2 ≤ 10 ^ 6 * (10 ^ 6 - 2 * (uL : ℝ)) := by
      have : ((lrad * lrad : Int) : ℝ) ≤ ((D_simp * (D_simp - 2 * uL) : Int) : ℝ) := by
        exact_mod_cast hlrad_c
      push_cast at this; rw [hD] at this; convert this using 1 <;> ring
    apply Real.le_sqrt_of_sq_le
    nlinarith only [hL_ub, hc]
  have hfin : 259 * ((uq : ℝ) + 10 ^ 6 - (lrad : ℝ)) < 89 * 10 ^ 6 := by
    have : ((259 * (uq + D_simp - lrad) : Int) : ℝ) < ((89 * D_simp : Int) : ℝ) := by
      exact_mod_cast hfin_c
    push_cast at this; rw [hD] at this; linarith
  exact ⟨hL_lt, by rw [ha]; linarith⟩

private lemma checkR1Tree_sound (tr : R1Tree) :
    ∀ xl xh yl yh vl vh : Int,
      checkR1Tree tr xl xh yl yh vl vh = true →
      ∀ x y v z δ q0 κ t : ℝ,
        0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ v → v ≤ 1 →
        (xl : ℝ) ≤ (S_simp : ℝ) * x → (S_simp : ℝ) * x ≤ (xh : ℝ) →
        (yl : ℝ) ≤ (S_simp : ℝ) * y → (S_simp : ℝ) * y ≤ (yh : ℝ) →
        (vl : ℝ) ≤ (S_simp : ℝ) * v → (S_simp : ℝ) * v ≤ (vh : ℝ) →
        0 ≤ z → 0 ≤ δ → 0 ≤ q0 → 0 ≤ κ → 0 ≤ t →
        C1_ssn * z ^ 2 = eps_jsp * x →
        K_rw * δ = eps_jsp * (1 - x) * y →
        (p_rw + c_rw) * q0 ^ 2 = eps_jsp * (1 - x) * (1 - y) * v →
        κ ≤ eps_jsp * (1 - x) * (1 - y) * (1 - v) →
        t ≤ ((b_rw - 1) * z + Real.sqrt (κ / 4 + (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2 →
        let q : ℝ := q0 + a_ssn * Real.sqrt (8 * δ)
        let ρ : ℝ := t + Real.sqrt δ
        let e : ℝ := Real.sqrt (2 * z ^ 2 + q ^ 2 / 8)
        let L : ℝ := 8 * (ρ + e) ^ 2 + e ^ 2
        L < 1 / 2 ∧ q + 1 - Real.sqrt (1 - 2 * L) < a_ssn := by
  induction tr with
  | L uz2 ud uq0 ukap urz utrad ut udrt u8drt uq ue uL lrad =>
    intro xl xh yl yh vl vh hchk x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hvh
      hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
    exact checkR1Leaf_sound xl xh yl yh vl vh uz2 ud uq0 ukap urz utrad ut udrt u8drt uq ue uL lrad
      hchk x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hvh hz hδ hq0 hκ ht0
      hz2 hδe hq0e hκe hte
  | N ax mid l r ihl ihr =>
    intro xl xh yl yh vl vh hchk x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hvh
      hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
    unfold checkR1Tree at hchk
    by_cases h0 : ax = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      rcases le_total ((S_simp : ℝ) * x) (mid : ℝ) with hm | hm
      · exact ihl _ _ _ _ _ _ hchk.1 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hm hyl hyh hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
      · exact ihr _ _ _ _ _ _ hchk.2 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hm hxh hyl hyh hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
    · by_cases h1 : ax = 1
      · subst h1
        simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, Bool.and_eq_true] at hchk
        rcases le_total ((S_simp : ℝ) * y) (mid : ℝ) with hm | hm
        · exact ihl _ _ _ _ _ _ hchk.1 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hm hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
        · exact ihr _ _ _ _ _ _ hchk.2 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hm hyh hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
      · by_cases h2 : ax = 2
        · subst h2
          simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
          rcases le_total ((S_simp : ℝ) * v) (mid : ℝ) with hm | hm
          · exact ihl _ _ _ _ _ _ hchk.1 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hm hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
          · exact ihr _ _ _ _ _ _ hchk.2 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hm hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
        · have hb0 : (ax == 0) = false := beq_false_of_ne h0
          have hb1 : (ax == 1) = false := beq_false_of_ne h1
          have hb2 : (ax == 2) = false := beq_false_of_ne h2
          simp [hb0, hb1, hb2] at hchk

/-- **Section 4 unconditional `(1, 4)` simplex certificate**:
On the entire nonnegative deficit simplex (Eq. 1) with Eq. (2), `L < 1/2` and
`q + 1 - √(1 - 2 L) < a`. -/
theorem sec4_r1_simplex_contradiction (z δ q0 κ t : ℝ)
    (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hq0 : 0 ≤ q0) (hκ : 0 ≤ κ) (ht0 : 0 ≤ t)
    (hEq1 : C1_ssn * z ^ 2 + K_rw * δ + (p_rw + c_rw) * q0 ^ 2 + κ ≤ eps_jsp)
    (ht_le : t ≤ ((b_rw - 1) * z + Real.sqrt (κ / 4 + (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2) :
    let q : ℝ := q0 + a_ssn * Real.sqrt (8 * δ)
    let ρ : ℝ := t + Real.sqrt δ
    let e : ℝ := Real.sqrt (2 * z ^ 2 + q ^ 2 / 8)
    let L : ℝ := 8 * (ρ + e) ^ 2 + e ^ 2
    L < 1 / 2 ∧ q + 1 - Real.sqrt (1 - 2 * L) < a_ssn := by
  have hC1 : 0 ≤ C1_ssn := by unfold C1_ssn p_rw b_rw; norm_num
  have hK : 0 ≤ K_rw := by unfold K_rw p_rw b_rw c_rw; norm_num
  have hpc : 0 ≤ p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
  rcases simplex_parametrization (C1_ssn * z ^ 2) (K_rw * δ) ((p_rw + c_rw) * q0 ^ 2) κ eps_jsp
    (by positivity) (by positivity) (by positivity) hκ jsp_params_exact.2.2 hEq1 with
    ⟨x, y, v, hx0, hx1, hy0, hy1, hv0, hv1, hA, hB, hC, hE⟩
  have hS : (0 : ℝ) ≤ (S_simp : ℝ) := by unfold S_simp; norm_num
  exact checkR1Tree_sound r1Tree 0 S_simp 0 S_simp 0 S_simp r1Tree_valid
    x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    hz hδ hq0 hκ ht0 hA hB hC hE ht_le

set_option maxHeartbeats 400000 in
private lemma checkR2Leaf_sound (xl xh yl yh vl vh
    uz2 ud uq0 ukap urz utrad ut ue1rt us0 us0rt uE lrad : Int)
    (hchk : checkR2Leaf xl xh yl yh vl vh uz2 ud uq0 ukap urz utrad ut ue1rt us0 us0rt uE lrad = true)
    (x y v z δ q0 κ t : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hxl : (xl : ℝ) ≤ (S_simp : ℝ) * x) (hxh : (S_simp : ℝ) * x ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ (S_simp : ℝ) * y) (hyh : (S_simp : ℝ) * y ≤ (yh : ℝ))
    (hvl : (vl : ℝ) ≤ (S_simp : ℝ) * v) (hvh : (S_simp : ℝ) * v ≤ (vh : ℝ))
    (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hq0 : 0 ≤ q0) (hκ : 0 ≤ κ) (ht0 : 0 ≤ t)
    (hz2_le : C2_ssn * z ^ 2 = eps_jsp * x)
    (hδ_le : K_rw * δ = eps_jsp * (1 - x) * y)
    (hq0_le : (p_rw + c_rw) * q0 ^ 2 = eps_jsp * (1 - x) * (1 - y) * v)
    (hκ_le : κ ≤ eps_jsp * (1 - x) * (1 - y) * (1 - v))
    (ht_le : t ≤ ((b_rw - 1) * Real.sqrt 2 * z +
      Real.sqrt (κ / 4 + 2 * (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2) :
    let e1 : ℝ := 6 * z ^ 2 + δ
    let g : ℝ := 2 - 2 * Real.sqrt e1
    let s0 : ℝ := e1 / (2 * g)
    let L2 : ℝ := (t + Real.sqrt s0) ^ 2
    let E : ℝ := q0 + 2 * L2 + 2 * a_ssn * s0
    let l_lo : ℝ := (a_ssn - E) / 2
    let l_hi : ℝ := (a_ssn + E) / 2
    let B : ℝ := (1 + Real.sqrt 2) * L2 + 2 * Real.sqrt L2 +
      a_ssn * ((1 + Real.sqrt 2) * s0 + 2 * Real.sqrt s0)
    0 < g ∧ L2 < 1 ∧ 0 < l_lo ∧ l_hi < 1 / 2 ∧
      q0 < 2 * Real.sqrt (l_lo * (1 - l_lo)) - B := by
  intro e1 g s0 L2 E l_lo l_hi B
  unfold checkR2Leaf at hchk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
    h11⟩, hz2_c⟩, hd_c⟩, hq0_c⟩, hkap_c⟩, hrz_c⟩, htrad_c⟩, ht_c⟩, he1rt_c⟩, hg_c⟩, hs0_c⟩, hs0rt_c⟩,
    hL2_c⟩, hE_c⟩, hlo_c⟩, hlrad_c⟩, hfin_c⟩
  have hS : (S_simp : ℝ) = 64 := by unfold S_simp; norm_num
  have hD : (D_simp : ℝ) = 10 ^ 6 := by unfold D_simp; norm_num
  have hD2 : (D2_simp : ℝ) = 10 ^ 9 := by unfold D2_simp; norm_num
  have heps : eps_jsp = 4359 / 103600 := jsp_params_exact.2.1
  have hC2 : C2_ssn = 7157 / 2072 := by unfold C2_ssn K_rw p_rw b_rw c_rw; norm_num
  have hK : K_rw = 1479 / 259 := by unfold K_rw p_rw b_rw c_rw; norm_num
  have hpc : p_rw + c_rw = 259 / 40 := by unfold p_rw b_rw c_rw; norm_num
  have ha : a_ssn = 89 / 259 := by unfold a_ssn p_rw b_rw c_rw; norm_num
  have hb1 : b_rw - 1 = 1 / 8 := by unfold b_rw; norm_num
  have hk : b_rw ^ 2 - 1 = 17 / 64 := by unfold b_rw; norm_num
  have h0R : (0 : ℝ) ≤ uz2 := by exact_mod_cast h0
  have h1R : (0 : ℝ) ≤ ud := by exact_mod_cast h1
  have h2R : (0 : ℝ) ≤ uq0 := by exact_mod_cast h2
  have h3R : (0 : ℝ) ≤ ukap := by exact_mod_cast h3
  have h4R : (0 : ℝ) ≤ urz := by exact_mod_cast h4
  have h5R : (0 : ℝ) ≤ utrad := by exact_mod_cast h5
  have h6R : (0 : ℝ) ≤ ut := by exact_mod_cast h6
  have h7R : (0 : ℝ) ≤ ue1rt := by exact_mod_cast h7
  have h8R : (0 : ℝ) ≤ us0 := by exact_mod_cast h8
  have h9R : (0 : ℝ) ≤ us0rt := by exact_mod_cast h9
  have h10R : (0 : ℝ) ≤ uE := by exact_mod_cast h10
  have h11R : (0 : ℝ) ≤ lrad := by exact_mod_cast h11
  rw [hS] at hxl hxh hyl hyh hvl hvh
  have hmx : 1 - x ≤ (64 - (xl : ℝ)) / 64 := by linarith
  have hmy : 1 - y ≤ (64 - (yl : ℝ)) / 64 := by linarith
  have hmv : 1 - v ≤ (64 - (vl : ℝ)) / 64 := by linarith
  have hz2_ub : z ^ 2 ≤ (uz2 : ℝ) / 10 ^ 9 := by
    have hc : 4359 * (xh : ℝ) * 10 ^ 9 ≤ (uz2 : ℝ) * 357850 * 64 := by
      have : ((4359 * xh * D2_simp : Int) : ℝ) ≤ ((uz2 * 357850 * S_simp : Int) : ℝ) := by
        exact_mod_cast hz2_c
      push_cast at this; rw [hD2, hS] at this; linarith
    rw [hC2, heps] at hz2_le; linarith
  have hδ_ub : δ ≤ (ud : ℝ) / 10 ^ 9 := by
    have hc : 1453 * (64 - (xl : ℝ)) * (yh : ℝ) * 10 ^ 9 ≤
        (ud : ℝ) * 197200 * 64 * 64 := by
      have : ((1453 * (S_simp - xl) * yh * D2_simp : Int) : ℝ) ≤
          ((ud * 197200 * S_simp * S_simp : Int) : ℝ) := by exact_mod_cast hd_c
      push_cast at this; rw [hD2, hS] at this; linarith
    have hprod : (1 - x) * y ≤ ((64 - (xl : ℝ)) / 64) * ((yh : ℝ) / 64) :=
      mul_le_mul hmx (by linarith) hy0 (by linarith)
    rw [hK, heps] at hδ_le; nlinarith only [hδ_le, hprod, hc]
  have hq0_ub : q0 ≤ (uq0 : ℝ) / 10 ^ 6 := by
    have hc : 4359 * (64 - (xl : ℝ)) * (64 - (yl : ℝ)) * (vh : ℝ) *
        (10 ^ 6) ^ 2 ≤ (uq0 : ℝ) ^ 2 * 670810 * 64 ^ 3 := by
      have : ((4359 * (S_simp - xl) * (S_simp - yl) * vh * D_simp * D_simp : Int) : ℝ) ≤
          ((uq0 * uq0 * 670810 * S_simp * S_simp * S_simp : Int) : ℝ) := by exact_mod_cast hq0_c
      push_cast at this; rw [hD, hS] at this; nlinarith only [this]
    have hprod1 : (1 - x) * (1 - y) ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) :=
      mul_le_mul hmx hmy (by linarith) (by linarith)
    have hprod2 : (1 - x) * (1 - y) * v ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) * ((vh : ℝ) / 64) :=
      mul_le_mul hprod1 (by linarith) hv0 (mul_nonneg (by linarith) (by linarith))
    rw [hpc, heps] at hq0_le
    have hsq : q0 ^ 2 ≤ ((uq0 : ℝ) / 10 ^ 6) ^ 2 := by nlinarith only [hq0_le, hprod2, hc]
    calc q0 = Real.sqrt (q0 ^ 2) := (Real.sqrt_sq hq0).symm
      _ ≤ Real.sqrt (((uq0 : ℝ) / 10 ^ 6) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (uq0 : ℝ) / 10 ^ 6 := Real.sqrt_sq (by positivity)
  have hκ_ub : κ ≤ (ukap : ℝ) / 10 ^ 9 := by
    have hc : 4359 * (64 - (xl : ℝ)) * (64 - (yl : ℝ)) *
        (64 - (vl : ℝ)) * 10 ^ 9 ≤ (ukap : ℝ) * 103600 * 64 ^ 3 := by
      have : ((4359 * (S_simp - xl) * (S_simp - yl) * (S_simp - vl) * D2_simp : Int) : ℝ) ≤
          ((ukap * 103600 * S_simp * S_simp * S_simp : Int) : ℝ) := by exact_mod_cast hkap_c
      push_cast at this; rw [hD2, hS] at this; nlinarith only [this]
    have hprod1 : (1 - x) * (1 - y) ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) :=
      mul_le_mul hmx hmy (by linarith) (by linarith)
    have hprod2 : (1 - x) * (1 - y) * (1 - v) ≤
        ((64 - (xl : ℝ)) / 64) * ((64 - (yl : ℝ)) / 64) *
        ((64 - (vl : ℝ)) / 64) :=
      mul_le_mul hprod1 hmv (by linarith) (mul_nonneg (by linarith) (by linarith))
    rw [heps] at hκ_le; nlinarith only [hκ_le, hprod2, hc]
  have hrz_ub : Real.sqrt 2 * z ≤ (urz : ℝ) / 10 ^ 6 := by
    have hc : 2 * (uz2 : ℝ) * (10 ^ 6) ^ 2 ≤ (urz : ℝ) ^ 2 * 10 ^ 9 := by
      have : ((2 * uz2 * D_simp * D_simp : Int) : ℝ) ≤ ((urz * urz * D2_simp : Int) : ℝ) := by
        exact_mod_cast hrz_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    have hsq : (Real.sqrt 2 * z) ^ 2 ≤ ((urz : ℝ) / 10 ^ 6) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith only [hz2_ub, hc]
    calc Real.sqrt 2 * z = Real.sqrt ((Real.sqrt 2 * z) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (((urz : ℝ) / 10 ^ 6) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (urz : ℝ) / 10 ^ 6 := Real.sqrt_sq (by positivity)
  have htrad_ub : Real.sqrt (κ / 4 + 2 * (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4) ≤ (utrad : ℝ) / 10 ^ 6 := by
    have hc : 4096 * (ukap : ℝ) * 10 ^ 9 * (10 ^ 6) ^ 2 +
        578 * (uz2 : ℝ) ^ 2 * (10 ^ 6) ^ 2 ≤
        4 * 4096 * (utrad : ℝ) ^ 2 * (10 ^ 9) ^ 2 := by
      have : ((4096 * ukap * D2_simp * D_simp * D_simp +
          578 * uz2 * uz2 * D_simp * D_simp : Int) : ℝ) ≤
          ((4 * 4096 * utrad * utrad * D2_simp * D2_simp : Int) : ℝ) := by exact_mod_cast htrad_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    have hz4 : z ^ 4 ≤ ((uz2 : ℝ) / 10 ^ 9) ^ 2 := by
      have hsq : (z ^ 2) ^ 2 ≤ ((uz2 : ℝ) / 10 ^ 9) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg z) hz2_ub 2
      linarith
    rw [hk, Real.sqrt_le_left (by positivity)]; nlinarith only [hκ_ub, hz4, hc]
  have ht_ub : t ≤ (ut : ℝ) / 10 ^ 6 := by
    have hc : (urz : ℝ) + 8 * (utrad : ℝ) ≤ 16 * (ut : ℝ) := by
      have : ((urz + 8 * utrad : Int) : ℝ) ≤ ((16 * ut : Int) : ℝ) := by exact_mod_cast ht_c
      push_cast at this; linarith
    rw [hb1] at ht_le; linarith
  have he1_ub : e1 ≤ (6 * (uz2 : ℝ) + (ud : ℝ)) / 10 ^ 9 := by dsimp only [e1]; linarith
  have he1rt_ub : Real.sqrt e1 ≤ (ue1rt : ℝ) / 10 ^ 6 := by
    have hc : (6 * (uz2 : ℝ) + (ud : ℝ)) * (10 ^ 6) ^ 2 ≤ (ue1rt : ℝ) ^ 2 * 10 ^ 9 := by
      have : (((6 * uz2 + ud) * D_simp * D_simp : Int) : ℝ) ≤
          ((ue1rt * ue1rt * D2_simp : Int) : ℝ) := by exact_mod_cast he1rt_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    rw [Real.sqrt_le_left (by positivity)]; nlinarith only [he1_ub, hc]
  have hg_lt : (ue1rt : ℝ) < 10 ^ 6 := by
    have : (ue1rt : ℝ) < (D_simp : ℝ) := by exact_mod_cast hg_c
    rw [hD] at this; linarith
  have hg_lb : 2 * (1 - (ue1rt : ℝ) / 10 ^ 6) ≤ g := by dsimp only [g]; linarith
  have hg_pos : 0 < g := by linarith
  have hs0_ub : s0 ≤ (us0 : ℝ) / 10 ^ 6 := by
    have hc : (6 * (uz2 : ℝ) + (ud : ℝ)) * (10 ^ 6) ^ 2 ≤
        (us0 : ℝ) * 4 * (10 ^ 6 - (ue1rt : ℝ)) * 10 ^ 9 := by
      have : (((6 * uz2 + ud) * D_simp * D_simp : Int) : ℝ) ≤
          ((us0 * 4 * (D_simp - ue1rt) * D2_simp : Int) : ℝ) := by exact_mod_cast hs0_c
      push_cast at this; rw [hD, hD2] at this; convert this using 1 <;> ring
    dsimp only [s0]
    rw [div_le_iff₀ (by positivity)]
    have h4g : 4 * (1 - (ue1rt : ℝ) / 10 ^ 6) ≤ 2 * g := by linarith
    have hmul : (us0 : ℝ) / 10 ^ 6 * (4 * (1 - (ue1rt : ℝ) / 10 ^ 6)) ≤
        (us0 : ℝ) / 10 ^ 6 * (2 * g) :=
      mul_le_mul_of_nonneg_left h4g (by positivity)
    nlinarith only [he1_ub, hc, hmul]
  have hs0_nn : 0 ≤ s0 := div_nonneg (by dsimp only [e1]; positivity) (by positivity)
  have hs0rt_ub : Real.sqrt s0 ≤ (us0rt : ℝ) / 10 ^ 6 := by
    have hc : (us0 : ℝ) * 10 ^ 6 ≤ (us0rt : ℝ) ^ 2 := by
      have : ((us0 * D_simp : Int) : ℝ) ≤ ((us0rt * us0rt : Int) : ℝ) := by exact_mod_cast hs0rt_c
      push_cast at this; rw [hD] at this; convert this using 1 <;> ring
    rw [Real.sqrt_le_left (by positivity)]; nlinarith only [hs0_ub, hc]
  have hL2rt_lt : (ut : ℝ) + (us0rt : ℝ) < 10 ^ 6 := by
    have : ((ut + us0rt : Int) : ℝ) < (D_simp : ℝ) := by exact_mod_cast hL2_c
    push_cast at this; rw [hD] at this; linarith
  have hL2rt_ub : t + Real.sqrt s0 ≤ ((ut : ℝ) + (us0rt : ℝ)) / 10 ^ 6 := by linarith
  have hL2_ub : L2 ≤ (((ut : ℝ) + (us0rt : ℝ)) / 10 ^ 6) ^ 2 := by
    dsimp only [L2]; exact pow_le_pow_left₀ (by positivity) hL2rt_ub 2
  have hL2_lt : L2 < 1 := by
    have h1 : ((ut : ℝ) + (us0rt : ℝ)) / 10 ^ 6 < 1 := by linarith
    have h2 : (((ut : ℝ) + (us0rt : ℝ)) / 10 ^ 6) ^ 2 < 1 := by nlinarith only [h1, h6R, h9R]
    linarith
  have hE_ub : E ≤ (uE : ℝ) / 10 ^ 6 := by
    have hc : 259 * ((uq0 : ℝ) * 10 ^ 6 + 2 * ((ut : ℝ) + (us0rt : ℝ)) ^ 2) +
        178 * (us0 : ℝ) * 10 ^ 6 ≤ 259 * (uE : ℝ) * 10 ^ 6 := by
      have : ((259 * (uq0 * D_simp + 2 * ((ut + us0rt) * (ut + us0rt))) +
          178 * us0 * D_simp : Int) : ℝ) ≤ ((259 * uE * D_simp : Int) : ℝ) := by
        exact_mod_cast hE_c
      push_cast at this; rw [hD] at this; convert this using 1 <;> ring
    dsimp only [E]; rw [ha]; nlinarith only [hq0_ub, hL2_ub, hs0_ub, hc]
  have hlo_pos_c : 259 * (uE : ℝ) < 89 * 10 ^ 6 := by
    have : ((259 * uE : Int) : ℝ) < ((89 * D_simp : Int) : ℝ) := by exact_mod_cast hlo_c
    push_cast at this; rw [hD] at this; linarith
  have hlo_lb : (89 * 10 ^ 6 - 259 * (uE : ℝ)) / (518 * 10 ^ 6) ≤ l_lo := by
    dsimp only [l_lo]; rw [ha]; linarith
  have hlo_pos : 0 < l_lo := by linarith
  have hE_nn : 0 ≤ E := by dsimp only [E, L2]; rw [ha]; positivity
  have hhi_lt : l_hi < 1 / 2 := by dsimp only [l_hi]; rw [ha]; linarith
  have hlo_le_half : l_lo ≤ 1 / 2 := by dsimp only [l_lo, l_hi] at hhi_lt ⊢; rw [ha] at hhi_lt ⊢; linarith
  have hlrad_le : (lrad : ℝ) / 10 ^ 6 ≤ Real.sqrt (l_lo * (1 - l_lo)) := by
    set lo_r : ℝ := (89 * 10 ^ 6 - 259 * (uE : ℝ)) / (518 * 10 ^ 6)
    have hlo_r_pos : 0 < lo_r := by dsimp only [lo_r]; linarith
    have hmono : lo_r * (1 - lo_r) ≤ l_lo * (1 - l_lo) := by
      have h1 : l_lo - lo_r ≥ 0 := by linarith
      have h2 : 1 - l_lo - lo_r ≥ 0 := by dsimp only [lo_r]; linarith
      nlinarith only [h1, h2]
    have hc : (lrad : ℝ) ^ 2 * 518 ^ 2 ≤
        (89 * 10 ^ 6 - 259 * (uE : ℝ)) * (518 * 10 ^ 6 - (89 * 10 ^ 6 - 259 * (uE : ℝ))) := by
      have : ((lrad * lrad * 518 * 518 : Int) : ℝ) ≤
          (((89 * D_simp - 259 * uE) * (518 * D_simp - (89 * D_simp - 259 * uE)) : Int) : ℝ) := by
        exact_mod_cast hlrad_c
      push_cast at this; rw [hD] at this; convert this using 1 <;> ring
    apply Real.le_sqrt_of_sq_le
    have hsq : ((lrad : ℝ) / 10 ^ 6) ^ 2 ≤ lo_r * (1 - lo_r) := by
      dsimp only [lo_r]; nlinarith only [hc]
    linarith
  have hsq2 : Real.sqrt 2 ≤ 1414214 / 10 ^ 6 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hL2_rt_eq : Real.sqrt L2 = t + Real.sqrt s0 := Real.sqrt_sq (by positivity)
  have hB_ub : B ≤ ((2414214 * ((ut : ℝ) + (us0rt : ℝ)) ^ 2 +
      2 * (10 ^ 6) ^ 2 * ((ut : ℝ) + (us0rt : ℝ))) / (10 ^ 6) ^ 3) +
      (89 / 259) * ((2414214 * (us0 : ℝ) * 10 ^ 6 + 2 * (10 ^ 6) ^ 2 * (us0rt : ℝ)) / (10 ^ 6) ^ 3) := by
    dsimp only [B]
    rw [hL2_rt_eq, ha]
    have h1 : (1 + Real.sqrt 2) * L2 ≤
        (2414214 / 10 ^ 6) * (((ut : ℝ) + (us0rt : ℝ)) / 10 ^ 6) ^ 2 :=
      mul_le_mul (by linarith) hL2_ub (sq_nonneg _) (by norm_num)
    have h2 : (1 + Real.sqrt 2) * s0 ≤ (2414214 / 10 ^ 6) * ((us0 : ℝ) / 10 ^ 6) :=
      mul_le_mul (by linarith) hs0_ub hs0_nn (by norm_num)
    nlinarith only [h1, h2, hL2rt_ub, hs0rt_ub]
  have hfin : 259 * (2414214 * ((ut : ℝ) + (us0rt : ℝ)) ^ 2 +
        2 * (10 ^ 6) ^ 2 * ((ut : ℝ) + (us0rt : ℝ))) +
      89 * (2414214 * (us0 : ℝ) * 10 ^ 6 + 2 * (10 ^ 6) ^ 2 * (us0rt : ℝ)) +
      259 * (uq0 : ℝ) * (10 ^ 6) ^ 2 < 259 * 2 * (lrad : ℝ) * (10 ^ 6) ^ 2 := by
    have : ((259 * (2414214 * ((ut + us0rt) * (ut + us0rt)) + 2 * D_simp * D_simp * (ut + us0rt)) +
        89 * (2414214 * us0 * D_simp + 2 * D_simp * D_simp * us0rt) +
        259 * uq0 * D_simp * D_simp : Int) : ℝ) <
        ((259 * 2 * lrad * D_simp * D_simp : Int) : ℝ) := by exact_mod_cast hfin_c
    push_cast at this; rw [hD] at this; convert this using 1 <;> ring
  exact ⟨hg_pos, hL2_lt, hlo_pos, hhi_lt, by nlinarith only [hB_ub, hq0_ub, hlrad_le, hfin]⟩

private lemma checkR2Tree_sound (tr : R2Tree) :
    ∀ xl xh yl yh vl vh : Int,
      checkR2Tree tr xl xh yl yh vl vh = true →
      ∀ x y v z δ q0 κ t : ℝ,
        0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ v → v ≤ 1 →
        (xl : ℝ) ≤ (S_simp : ℝ) * x → (S_simp : ℝ) * x ≤ (xh : ℝ) →
        (yl : ℝ) ≤ (S_simp : ℝ) * y → (S_simp : ℝ) * y ≤ (yh : ℝ) →
        (vl : ℝ) ≤ (S_simp : ℝ) * v → (S_simp : ℝ) * v ≤ (vh : ℝ) →
        0 ≤ z → 0 ≤ δ → 0 ≤ q0 → 0 ≤ κ → 0 ≤ t →
        C2_ssn * z ^ 2 = eps_jsp * x →
        K_rw * δ = eps_jsp * (1 - x) * y →
        (p_rw + c_rw) * q0 ^ 2 = eps_jsp * (1 - x) * (1 - y) * v →
        κ ≤ eps_jsp * (1 - x) * (1 - y) * (1 - v) →
        t ≤ ((b_rw - 1) * Real.sqrt 2 * z +
          Real.sqrt (κ / 4 + 2 * (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2 →
        let e1 : ℝ := 6 * z ^ 2 + δ
        let g : ℝ := 2 - 2 * Real.sqrt e1
        let s0 : ℝ := e1 / (2 * g)
        let L2 : ℝ := (t + Real.sqrt s0) ^ 2
        let E : ℝ := q0 + 2 * L2 + 2 * a_ssn * s0
        let l_lo : ℝ := (a_ssn - E) / 2
        let l_hi : ℝ := (a_ssn + E) / 2
        let B : ℝ := (1 + Real.sqrt 2) * L2 + 2 * Real.sqrt L2 +
          a_ssn * ((1 + Real.sqrt 2) * s0 + 2 * Real.sqrt s0)
        0 < g ∧ L2 < 1 ∧ 0 < l_lo ∧ l_hi < 1 / 2 ∧
          q0 < 2 * Real.sqrt (l_lo * (1 - l_lo)) - B := by
  induction tr with
  | L uz2 ud uq0 ukap urz utrad ut ue1rt us0 us0rt uE lrad =>
    intro xl xh yl yh vl vh hchk x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hvh
      hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
    exact checkR2Leaf_sound xl xh yl yh vl vh uz2 ud uq0 ukap urz utrad ut ue1rt us0 us0rt uE lrad
      hchk x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hvh hz hδ hq0 hκ ht0
      hz2 hδe hq0e hκe hte
  | N ax mid l r ihl ihr =>
    intro xl xh yl yh vl vh hchk x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hvh
      hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
    unfold checkR2Tree at hchk
    by_cases h0 : ax = 0
    · subst h0; simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
      rcases le_total ((S_simp : ℝ) * x) (mid : ℝ) with hm | hm
      · exact ihl _ _ _ _ _ _ hchk.1 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hm hyl hyh hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
      · exact ihr _ _ _ _ _ _ hchk.2 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hm hxh hyl hyh hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
    · by_cases h1 : ax = 1
      · subst h1
        simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, Bool.and_eq_true] at hchk
        rcases le_total ((S_simp : ℝ) * y) (mid : ℝ) with hm | hm
        · exact ihl _ _ _ _ _ _ hchk.1 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hm hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
        · exact ihr _ _ _ _ _ _ hchk.2 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hm hyh hvl hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
      · by_cases h2 : ax = 2
        · subst h2
          simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
          rcases le_total ((S_simp : ℝ) * v) (mid : ℝ) with hm | hm
          · exact ihl _ _ _ _ _ _ hchk.1 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hvl hm hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
          · exact ihr _ _ _ _ _ _ hchk.2 x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1 hxl hxh hyl hyh hm hvh hz hδ hq0 hκ ht0 hz2 hδe hq0e hκe hte
        · have hb0 : (ax == 0) = false := beq_false_of_ne h0
          have hb1 : (ax == 1) = false := beq_false_of_ne h1
          have hb2 : (ax == 2) = false := beq_false_of_ne h2
          simp [hb0, hb1, hb2] at hchk

/-- **Section 4 unconditional `(2, 3)` simplex certificate**:
On the entire nonnegative deficit simplex (Eq. 1) with Eq. (2), `g > 0`, `L2 < 1`,
`0 < l_lo ≤ l_hi < 1/2`, and `2 √(l_lo (1 - l_lo)) - B > q0`. -/
theorem sec4_r2_simplex_contradiction (z δ q0 κ t : ℝ)
    (hz : 0 ≤ z) (hδ : 0 ≤ δ) (hq0 : 0 ≤ q0) (hκ : 0 ≤ κ) (ht0 : 0 ≤ t)
    (hEq1 : C2_ssn * z ^ 2 + K_rw * δ + (p_rw + c_rw) * q0 ^ 2 + κ ≤ eps_jsp)
    (ht_le : t ≤ ((b_rw - 1) * Real.sqrt 2 * z +
      Real.sqrt (κ / 4 + 2 * (b_rw ^ 2 - 1) ^ 2 * z ^ 4 / 4)) / 2) :
    let e1 : ℝ := 6 * z ^ 2 + δ
    let g : ℝ := 2 - 2 * Real.sqrt e1
    let s0 : ℝ := e1 / (2 * g)
    let L2 : ℝ := (t + Real.sqrt s0) ^ 2
    let E : ℝ := q0 + 2 * L2 + 2 * a_ssn * s0
    let l_lo : ℝ := (a_ssn - E) / 2
    let l_hi : ℝ := (a_ssn + E) / 2
    let B : ℝ := (1 + Real.sqrt 2) * L2 + 2 * Real.sqrt L2 +
      a_ssn * ((1 + Real.sqrt 2) * s0 + 2 * Real.sqrt s0)
    0 < g ∧ L2 < 1 ∧ 0 < l_lo ∧ l_hi < 1 / 2 ∧
      q0 < 2 * Real.sqrt (l_lo * (1 - l_lo)) - B := by
  have hC2 : 0 ≤ C2_ssn := by unfold C2_ssn K_rw p_rw b_rw c_rw; norm_num
  have hK : 0 ≤ K_rw := by unfold K_rw p_rw b_rw c_rw; norm_num
  have hpc : 0 ≤ p_rw + c_rw := by unfold p_rw b_rw c_rw; norm_num
  rcases simplex_parametrization (C2_ssn * z ^ 2) (K_rw * δ) ((p_rw + c_rw) * q0 ^ 2) κ eps_jsp
    (by positivity) (by positivity) (by positivity) hκ jsp_params_exact.2.2 hEq1 with
    ⟨x, y, v, hx0, hx1, hy0, hy1, hv0, hv1, hA, hB, hC, hE⟩
  have hS : (0 : ℝ) ≤ (S_simp : ℝ) := by unfold S_simp; norm_num
  exact checkR2Tree_sound r2Tree 0 S_simp 0 S_simp 0 S_simp r2Tree_valid
    x y v z δ q0 κ t hx0 hx1 hy0 hy1 hv0 hv1
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    hz hδ hq0 hκ ht0 hA hB hC hE ht_le

end IsotropicZeroErrorSchmidt.JointSlackParity
