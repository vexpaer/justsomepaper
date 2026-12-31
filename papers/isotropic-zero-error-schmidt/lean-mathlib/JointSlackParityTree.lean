import Mathlib
import ReweightedSymmetryGapCore
import SingleSiteNonattainmentCore

/-!
# Joint Slack and Compressed Parity Obstructions for Rank-Five Product-Unitary Symmetries

Unconditional Lean 4 + Mathlib formalization of Section 5 of
`papers/isotropic-zero-error-schmidt/rank-five-joint-slack-parity/paper.tex`
(aligned with `main` commit `64367110`):
- Sharpened signed Pauli-profile cap `N_jsp = 11149 / 400 = 27.8725`,
  joint deficit budget `eps_jsp = M_rw - N_jsp = 4359 / 103600`.
- Exact 64-leaf integer convex-combination certificate tree (`comboTree`) proving
  `min(D_rw x y u v, min(B_rw x y u v, H_rw x y u v)) ≤ 11149 / 10` (`40 * N_jsp`)
  for all reals `0 ≤ u ≤ x ≤ 1`, `0 ≤ v ≤ y ≤ 1`, with zero `sqrt` calls and zero division
  in the checker (verified by kernel `rfl`).
- Low-polarization three-site bounds (`≤ 1101 / 40 = 27.525 < N_jsp`) for opposite axial signs
  and for `(s, t) ∈ [0, 1] × [0, 2]`.
- All inherited 1-, 2-, 3-, and 4-active-site margins strictly below `N_jsp`.

Note: The unrestricted four-copy rank-five endpoint (`PC-91399` / `#13865`) remains open and is
not claimed here.
-/

open IsotropicZeroErrorSchmidt.ReweightedSymmetryGap
open IsotropicZeroErrorSchmidt.SingleSiteNonattainment

namespace IsotropicZeroErrorSchmidt.JointSlackParity

/-! ## Section 0: Sharpened Cap and Joint Deficit Budget -/

/-- Sharpened signed Pauli-profile cap `N = 11149 / 400 = 27.8725`. -/
noncomputable def N_jsp : ℝ := 11149 / 400

/-- Joint deficit budget `ε = M - N = 57839/2072 - 11149/400 = 4359/103600`. -/
noncomputable def eps_jsp : ℝ := M_rw - N_jsp

theorem jsp_params_exact :
    N_jsp = 11149 / 400 ∧ eps_jsp = 4359 / 103600 ∧ 0 < eps_jsp := by
  simp only [eps_jsp, N_jsp, M_rw, K_rw, p_rw, b_rw, c_rw]
  norm_num

/-! ## Section 5: 64-Leaf Exact Integer Convex-Combination Certificate Tree -/

def S_jsp : Int := 512
def SS_jsp : Int := S_jsp * S_jsp
def BOUND_jsp : Int := 11149 * SS_jsp

inductive ComboTree where
  | E : ComboTree
  | C : Int → Int → Int → Int → Int → Int → Int → ComboTree
  | N : Nat → Int → ComboTree → ComboTree → ComboTree
  deriving Repr

/-- Exact 1D quadratic upper bound on `a * t^2 + L * t` for `t ∈ [lo, hi]`. -/
def q1_ub_jsp (a L lo hi : Int) : Int :=
  let v1 := a * lo * lo + L * lo
  let v2 := a * hi * hi + L * hi
  let res := max v1 v2
  if a < 0 then
    let den := -2 * a
    if den * lo < L && L < den * hi then
      let v_vert := (L * L + 2 * den - 1) / (2 * den)
      max res v_vert
    else res
  else res

/-- Exact 2D quadratic upper bound on `A x^2 + B y^2 + C x y + Dx x + Dy y`
over `[xl, xh] × [yl, yh]` when `A + B + C ≥ 0`. -/
def quad2d_ub_jsp (A B C Dx Dy xl xh yl yh : Int) : Int :=
  let r1 := B * yl * yl + Dy * yl + q1_ub_jsp A (C * yl + Dx) xl xh
  let r2 := B * yh * yh + Dy * yh + q1_ub_jsp A (C * yh + Dx) xl xh
  let r3 := A * xl * xl + Dx * xl + q1_ub_jsp B (C * xl + Dy) yl yh
  let r4 := A * xh * xh + Dx * xh + q1_ub_jsp B (C * xh + Dy) yl yh
  max (max r1 r2) (max r3 r4)

/-- Exact integer upper bound on `p * q * (wD * D_rw + wB * B_rw + wH * H_rw) * SS_jsp`
at fixed corner `(u, v)` over `(x, y) ∈ [xl, xh] × [yl, yh]`. -/
def evalComboCorner (wD wB wH s1 s2 p q xl xh yl yh u v : Int) : Int :=
  let pq := p * q
  let alpha := 720 * p * (p + q)
  let beta := 720 * q * (p + q)
  let Ax := pq * (wD * (-56 + 400 * s1) + wB * (-536 + 720 * s1) + wH * (4 + 360 * s1))
  let Ay := pq * (wD * (-56 + 400 * s2) + wB * (-536 + 720 * s2) + wH * (4 + 360 * s2))
  let Cxy := pq * (wD * 2032 + wB * 1712 + wH * 2072)
  let const0 := pq * (wD * 1741 + wB * 1221 + wH * 1086) * SS_jsp
  let uv_D := (320 + 400 * s1) * u * u - 800 * s1 * S_jsp * u +
              (320 + 400 * s2) * v * v - 800 * s2 * S_jsp * v
  let uv_B := (320 + 720 * s1) * u * u + (320 - 1440 * s1) * S_jsp * u +
              (320 + 720 * s2) * v * v + (320 - 1440 * s2) * S_jsp * v - 320 * u * v
  let uv_H0 := (320 + 360 * s1) * u * u + (680 - 720 * s1) * S_jsp * u +
               (320 + 360 * s2) * v * v + (680 - 720 * s2) * S_jsp * v - 680 * u * v
  let uv_val := pq * (wD * uv_D + wB * uv_B + wH * uv_H0) -
                wH * (alpha * (S_jsp - v) * u + beta * S_jsp * v)
  let Dx := pq * (-904 * wD - 104 * wB - 1004 * wH) * S_jsp + wH * alpha * (S_jsp - v)
  let Dy := pq * (-2296 * wD - 1496 * wB - 2396 * wH) * S_jsp + wH * beta * S_jsp
  const0 + uv_val + quad2d_ub_jsp Ax Ay Cxy Dx Dy xl xh yl yh

def evalComboBox (wD wB wH s1 s2 p q xl xh yl yh ul uh vl vh : Int) : Int :=
  max (max (evalComboCorner wD wB wH s1 s2 p q xl xh yl yh ul vl)
           (evalComboCorner wD wB wH s1 s2 p q xl xh yl yh ul vh))
      (max (evalComboCorner wD wB wH s1 s2 p q xl xh yl yh uh vl)
           (evalComboCorner wD wB wH s1 s2 p q xl xh yl yh uh vh))

def checkComboTree : ComboTree → Int → Int → Int → Int → Int → Int → Int → Int → Bool
  | t, xl, xh, yl, yh, ul, uh, vl, vh =>
    if ul > xh || vl > yh then true
    else
      let xl := max xl ul
      let yl := max yl vl
      let uh := min uh xh
      let vh := min vh yh
      match t with
      | .E => false
      | .C wD wB wH s1 s2 p q =>
        0 ≤ wD && 0 ≤ wB && 0 ≤ wH && 0 < wD + wB + wH &&
        (s1 == 0 || s1 == 1) && (s2 == 0 || s2 == 1) &&
        0 < p && 0 < q &&
        10 * evalComboBox wD wB wH s1 s2 p q xl xh yl yh ul uh vl vh ≤
          (wD + wB + wH) * p * q * BOUND_jsp
      | .N ax mid l r =>
        if ax == 0 then
          checkComboTree l xl mid yl yh ul uh vl vh && checkComboTree r mid xh yl yh ul uh vl vh
        else if ax == 1 then
          checkComboTree l xl xh yl mid ul uh vl vh && checkComboTree r xl xh mid yh ul uh vl vh
        else if ax == 2 then
          checkComboTree l xl xh yl yh ul mid vl vh && checkComboTree r xl xh yl yh mid uh vl vh
        else if ax == 3 then
          checkComboTree l xl xh yl yh ul uh vl mid && checkComboTree r xl xh yl yh ul uh mid vh
        else false

open ComboTree in
def comboTree : ComboTree :=
(N 0 256 (N 1 256 (N 0 128 (N 1 128 (N 0 64 (N 1 64 (N 0 32 (N 1 32 (C 0 0 1 0 0 9 10) (C 0 0 1 0 0 13 10)) (N 1 32 (C 0 0 1 0 0 3 5) (C 0 0 1 0 0 9 10))) (C 0 1 0 0 1 1 1)) (N 1 64 (N 2 64 (N 0 96 (N 1 32 (C 0 0 1 0 0 1 2) (C 0 0 1 0 0 7 10)) (N 1 32 (N 2 32 (N 0 112 (C 0 2 18 0 0 1 2) (N 1 16 (C 0 0 1 0 0 3 10) (N 2 16 (N 3 16 (N 0 120 (N 1 24 (C 0 0 1 0 0 11 25) (N 2 8 (N 3 8 (N 0 116 (C 0 4 16 0 0 1 2) (N 1 28 (C 0 6 14 0 0 47 100) (C 0 8 12 0 0 2 5))) (C 0 1 0 0 1 1 1)) (C 0 0 1 0 0 1 2))) (N 1 24 (C 0 6 14 0 0 43 100) (N 2 8 (N 3 8 (N 0 124 (N 1 28 (C 0 7 13 0 0 47 100) (C 0 1 0 0 1 1 1)) (C 0 9 11 0 0 2 5)) (C 0 1 0 0 1 1 1)) (C 0 7 13 0 0 2 5)))) (C 0 1 0 0 1 1 1)) (C 0 0 1 0 0 1 2)))) (C 0 0 1 0 0 1 2)) (C 0 7 13 0 0 3 5))) (C 0 1 0 1 1 1 1)) (C 0 1 0 1 1 1 1))) (C 0 1 0 0 1 1 1)) (N 1 128 (N 2 128 (N 0 192 (N 1 64 (N 2 64 (N 0 160 (N 1 32 (N 2 32 (N 0 144 (N 1 16 (C 0 0 1 0 0 3 10) (N 2 16 (N 3 16 (N 0 136 (N 1 24 (C 0 7 13 0 0 2 5) (C 0 8 12 0 0 2 5)) (C 0 8 12 0 0 2 5)) (C 0 1 0 0 1 1 1)) (C 0 5 15 0 0 2 5))) (C 0 8 12 0 0 2 5)) (C 0 0 1 0 0 1 2)) (C 0 7 13 0 0 1 2)) (N 1 32 (C 0 7 13 0 0 2 5) (C 0 8 12 0 0 1 2))) (C 0 1 0 1 1 1 1)) (C 0 1 0 1 1 1 1)) (N 1 64 (C 0 8 12 0 0 1 2) (C 0 1 0 0 1 1 1))) (C 0 1 0 1 0 1 1)) (C 1 0 0 1 1 1 1))) (C 1 0 0 0 0 1 1)) (N 1 256 (N 2 256 (N 0 384 (N 1 128 (N 2 128 (C 0 11 9 0 0 1 2) (C 0 1 0 1 0 1 1)) (C 1 0 0 0 0 1 1)) (C 1 0 0 0 1 1 1)) (N 0 384 (C 0 1 0 1 0 1 1) (N 1 128 (N 2 384 (C 1 0 0 1 0 1 1) (N 0 448 (C 1 0 0 1 1 1 1) (N 1 64 (N 2 448 (C 1 0 0 1 0 1 1) (N 0 480 (C 1 0 0 1 0 1 1) (N 1 32 (N 2 480 (C 1 0 0 1 0 1 1) (N 0 496 (C 1 0 0 1 0 1 1) (C 1 0 0 1 0 1 1))) (C 1 0 0 1 0 1 1)))) (C 1 0 0 1 0 1 1)))) (C 1 0 0 1 0 1 1)))) (N 2 256 (C 1 0 0 0 0 1 1) (N 3 256 (C 1 0 0 0 0 1 1) (C 1 0 0 0 1 1 1)))))

set_option maxRecDepth 200000 in
set_option maxHeartbeats 800000 in
/-- **Exact 64-leaf integer certificate validity** (zero `sqrt`s, zero division, checked by `rfl`). -/
theorem comboTree_valid :
    checkComboTree comboTree 0 S_jsp 0 S_jsp 0 S_jsp 0 S_jsp = true := by
  rfl

/-! ## Soundness of `checkComboTree` -/

private lemma quad1d_convex_le_jsp (a b c lo hi t : ℝ) (ha : 0 ≤ a)
    (hlo : lo ≤ t) (hhi : t ≤ hi) :
    a * t ^ 2 + b * t + c ≤ max (a * lo ^ 2 + b * lo + c) (a * hi ^ 2 + b * hi + c) := by
  by_cases hEq : hi = lo
  · have ht : t = lo := by linarith
    subst ht; exact le_max_left _ _
  · have hlt : lo < hi := lt_of_le_of_ne (by linarith) (Ne.symm hEq)
    rcases le_total (a * lo ^ 2 + b * lo + c) (a * hi ^ 2 + b * hi + c) with h | h
    · rw [max_eq_right h]
      have h1 : 0 ≤ (hi - t) * ((a * hi ^ 2 + b * hi + c) - (a * lo ^ 2 + b * lo + c)) :=
        mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr h)
      have h2 : 0 ≤ a * (hi - lo) * ((hi - t) * (t - lo)) :=
        mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (le_of_lt hlt)))
          (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo))
      have hid : (hi - lo) * ((a * hi ^ 2 + b * hi + c) - (a * t ^ 2 + b * t + c)) =
          (hi - t) * ((a * hi ^ 2 + b * hi + c) - (a * lo ^ 2 + b * lo + c)) +
          a * (hi - lo) * ((hi - t) * (t - lo)) := by ring
      nlinarith
    · rw [max_eq_left h]
      have h1 : 0 ≤ (t - lo) * ((a * lo ^ 2 + b * lo + c) - (a * hi ^ 2 + b * hi + c)) :=
        mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr h)
      have h2 : 0 ≤ a * (hi - lo) * ((hi - t) * (t - lo)) :=
        mul_nonneg (mul_nonneg ha (sub_nonneg.mpr (le_of_lt hlt)))
          (mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo))
      have hid : (hi - lo) * ((a * lo ^ 2 + b * lo + c) - (a * t ^ 2 + b * t + c)) =
          (t - lo) * ((a * lo ^ 2 + b * lo + c) - (a * hi ^ 2 + b * hi + c)) +
          a * (hi - lo) * ((hi - t) * (t - lo)) := by ring
      nlinarith

private lemma int_ceil_div_mul_ge_jsp (n d : Int) (hd : 0 < d) :
    (n : ℝ) ≤ (((n + d - 1) / d : Int) : ℝ) * (d : ℝ) := by
  have h1 : n ≤ (n + d - 1) / d * d := by
    have hdiv := Int.mul_ediv_add_emod (n + d - 1) d
    have hcomm : d * ((n + d - 1) / d) = (n + d - 1) / d * d := Int.mul_comm _ _
    have hlt := Int.emod_lt_of_pos (n + d - 1) hd
    omega
  exact_mod_cast h1

private lemma q1_ub_jsp_sound (a L lo hi : Int) (t : ℝ)
    (hlo : (lo : ℝ) ≤ t) (hhi : t ≤ (hi : ℝ)) :
    (a : ℝ) * t ^ 2 + (L : ℝ) * t ≤ (q1_ub_jsp a L lo hi : ℝ) := by
  unfold q1_ub_jsp
  by_cases ha : a < 0
  · simp only [ha, ↓reduceIte]
    have haR : (a : ℝ) < 0 := by exact_mod_cast ha
    set den : Int := -2 * a
    have hden_pos : 0 < den := by omega
    have h2den_pos : 0 < 2 * den := by omega
    by_cases hmid : den * lo < L ∧ L < den * hi
    · have hb : (decide (den * lo < L) && decide (L < den * hi)) = true := by
        simp [hmid.1, hmid.2]
      simp only [hb, ↓reduceIte, Int.cast_max]
      refine le_trans ?_ (le_max_right _ _)
      have hceil := int_ceil_div_mul_ge_jsp (L * L) (2 * den) h2den_pos
      have h2denR : ((2 * den : Int) : ℝ) = -4 * (a : ℝ) := by
        simp only [den]; push_cast; ring
      rw [h2denR] at hceil
      have hLL : ((L * L : Int) : ℝ) = (L : ℝ) ^ 2 := by push_cast; ring
      rw [hLL] at hceil
      have hsq : 0 ≤ (2 * (a : ℝ) * t + (L : ℝ)) ^ 2 := sq_nonneg _
      nlinarith
    · have hb : (decide (den * lo < L) && decide (L < den * hi)) = false := by
        by_cases h1 : den * lo < L
        · have h2 : ¬ (L < den * hi) := fun h2 => hmid ⟨h1, h2⟩
          simp [h1, h2]
        · simp [h1]
      simp only [hb, Bool.false_eq_true, ↓reduceIte, Int.cast_max]
      by_cases h1 : L ≤ den * lo
      · refine le_trans ?_ (le_max_left _ _)
        have h1R : (L : ℝ) ≤ -2 * (a : ℝ) * (lo : ℝ) := by
          have : (L : ℝ) ≤ ((den * lo : Int) : ℝ) := by exact_mod_cast h1
          simp only [den] at this; push_cast at this; linarith
        have hprod : (t - (lo : ℝ)) * ((a : ℝ) * (t + (lo : ℝ)) + (L : ℝ)) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hlo) (by nlinarith)
        push_cast; nlinarith
      · have h2 : den * hi ≤ L := by omega
        refine le_trans ?_ (le_max_right _ _)
        have h2R : -2 * (a : ℝ) * (hi : ℝ) ≤ (L : ℝ) := by
          have : ((den * hi : Int) : ℝ) ≤ (L : ℝ) := by exact_mod_cast h2
          simp only [den] at this; push_cast at this; linarith
        have hprod : ((hi : ℝ) - t) * ((a : ℝ) * (t + (hi : ℝ)) + (L : ℝ)) ≥ 0 :=
          mul_nonneg (sub_nonneg.mpr hhi) (by nlinarith)
        push_cast; nlinarith
  · simp only [ha, ↓reduceIte, Int.cast_max]
    have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (not_lt.mp ha)
    have h := quad1d_convex_le_jsp (a : ℝ) (L : ℝ) 0 (lo : ℝ) (hi : ℝ) t haR hlo hhi
    simp only [add_zero] at h
    have hlo_sq : (a : ℝ) * (lo : ℝ) ^ 2 = (a : ℝ) * (lo : ℝ) * (lo : ℝ) := by ring
    have hhi_sq : (a : ℝ) * (hi : ℝ) ^ 2 = (a : ℝ) * (hi : ℝ) * (hi : ℝ) := by ring
    rw [hlo_sq, hhi_sq] at h
    push_cast; exact h

private lemma quad2d_ub_jsp_sound (A B C Dx Dy xl xh yl yh : Int) (X Y : ℝ)
    (hABC : 0 ≤ A + B + C)
    (hxl : (xl : ℝ) ≤ X) (hxh : X ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ Y) (hyh : Y ≤ (yh : ℝ)) :
    (A : ℝ) * X ^ 2 + (B : ℝ) * Y ^ 2 + (C : ℝ) * X * Y +
      (Dx : ℝ) * X + (Dy : ℝ) * Y ≤
    (quad2d_ub_jsp A B C Dx Dy xl xh yl yh : ℝ) := by
  let Q : ℝ → ℝ → ℝ := fun x y =>
    (A : ℝ) * x ^ 2 + (B : ℝ) * y ^ 2 + (C : ℝ) * x * y + (Dx : ℝ) * x + (Dy : ℝ) * y
  have hQ_edge : ∀ x y : ℝ, (xl : ℝ) ≤ x → x ≤ (xh : ℝ) → (yl : ℝ) ≤ y → y ≤ (yh : ℝ) →
      (x = xl ∨ x = xh ∨ y = yl ∨ y = yh) →
      Q x y ≤ (quad2d_ub_jsp A B C Dx Dy xl xh yl yh : ℝ) := by
    intro x y hx1 hx2 hy1 hy2 hedge
    unfold quad2d_ub_jsp
    simp only [Int.cast_max]
    rcases hedge with rfl | rfl | rfl | rfl
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_right _ _))
      have hq := q1_ub_jsp_sound B (C * xl + Dy) yl yh y hy1 hy2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_right _ _))
      have hq := q1_ub_jsp_sound B (C * xh + Dy) yl yh y hy1 hy2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_left _ _) (le_max_left _ _))
      have hq := q1_ub_jsp_sound A (C * yl + Dx) xl xh x hx1 hx2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
    · refine le_trans ?_ (le_trans (le_max_right _ _) (le_max_left _ _))
      have hq := q1_ub_jsp_sound A (C * yh + Dx) xl xh x hx1 hx2
      push_cast at hq ⊢; dsimp only [Q]; nlinarith
  let s_neg : ℝ := max ((xl : ℝ) - X) ((yl : ℝ) - Y)
  let s_pos : ℝ := min ((xh : ℝ) - X) ((yh : ℝ) - Y)
  have hs_neg : s_neg ≤ 0 := max_le (by linarith) (by linarith)
  have hs_pos : 0 ≤ s_pos := le_min (by linarith) (by linarith)
  have hABC_R : (0 : ℝ) ≤ (A : ℝ) + (B : ℝ) + (C : ℝ) := by exact_mod_cast hABC
  have hdiag : Q X Y ≤ max (Q (X + s_neg) (Y + s_neg)) (Q (X + s_pos) (Y + s_pos)) := by
    have h := quad1d_convex_le_jsp ((A : ℝ) + (B : ℝ) + (C : ℝ))
      (2 * (A : ℝ) * X + 2 * (B : ℝ) * Y + (C : ℝ) * (X + Y) + (Dx : ℝ) + (Dy : ℝ))
      (Q X Y) s_neg s_pos 0 hABC_R hs_neg hs_pos
    have h0 : ((A : ℝ) + (B : ℝ) + (C : ℝ)) * 0 ^ 2 +
        (2 * (A : ℝ) * X + 2 * (B : ℝ) * Y + (C : ℝ) * (X + Y) + (Dx : ℝ) + (Dy : ℝ)) * 0 +
        Q X Y = Q X Y := by ring
    have h1 : ∀ s : ℝ, ((A : ℝ) + (B : ℝ) + (C : ℝ)) * s ^ 2 +
        (2 * (A : ℝ) * X + 2 * (B : ℝ) * Y + (C : ℝ) * (X + Y) + (Dx : ℝ) + (Dy : ℝ)) * s +
        Q X Y = Q (X + s) (Y + s) := by
      intro s; dsimp only [Q]; ring
    rw [h0, h1 s_neg, h1 s_pos] at h
    exact h
  have hneg_in : Q (X + s_neg) (Y + s_neg) ≤ (quad2d_ub_jsp A B C Dx Dy xl xh yl yh : ℝ) := by
    apply hQ_edge (X + s_neg) (Y + s_neg)
    · have := le_max_left ((xl : ℝ) - X) ((yl : ℝ) - Y); linarith
    · linarith
    · have := le_max_right ((xl : ℝ) - X) ((yl : ℝ) - Y); linarith
    · linarith
    · rcases le_total ((xl : ℝ) - X) ((yl : ℝ) - Y) with h | h
      · right; right; left; dsimp only [s_neg]; rw [max_eq_right h]; ring
      · left; dsimp only [s_neg]; rw [max_eq_left h]; ring
  have hpos_in : Q (X + s_pos) (Y + s_pos) ≤ (quad2d_ub_jsp A B C Dx Dy xl xh yl yh : ℝ) := by
    apply hQ_edge (X + s_pos) (Y + s_pos)
    · linarith
    · have := min_le_left ((xh : ℝ) - X) ((yh : ℝ) - Y); linarith
    · linarith
    · have := min_le_right ((xh : ℝ) - X) ((yh : ℝ) - Y); linarith
    · rcases le_total ((xh : ℝ) - X) ((yh : ℝ) - Y) with h | h
      · right; left; dsimp only [s_pos]; rw [min_eq_left h]; ring
      · right; right; right; dsimp only [s_pos]; rw [min_eq_right h]; ring
  exact le_trans hdiag (max_le hneg_in hpos_in)

private lemma g_rw_lower_jsp (s1 s2 : Int) (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (x y u v : ℝ) :
    (s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2) ≤ g_rw x y u v := by
  unfold g_rw
  have h1 : (s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) ≤ max 0 (2 * u - u ^ 2 - x ^ 2) := by
    rcases hs1 with rfl | rfl <;> simp
  have h2 : (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2) ≤ max 0 (2 * v - v ^ 2 - y ^ 2) := by
    rcases hs2 with rfl | rfl <;> simp
  linarith

private lemma h_rw_amgm_pq (p q : Int) (_hp : 0 < p) (_hq : 0 < q) (x y u v : ℝ)
    (hux : u ≤ x) (hvy : v ≤ y) (hv1 : v ≤ 1) :
    (p : ℝ) * (q : ℝ) * h_rw x y u v ≤
      (p : ℝ) * ((p : ℝ) + (q : ℝ)) * ((1 - v) * (x - u)) +
      (q : ℝ) * ((p : ℝ) + (q : ℝ)) * (y - v) := by
  have ha1 : 0 ≤ (1 - v) * (x - u) := mul_nonneg (sub_nonneg.mpr hv1) (sub_nonneg.mpr hux)
  have ha2 : 0 ≤ y - v := sub_nonneg.mpr hvy
  set a := Real.sqrt ((1 - v) * (x - u))
  set b := Real.sqrt (y - v)
  have ha2' : a ^ 2 = (1 - v) * (x - u) := Real.sq_sqrt ha1
  have hb2' : b ^ 2 = y - v := Real.sq_sqrt ha2
  have hsq : 0 ≤ ((p : ℝ) * a - (q : ℝ) * b) ^ 2 := sq_nonneg _
  unfold h_rw
  change (p : ℝ) * (q : ℝ) * (a + b) ^ 2 ≤
      (p : ℝ) * ((p : ℝ) + (q : ℝ)) * ((1 - v) * (x - u)) +
      (q : ℝ) * ((p : ℝ) + (q : ℝ)) * (y - v)
  rw [← ha2', ← hb2']
  have hid : (p : ℝ) * ((p : ℝ) + (q : ℝ)) * a ^ 2 +
      (q : ℝ) * ((p : ℝ) + (q : ℝ)) * b ^ 2 -
      (p : ℝ) * (q : ℝ) * (a + b) ^ 2 =
      ((p : ℝ) * a - (q : ℝ) * b) ^ 2 := by ring
  linarith

set_option maxHeartbeats 400000 in
private lemma evalComboBox_sound (wD wB wH s1 s2 p q xl xh yl yh ul uh vl vh : Int)
    (hwD : 0 ≤ wD) (hwB : 0 ≤ wB) (hwH : 0 ≤ wH)
    (hs1 : s1 = 0 ∨ s1 = 1) (hs2 : s2 = 0 ∨ s2 = 1)
    (hp : 0 < p) (hq : 0 < q)
    (x y u v : ℝ) (hux : u ≤ x) (hvy : v ≤ y) (hv1 : v ≤ 1)
    (hxl : (xl : ℝ) ≤ (S_jsp : ℝ) * x) (hxh : (S_jsp : ℝ) * x ≤ (xh : ℝ))
    (hyl : (yl : ℝ) ≤ (S_jsp : ℝ) * y) (hyh : (S_jsp : ℝ) * y ≤ (yh : ℝ))
    (hul : (ul : ℝ) ≤ (S_jsp : ℝ) * u) (huh : (S_jsp : ℝ) * u ≤ (uh : ℝ))
    (hvl : (vl : ℝ) ≤ (S_jsp : ℝ) * v) (hvh : (S_jsp : ℝ) * v ≤ (vh : ℝ)) :
    (p : ℝ) * (q : ℝ) * (SS_jsp : ℝ) *
      ((wD : ℝ) * D_rw x y u v + (wB : ℝ) * B_rw x y u v + (wH : ℝ) * H_rw x y u v) ≤
    (evalComboBox wD wB wH s1 s2 p q xl xh yl yh ul uh vl vh : ℝ) := by
  set X := (S_jsp : ℝ) * x
  set Y := (S_jsp : ℝ) * y
  set U := (S_jsp : ℝ) * u
  set V := (S_jsp : ℝ) * v
  have hSS : (SS_jsp : ℝ) = (S_jsp : ℝ) ^ 2 := by unfold SS_jsp; push_cast; ring
  have hg := g_rw_lower_jsp s1 s2 hs1 hs2 x y u v
  have hh := h_rw_amgm_pq p q hp hq x y u v hux hvy hv1
  have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hwDR : (0 : ℝ) ≤ (wD : ℝ) := by exact_mod_cast hwD
  have hwBR : (0 : ℝ) ≤ (wB : ℝ) := by exact_mod_cast hwB
  have hwHR : (0 : ℝ) ≤ (wH : ℝ) := by exact_mod_cast hwH
  have hSS_nn : (0 : ℝ) ≤ (SS_jsp : ℝ) := by unfold SS_jsp S_jsp; norm_num
  -- Define the exact upper-bounding polynomial F(U, V) at fixed (X, Y):
  let pqR : ℝ := (p : ℝ) * (q : ℝ)
  let alphaR : ℝ := 720 * (p : ℝ) * ((p : ℝ) + (q : ℝ))
  let betaR : ℝ := 720 * (q : ℝ) * ((p : ℝ) + (q : ℝ))
  let F : ℝ → ℝ → ℝ := fun U' V' =>
    pqR * ((wD : ℝ) * 1741 + (wB : ℝ) * 1221 + (wH : ℝ) * 1086) * (SS_jsp : ℝ) +
    pqR * ((wD : ℝ) * ((320 + 400 * (s1 : ℝ)) * U' ^ 2 - 800 * (s1 : ℝ) * (S_jsp : ℝ) * U' +
                       (320 + 400 * (s2 : ℝ)) * V' ^ 2 - 800 * (s2 : ℝ) * (S_jsp : ℝ) * V') +
           (wB : ℝ) * ((320 + 720 * (s1 : ℝ)) * U' ^ 2 + (320 - 1440 * (s1 : ℝ)) * (S_jsp : ℝ) * U' +
                       (320 + 720 * (s2 : ℝ)) * V' ^ 2 + (320 - 1440 * (s2 : ℝ)) * (S_jsp : ℝ) * V' -
                       320 * U' * V') +
           (wH : ℝ) * ((320 + 360 * (s1 : ℝ)) * U' ^ 2 + (680 - 720 * (s1 : ℝ)) * (S_jsp : ℝ) * U' +
                       (320 + 360 * (s2 : ℝ)) * V' ^ 2 + (680 - 720 * (s2 : ℝ)) * (S_jsp : ℝ) * V' -
                       680 * U' * V')) -
    (wH : ℝ) * (alphaR * ((S_jsp : ℝ) - V') * U' + betaR * (S_jsp : ℝ) * V') +
    (pqR * ((wD : ℝ) * (-56 + 400 * (s1 : ℝ)) + (wB : ℝ) * (-536 + 720 * (s1 : ℝ)) +
            (wH : ℝ) * (4 + 360 * (s1 : ℝ))) * X ^ 2 +
     pqR * ((wD : ℝ) * (-56 + 400 * (s2 : ℝ)) + (wB : ℝ) * (-536 + 720 * (s2 : ℝ)) +
            (wH : ℝ) * (4 + 360 * (s2 : ℝ))) * Y ^ 2 +
     pqR * ((wD : ℝ) * 2032 + (wB : ℝ) * 1712 + (wH : ℝ) * 2072) * X * Y +
     (pqR * (-904 * (wD : ℝ) - 104 * (wB : ℝ) - 1004 * (wH : ℝ)) * (S_jsp : ℝ) +
      (wH : ℝ) * alphaR * ((S_jsp : ℝ) - V')) * X +
     (pqR * (-2296 * (wD : ℝ) - 1496 * (wB : ℝ) - 2396 * (wH : ℝ)) * (S_jsp : ℝ) +
      (wH : ℝ) * betaR * (S_jsp : ℝ)) * Y)
  have hle_F : (p : ℝ) * (q : ℝ) * (SS_jsp : ℝ) *
      ((wD : ℝ) * D_rw x y u v + (wB : ℝ) * B_rw x y u v + (wH : ℝ) * H_rw x y u v) ≤ F U V := by
    have hD_le : D_rw x y u v ≤
        1741 - 904 * x - 2296 * y - 56 * (x ^ 2 + y ^ 2) + 2032 * x * y +
        320 * (u ^ 2 + v ^ 2) -
        400 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2)) := by
      unfold D_rw; linarith
    have hB_le : B_rw x y u v ≤
        1221 - 104 * x - 1496 * y - 536 * (x ^ 2 + y ^ 2) + 1712 * x * y +
        320 * (u ^ 2 + v ^ 2 + (u + v - u * v)) -
        720 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2)) := by
      unfold B_rw; linarith
    have hH_le : (p : ℝ) * (q : ℝ) * H_rw x y u v ≤
        (p : ℝ) * (q : ℝ) * (1086 - 1004 * x - 2396 * y + 4 * (x ^ 2 + y ^ 2) + 2072 * x * y +
          320 * (u ^ 2 + v ^ 2) + 680 * (u + v - u * v) -
          360 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2))) +
        720 * ((p : ℝ) * ((p : ℝ) + (q : ℝ)) * ((1 - v) * (x - u)) +
               (q : ℝ) * ((p : ℝ) + (q : ℝ)) * (y - v)) := by
      unfold H_rw
      have hpq_pos : 0 < (p : ℝ) * (q : ℝ) := mul_pos hpR hqR
      nlinarith
    have hcomb : (p : ℝ) * (q : ℝ) *
        ((wD : ℝ) * D_rw x y u v + (wB : ℝ) * B_rw x y u v + (wH : ℝ) * H_rw x y u v) ≤
        (p : ℝ) * (q : ℝ) * (wD : ℝ) *
          (1741 - 904 * x - 2296 * y - 56 * (x ^ 2 + y ^ 2) + 2032 * x * y +
           320 * (u ^ 2 + v ^ 2) -
           400 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2))) +
        (p : ℝ) * (q : ℝ) * (wB : ℝ) *
          (1221 - 104 * x - 1496 * y - 536 * (x ^ 2 + y ^ 2) + 1712 * x * y +
           320 * (u ^ 2 + v ^ 2 + (u + v - u * v)) -
           720 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2))) +
        (wH : ℝ) *
          ((p : ℝ) * (q : ℝ) * (1086 - 1004 * x - 2396 * y + 4 * (x ^ 2 + y ^ 2) + 2072 * x * y +
            320 * (u ^ 2 + v ^ 2) + 680 * (u + v - u * v) -
            360 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2))) +
           720 * ((p : ℝ) * ((p : ℝ) + (q : ℝ)) * ((1 - v) * (x - u)) +
                  (q : ℝ) * ((p : ℝ) + (q : ℝ)) * (y - v))) := by
      have hpq_nn : 0 ≤ (p : ℝ) * (q : ℝ) := le_of_lt (mul_pos hpR hqR)
      have hD_mul := mul_le_mul_of_nonneg_left hD_le (mul_nonneg hpq_nn hwDR)
      have hB_mul := mul_le_mul_of_nonneg_left hB_le (mul_nonneg hpq_nn hwBR)
      have hH_mul := mul_le_mul_of_nonneg_left hH_le hwHR
      have hsplit : (p : ℝ) * (q : ℝ) *
          ((wD : ℝ) * D_rw x y u v + (wB : ℝ) * B_rw x y u v + (wH : ℝ) * H_rw x y u v) =
          (p : ℝ) * (q : ℝ) * (wD : ℝ) * D_rw x y u v +
          (p : ℝ) * (q : ℝ) * (wB : ℝ) * B_rw x y u v +
          (wH : ℝ) * ((p : ℝ) * (q : ℝ) * H_rw x y u v) := by ring
      rw [hsplit]
      exact add_le_add (add_le_add hD_mul hB_mul) hH_mul
    have hmul := mul_le_mul_of_nonneg_left hcomb hSS_nn
    have hid : (SS_jsp : ℝ) *
        ((p : ℝ) * (q : ℝ) * (wD : ℝ) *
          (1741 - 904 * x - 2296 * y - 56 * (x ^ 2 + y ^ 2) + 2032 * x * y +
           320 * (u ^ 2 + v ^ 2) -
           400 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2))) +
         (p : ℝ) * (q : ℝ) * (wB : ℝ) *
          (1221 - 104 * x - 1496 * y - 536 * (x ^ 2 + y ^ 2) + 1712 * x * y +
           320 * (u ^ 2 + v ^ 2 + (u + v - u * v)) -
           720 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2))) +
         (wH : ℝ) *
          ((p : ℝ) * (q : ℝ) * (1086 - 1004 * x - 2396 * y + 4 * (x ^ 2 + y ^ 2) + 2072 * x * y +
            320 * (u ^ 2 + v ^ 2) + 680 * (u + v - u * v) -
            360 * ((s1 : ℝ) * (2 * u - u ^ 2 - x ^ 2) + (s2 : ℝ) * (2 * v - v ^ 2 - y ^ 2))) +
           720 * ((p : ℝ) * ((p : ℝ) + (q : ℝ)) * ((1 - v) * (x - u)) +
                  (q : ℝ) * ((p : ℝ) + (q : ℝ)) * (y - v)))) = F U V := by
      dsimp only [F, pqR, alphaR, betaR, X, Y, U, V]
      rw [hSS]
      set sR : ℝ := (S_jsp : ℝ)
      set pR : ℝ := (p : ℝ)
      set qR : ℝ := (q : ℝ)
      set wDR' : ℝ := (wD : ℝ)
      set wBR' : ℝ := (wB : ℝ)
      set wHR' : ℝ := (wH : ℝ)
      set s1R : ℝ := (s1 : ℝ)
      set s2R : ℝ := (s2 : ℝ)
      ring
    have hmul_lhs : (p : ℝ) * (q : ℝ) * (SS_jsp : ℝ) *
        ((wD : ℝ) * D_rw x y u v + (wB : ℝ) * B_rw x y u v + (wH : ℝ) * H_rw x y u v) =
        (SS_jsp : ℝ) * ((p : ℝ) * (q : ℝ) *
        ((wD : ℝ) * D_rw x y u v + (wB : ℝ) * B_rw x y u v + (wH : ℝ) * H_rw x y u v)) := by ring
    rw [hmul_lhs, ← hid]
    exact hmul
  -- Separate convexity of F in U and V gives max at the 4 corners of [ul, uh] × [vl, vh]:
  have hs1_nn : (0 : ℝ) ≤ (s1 : ℝ) := by rcases hs1 with rfl | rfl <;> norm_num
  have hs2_nn : (0 : ℝ) ≤ (s2 : ℝ) := by rcases hs2 with rfl | rfl <;> norm_num
  have hF_U : ∀ V' : ℝ, F U V' ≤ max (F (ul : ℝ) V') (F (uh : ℝ) V') := by
    intro V'
    let aU : ℝ := pqR * ((wD : ℝ) * (320 + 400 * (s1 : ℝ)) +
                         (wB : ℝ) * (320 + 720 * (s1 : ℝ)) +
                         (wH : ℝ) * (320 + 360 * (s1 : ℝ)))
    let bU : ℝ := pqR * ((wD : ℝ) * (-800 * (s1 : ℝ) * (S_jsp : ℝ)) +
                         (wB : ℝ) * ((320 - 1440 * (s1 : ℝ)) * (S_jsp : ℝ) - 320 * V') +
                         (wH : ℝ) * ((680 - 720 * (s1 : ℝ)) * (S_jsp : ℝ) - 680 * V')) -
                  (wH : ℝ) * alphaR * ((S_jsp : ℝ) - V')
    let cU : ℝ := F 0 V'
    have haU : 0 ≤ aU := by
      dsimp only [aU, pqR]; positivity
    have hEq : ∀ U' : ℝ, F U' V' = aU * U' ^ 2 + bU * U' + cU := by
      intro U'; dsimp only [F, aU, bU, cU]; ring
    rw [hEq U, hEq (ul : ℝ), hEq (uh : ℝ)]
    exact quad1d_convex_le_jsp aU bU cU (ul : ℝ) (uh : ℝ) U haU hul huh
  have hF_V : ∀ U' : ℝ, F U' V ≤ max (F U' (vl : ℝ)) (F U' (vh : ℝ)) := by
    intro U'
    let aV : ℝ := pqR * ((wD : ℝ) * (320 + 400 * (s2 : ℝ)) +
                         (wB : ℝ) * (320 + 720 * (s2 : ℝ)) +
                         (wH : ℝ) * (320 + 360 * (s2 : ℝ)))
    let bV : ℝ := pqR * ((wD : ℝ) * (-800 * (s2 : ℝ) * (S_jsp : ℝ)) +
                         (wB : ℝ) * ((320 - 1440 * (s2 : ℝ)) * (S_jsp : ℝ) - 320 * U') +
                         (wH : ℝ) * ((680 - 720 * (s2 : ℝ)) * (S_jsp : ℝ) - 680 * U')) +
                  (wH : ℝ) * (alphaR * U' - betaR * (S_jsp : ℝ) - alphaR * X)
    let cV : ℝ := F U' 0
    have haV : 0 ≤ aV := by
      dsimp only [aV, pqR]; positivity
    have hEq : ∀ V' : ℝ, F U' V' = aV * V' ^ 2 + bV * V' + cV := by
      intro V'; dsimp only [F, aV, bV, cV]; ring
    rw [hEq V, hEq (vl : ℝ), hEq (vh : ℝ)]
    exact quad1d_convex_le_jsp aV bV cV (vl : ℝ) (vh : ℝ) V haV hvl hvh
  have hF_corner : ∀ u0 v0 : Int,
      F (u0 : ℝ) (v0 : ℝ) ≤ (evalComboCorner wD wB wH s1 s2 p q xl xh yl yh u0 v0 : ℝ) := by
    intro u0 v0
    unfold evalComboCorner
    set pq := p * q
    set alpha := 720 * p * (p + q)
    set beta := 720 * q * (p + q)
    set Ax := pq * (wD * (-56 + 400 * s1) + wB * (-536 + 720 * s1) + wH * (4 + 360 * s1))
    set Ay := pq * (wD * (-56 + 400 * s2) + wB * (-536 + 720 * s2) + wH * (4 + 360 * s2))
    set Cxy := pq * (wD * 2032 + wB * 1712 + wH * 2072)
    set Dx := pq * (-904 * wD - 104 * wB - 1004 * wH) * S_jsp + wH * alpha * (S_jsp - v0)
    set Dy := pq * (-2296 * wD - 1496 * wB - 2396 * wH) * S_jsp + wH * beta * S_jsp
    have hABC : 0 ≤ Ax + Ay + Cxy := by
      have hpq_pos : 0 < pq := mul_pos hp hq
      have hs1_ge : 0 ≤ s1 := by rcases hs1 with rfl | rfl <;> omega
      have hs2_ge : 0 ≤ s2 := by rcases hs2 with rfl | rfl <;> omega
      have hsum : Ax + Ay + Cxy =
          pq * (wD * (1920 + 400 * s1 + 400 * s2) +
                wB * (640 + 720 * s1 + 720 * s2) +
                wH * (2080 + 360 * s1 + 360 * s2)) := by
        dsimp only [Ax, Ay, Cxy]; ring
      rw [hsum]
      exact mul_nonneg (le_of_lt hpq_pos) (by nlinarith)
    have hq2 := quad2d_ub_jsp_sound Ax Ay Cxy Dx Dy xl xh yl yh X Y hABC hxl hxh hyl hyh
    push_cast at hq2 ⊢
    dsimp only [F, pqR, alphaR, betaR, Ax, Ay, Cxy, Dx, Dy, pq, alpha, beta] at hq2 ⊢
    push_cast at hq2 ⊢
    linarith
  have h4 : F U V ≤
      max (max (F (ul : ℝ) (vl : ℝ)) (F (ul : ℝ) (vh : ℝ)))
          (max (F (uh : ℝ) (vl : ℝ)) (F (uh : ℝ) (vh : ℝ))) :=
    le_trans (hF_U V) (max_le
      (le_trans (hF_V (ul : ℝ)) (le_max_left _ _))
      (le_trans (hF_V (uh : ℝ)) (le_max_right _ _)))
  unfold evalComboBox
  simp only [Int.cast_max]
  exact le_trans (le_trans hle_F h4) (max_le
    (max_le (le_trans (hF_corner ul vl) (le_trans (le_max_left _ _) (le_max_left _ _)))
            (le_trans (hF_corner ul vh) (le_trans (le_max_right _ _) (le_max_left _ _))))
    (max_le (le_trans (hF_corner uh vl) (le_trans (le_max_left _ _) (le_max_right _ _)))
            (le_trans (hF_corner uh vh) (le_trans (le_max_right _ _) (le_max_right _ _)))))

private lemma checkComboTree_sound (t : ComboTree) :
    ∀ xl xh yl yh ul uh vl vh : Int,
      checkComboTree t xl xh yl yh ul uh vl vh = true →
      ∀ x y u v : ℝ,
        u ≤ x → v ≤ y → v ≤ 1 →
        (xl : ℝ) ≤ (S_jsp : ℝ) * x → (S_jsp : ℝ) * x ≤ (xh : ℝ) →
        (yl : ℝ) ≤ (S_jsp : ℝ) * y → (S_jsp : ℝ) * y ≤ (yh : ℝ) →
        (ul : ℝ) ≤ (S_jsp : ℝ) * u → (S_jsp : ℝ) * u ≤ (uh : ℝ) →
        (vl : ℝ) ≤ (S_jsp : ℝ) * v → (S_jsp : ℝ) * v ≤ (vh : ℝ) →
        min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v)) ≤ 11149 / 10 := by
  induction t with
  | E =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy _ _ hxh _ hyh hul _ hvl _
    unfold checkComboTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp [hbf] at hchk
  | C wD wB wH s1 s2 p q =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy hv1 hxl hxh hyl hyh hul huh hvl hvh
    unfold checkComboTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.or_eq_true,
        beq_iff_eq, decide_eq_true_eq] at hchk
      rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨hwD, hwB⟩, hwH⟩, hWpos⟩, hs1⟩, hs2⟩, hp⟩, hq⟩, hbd⟩
      have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
      have hxl' : ((max xl ul : Int) : ℝ) ≤ (S_jsp : ℝ) * x := by
        rw [Int.cast_max]; exact max_le hxl (by nlinarith)
      have hyl' : ((max yl vl : Int) : ℝ) ≤ (S_jsp : ℝ) * y := by
        rw [Int.cast_max]; exact max_le hyl (by nlinarith)
      have huh' : (S_jsp : ℝ) * u ≤ ((min uh xh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min huh (by nlinarith)
      have hvh' : (S_jsp : ℝ) * v ≤ ((min vh yh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min hvh (by nlinarith)
      have hbox := evalComboBox_sound wD wB wH s1 s2 p q (max xl ul) xh (max yl vl) yh
        ul (min uh xh) vl (min vh yh) hwD hwB hwH hs1 hs2 hp hq x y u v hux hvy hv1
        hxl' hxh hyl' hyh hul huh' hvl hvh'
      have hbdR : (10 : ℝ) * (evalComboBox wD wB wH s1 s2 p q (max xl ul) xh (max yl vl) yh
          ul (min uh xh) vl (min vh yh) : ℝ) ≤
          (((wD + wB + wH) * p * q * BOUND_jsp : Int) : ℝ) := by exact_mod_cast hbd
      have hBd : (((wD + wB + wH) * p * q * BOUND_jsp : Int) : ℝ) =
          ((wD : ℝ) + (wB : ℝ) + (wH : ℝ)) * (p : ℝ) * (q : ℝ) * 11149 * (SS_jsp : ℝ) := by
        unfold BOUND_jsp; push_cast; ring
      rw [hBd] at hbdR
      have hpR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
      have hqR : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hSS_pos : (0 : ℝ) < (SS_jsp : ℝ) := by unfold SS_jsp S_jsp; norm_num
      have hWR : (0 : ℝ) < (wD : ℝ) + (wB : ℝ) + (wH : ℝ) := by
        have : (0 : ℝ) < ((wD + wB + wH : Int) : ℝ) := by exact_mod_cast hWpos
        push_cast at this; linarith
      have hcomb_le : (wD : ℝ) * D_rw x y u v + (wB : ℝ) * B_rw x y u v + (wH : ℝ) * H_rw x y u v ≤
          ((wD : ℝ) + (wB : ℝ) + (wH : ℝ)) * (11149 / 10) := by
        have hpqSS : (0 : ℝ) < (p : ℝ) * (q : ℝ) * (SS_jsp : ℝ) := by positivity
        nlinarith
      have hmD : min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v)) ≤ D_rw x y u v :=
        min_le_left _ _
      have hmB : min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v)) ≤ B_rw x y u v :=
        le_trans (min_le_right _ _) (min_le_left _ _)
      have hmH : min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v)) ≤ H_rw x y u v :=
        le_trans (min_le_right _ _) (min_le_right _ _)
      have hwDR : (0 : ℝ) ≤ (wD : ℝ) := by exact_mod_cast hwD
      have hwBR : (0 : ℝ) ≤ (wB : ℝ) := by exact_mod_cast hwB
      have hwHR : (0 : ℝ) ≤ (wH : ℝ) := by exact_mod_cast hwH
      nlinarith
  | N ax mid l r ihl ihr =>
    intro xl xh yl yh ul uh vl vh hchk x y u v hux hvy hv1 hxl hxh hyl hyh hul huh hvl hvh
    unfold checkComboTree at hchk
    by_cases hemp : ul > xh ∨ vl > yh
    · rcases hemp with h | h
      · have hR : (xh : ℝ) < (ul : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
        nlinarith
      · have hR : (yh : ℝ) < (vl : ℝ) := by exact_mod_cast h
        have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
        nlinarith
    · push Not at hemp
      have hbf : (decide (ul > xh) || decide (vl > yh)) = false := by
        simp [not_lt.mpr hemp.1, not_lt.mpr hemp.2]
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at hchk
      have hS : (0 : ℝ) < (S_jsp : ℝ) := by unfold S_jsp; norm_num
      have hxl' : ((max xl ul : Int) : ℝ) ≤ (S_jsp : ℝ) * x := by
        rw [Int.cast_max]; exact max_le hxl (by nlinarith)
      have hyl' : ((max yl vl : Int) : ℝ) ≤ (S_jsp : ℝ) * y := by
        rw [Int.cast_max]; exact max_le hyl (by nlinarith)
      have huh' : (S_jsp : ℝ) * u ≤ ((min uh xh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min huh (by nlinarith)
      have hvh' : (S_jsp : ℝ) * v ≤ ((min vh yh : Int) : ℝ) := by
        rw [Int.cast_min]; exact le_min hvh (by nlinarith)
      by_cases h0 : ax = 0
      · subst h0
        simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
        rcases le_total ((S_jsp : ℝ) * x) (mid : ℝ) with hm | hm
        · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hm hyl' hyh hul huh' hvl hvh'
        · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hm hxh hyl' hyh hul huh' hvl hvh'
      · by_cases h1 : ax = 1
        · subst h1
          simp only [show (1 == 0) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
            ↓reduceIte, Bool.and_eq_true] at hchk
          rcases le_total ((S_jsp : ℝ) * y) (mid : ℝ) with hm | hm
          · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hxh hyl' hm hul huh' hvl hvh'
          · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hxl' hxh hm hyh hul huh' hvl hvh'
        · by_cases h2 : ax = 2
          · subst h2
            simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            rcases le_total ((S_jsp : ℝ) * u) (mid : ℝ) with hm | hm
            · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hxh hyl' hyh hul hm hvl hvh'
            · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hxl' hxh hyl' hyh hm huh' hvl hvh'
          · by_cases h3 : ax = 3
            · subst h3
              simp only [show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
                show (3 == 2) = false from rfl, beq_self_eq_true, Bool.false_eq_true,
                ↓reduceIte, Bool.and_eq_true] at hchk
              rcases le_total ((S_jsp : ℝ) * v) (mid : ℝ) with hm | hm
              · exact ihl _ _ _ _ _ _ _ _ hchk.1 x y u v hux hvy hv1 hxl' hxh hyl' hyh hul huh' hvl hm
              · exact ihr _ _ _ _ _ _ _ _ hchk.2 x y u v hux hvy hv1 hxl' hxh hyl' hyh hul huh' hm hvh'
            · have hb0 : (ax == 0) = false := beq_false_of_ne h0
              have hb1 : (ax == 1) = false := beq_false_of_ne h1
              have hb2 : (ax == 2) = false := beq_false_of_ne h2
              have hb3 : (ax == 3) = false := beq_false_of_ne h3
              simp [hb0, hb1, hb2, hb3] at hchk

/-- **Section 5 exact three-site certificate (unconditional over all reals)**:
For every `0 ≤ u ≤ x ≤ 1` and `0 ≤ v ≤ y ≤ 1`,
`min(D_rw x y u v, min(B_rw x y u v, H_rw x y u v)) ≤ 11149 / 10 = 40 * N_jsp`. -/
theorem sec5_jsp_three_site_exact_certificate (x y u v : ℝ)
    (hu0 : 0 ≤ u) (hux : u ≤ x) (hx1 : x ≤ 1)
    (hv0 : 0 ≤ v) (hvy : v ≤ y) (hy1 : y ≤ 1) :
    min (D_rw x y u v) (min (B_rw x y u v) (H_rw x y u v)) ≤ 40 * N_jsp := by
  have hS : (0 : ℝ) ≤ (S_jsp : ℝ) := by unfold S_jsp; norm_num
  have h1 := checkComboTree_sound comboTree 0 S_jsp 0 S_jsp 0 S_jsp 0 S_jsp comboTree_valid
    x y u v hux hvy (le_trans hvy hy1)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
    (by simp; nlinarith) (by nlinarith)
  unfold N_jsp; linarith

/-! ## Section 5: Low-Polarization and Inherited Symmetry Bounds Below `N_jsp` -/

/-- **Section 5 low-polarization three-site bounds**:
1. Opposite axial signs: `39 - b - 8 - (c - 2) = 1101 / 40 = 27.525 < N_jsp`.
2. Small polarization `0 ≤ s ≤ 1`, `0 ≤ t ≤ 2`:
   `25.875 + 2 s² + 2 t² - 16 t + 12 s t - 0.35 (s - t)² ≤ 1101 / 40 < N_jsp`. -/
theorem sec5_jsp_low_polarization_bounds :
    39 - b_rw - 8 - (c_rw - 2) = 1101 / 40 ∧
    (1101 : ℝ) / 40 < N_jsp ∧
    ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 2 →
      25875 / 1000 + 2 * s ^ 2 + 2 * t ^ 2 - 16 * t + 12 * s * t -
        35 / 100 * (s - t) ^ 2 ≤ 1101 / 40 := by
  refine ⟨by unfold b_rw c_rw; norm_num, by unfold N_jsp; norm_num, ?_⟩
  intro s t hs0 hs1 ht0 ht2
  let f : ℝ → ℝ → ℝ := fun s' t' =>
    25875 / 1000 + 2 * s' ^ 2 + 2 * t' ^ 2 - 16 * t' + 12 * s' * t' - 35 / 100 * (s' - t') ^ 2
  have hfs : f s t ≤ max (f 0 t) (f 1 t) := by
    have h := quad1d_convex_le_jsp (33 / 20) (127 / 10 * t)
      (25875 / 1000 + 33 / 20 * t ^ 2 - 16 * t) 0 1 s (by norm_num) hs0 hs1
    have heq : ∀ s' : ℝ, f s' t = (33 / 20) * s' ^ 2 + (127 / 10 * t) * s' +
        (25875 / 1000 + 33 / 20 * t ^ 2 - 16 * t) := fun s' => by dsimp only [f]; ring
    rw [heq s, heq 0, heq 1]; exact h
  have hf0 : f 0 t ≤ 1101 / 40 := by
    have h := quad1d_convex_le_jsp (33 / 20) (-16) (25875 / 1000) 0 2 t (by norm_num) ht0 ht2
    have heq : f 0 t = (33 / 20) * t ^ 2 + (-16) * t + (25875 / 1000) := by dsimp only [f]; ring
    rw [heq]; refine le_trans h (max_le (by norm_num) (by norm_num))
  have hf1 : f 1 t ≤ 1101 / 40 := by
    have h := quad1d_convex_le_jsp (33 / 20) (-33 / 10) (25875 / 1000 + 33 / 20) 0 2 t
      (by norm_num) ht0 ht2
    have heq : f 1 t = (33 / 20) * t ^ 2 + (-33 / 10) * t + (25875 / 1000 + 33 / 20) := by
      dsimp only [f]; ring
    rw [heq]; refine le_trans h (max_le (by norm_num) (by norm_num))
  exact le_trans hfs (max_le hf0 hf1)

/-- **Section 5 inherited case margins below `N_jsp = 11149 / 400`**:
Every `(0, 5)`, full-rank 2-active, 3-active rank-imbalance, and 4-active bound lies strictly
below `N_jsp = 27.8725`. -/
theorem sec5_jsp_inherited_margins_below_N_jsp :
    36 - 4 * b_rw - c_rw < N_jsp ∧
    (18 : ℝ) < N_jsp ∧
    2 + 2 * (6 / 5 : ℝ) ^ 2 + 16 * Real.sqrt 2 < N_jsp ∧
    26 + 2 * (4 / 5 : ℝ) ^ 2 < N_jsp ∧
    (160867 : ℝ) / 5800 < N_jsp ∧
    36 - 9 * b_rw < N_jsp ∧
    32 - c_rw < N_jsp := by
  have hsq2 : Real.sqrt 2 < 141422 / 100000 := by
    have h : (2 : ℝ) < (141422 / 100000 : ℝ) ^ 2 := by norm_num
    calc Real.sqrt 2 < Real.sqrt ((141422 / 100000 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) h
      _ = 141422 / 100000 := Real.sqrt_sq (by norm_num)
  unfold N_jsp b_rw c_rw
  refine ⟨by norm_num, by norm_num, by linarith, by norm_num, by norm_num,
    by norm_num, by norm_num⟩

end IsotropicZeroErrorSchmidt.JointSlackParity
