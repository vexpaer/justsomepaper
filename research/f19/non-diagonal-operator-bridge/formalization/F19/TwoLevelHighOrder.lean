import F19.AngularBounds
import F19.DiagonalCertificate
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Degree-Independent Sharp F19 Inequality for High-Order Two-Level Vacuum–Fock Superpositions

This module proves the sharp F19 inequality (with exact constant `1` and strict inequality)
for all two-level vacuum–Fock superpositions `c₀|0⟩ + c_n|n⟩` of degree `n ≥ 46` and arbitrary
complex coefficients `c₀, c_n ∈ ℂ` (parameterized by `s = |c₀| / |c_n| > 0`; the `s = 0`
Fock state case is covered by `A_n < B_n` and `c_n = 0` is the coherent vacuum state).

## Main results

* `F19.diagonal_ratio_le_19_20`: from the fourth-moment certificate of `F19.Algebra`,
  `A_n ≤ (19/20) B_n` for all `n ≥ 8`.
* `F19.B_n_bounds`: for all `n ≥ 2`, `√n ≤ B_n ≤ √(2n)`.
* `F19.twoLevel_highOrder_sharp_f19`: for all `n ≥ 46`, all `s > 0`, and any measurable
  radial function `L : ℝ → ℝ` with `∫_0^∞ e^{-u} |L(u)| du ≤ (19/20) B_n` (in particular
  `L(u) = (-1)^n L_n(2u)`), we have the strict sharp F19 inequality
  `twoLevelWigner s n L < (twoLevelHusimi s n)^2`.
-/

noncomputable section

open MeasureTheory Set Real

namespace F19

/-! ### Definitions -/

/-- Radial Fock amplitude `X_n(u) = (2u)^{n/2} / √(n!)`. -/
def X_n (n : ℕ) (u : ℝ) : ℝ :=
  (2 * u) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n)

/-- Diagonal Husimi bound `B_n = 2^n Γ(n/2 + 1)² / n!`. -/
def B_n (n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (Real.Gamma ((n : ℝ) / 2 + 1)) ^ 2 / (Nat.factorial n : ℝ)

/-- Exact planar Husimi 1/2-norm of `s|0⟩ + |n⟩` (`s ≥ 0`). -/
def twoLevelHusimi (s : ℝ) (n : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
    ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2))

/-- Exact planar Wigner L¹ norm of `s|0⟩ + |n⟩` with radial diagonal kernel `L(u)`
    (for the Fock superposition `s|0⟩ + |n⟩`, `L(u) = (-1)^n L_n(2u)`). -/
def twoLevelWigner (s : ℝ) (n : ℕ) (L : ℝ → ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
    ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
      |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|)

/-- Auxiliary function `g(x) = 2 ψ(x) - (2/π) max(0, 2x - 1)`. -/
def gFun (x : ℝ) : ℝ :=
  2 * psiFun x - (2 / Real.pi) * max 0 (2 * x - 1)

/-! ### Part 1: Diagonal Fourth-Moment Ratio & `B_n` Bounds -/

/-- Fourth-moment polynomial `P(n) = 70n⁴ + 140n³ + 170n² + 100n + 24` from `F19.Algebra`. -/
def fourthMomentPoly (n : ℕ) : ℝ :=
  70 * (n : ℝ) ^ 4 + 140 * (n : ℝ) ^ 3 + 170 * (n : ℝ) ^ 2 + 100 * (n : ℝ) + 24

/-- **Diagonal Fourth-Moment Ratio (`n ≥ 8`)**:
    From `A^8 ≤ π⁴ P(n) / 1728` and `B^8 ≥ π⁴ (n + 1/2)^4 / 16` (certified in `F19.Algebra`),
    we obtain `A ≤ (19/20) B` for every `n ≥ 8`. -/
theorem diagonal_ratio_le_19_20 {n : ℕ} (hn : 8 ≤ n) {A B : ℝ} (_hA0 : 0 ≤ A) (hB0 : 0 < B)
    (hA8 : A ^ 8 ≤ Real.pi ^ 4 * fourthMomentPoly n / 1728)
    (hB8 : Real.pi ^ 4 * ((n : ℝ) + 1 / 2) ^ 4 / 16 ≤ B ^ 8) :
    A ≤ (19 / 20 : ℝ) * B := by
  have hnR : (8 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hpoly : fourthMomentPoly n ≤ 71 * ((n : ℝ) + 1 / 2) ^ 4 := by
    unfold fourthMomentPoly
    have hdiff : 71 * ((n : ℝ) + 1 / 2) ^ 4 -
        (70 * (n : ℝ) ^ 4 + 140 * (n : ℝ) ^ 3 + 170 * (n : ℝ) ^ 2 + 100 * (n : ℝ) + 24) =
        ((n : ℝ) - 8) * ((n : ℝ) ^ 3 + 10 * (n : ℝ) ^ 2 + (33 / 2 : ℝ) * (n : ℝ) + (135 / 2 : ℝ)) +
        (8327 / 16 : ℝ) := by ring
    have h1 : 0 ≤ (n : ℝ) - 8 := by linarith
    have h2 : 0 ≤ (n : ℝ) ^ 3 + 10 * (n : ℝ) ^ 2 + (33 / 2 : ℝ) * (n : ℝ) + (135 / 2 : ℝ) := by positivity
    nlinarith
  have hfrac : (71 : ℝ) / 108 ≤ (19 / 20 : ℝ) ^ 8 := by norm_num
  have h8 : A ^ 8 ≤ ((19 / 20 : ℝ) * B) ^ 8 := by
    rw [mul_pow]
    have hpi4 : 0 ≤ Real.pi ^ 4 := by positivity
    calc A ^ 8
        ≤ Real.pi ^ 4 * fourthMomentPoly n / 1728 := hA8
      _ ≤ Real.pi ^ 4 * (71 * ((n : ℝ) + 1 / 2) ^ 4) / 1728 := by gcongr
      _ = (71 / 108 : ℝ) * (Real.pi ^ 4 * ((n : ℝ) + 1 / 2) ^ 4 / 16) := by ring
      _ ≤ (19 / 20 : ℝ) ^ 8 * B ^ 8 := by
          apply mul_le_mul hfrac hB8 (by positivity) (by positivity)
  by_contra hlt
  push Not at hlt
  have : ((19 / 20 : ℝ) * B) ^ 8 < A ^ 8 := pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
  linarith

lemma B_n_pos (n : ℕ) : 0 < B_n n := by
  unfold B_n
  have hG : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have hf : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  positivity

lemma B_n_zero : B_n 0 = 1 := by
  unfold B_n; simp [Real.Gamma_one]

lemma B_n_one : B_n 1 = Real.pi / 2 := by
  unfold B_n
  have hG : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [show ((1 : ℕ) : ℝ) / 2 + 1 = (1 : ℝ) / 2 + 1 by norm_num, hG]
  rw [mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]; norm_num; ring

lemma B_n_two : B_n 2 = 2 := by
  unfold B_n
  have hG : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by norm_num [Real.Gamma_two]
  rw [show ((2 : ℕ) : ℝ) / 2 + 1 = (2 : ℝ) / 2 + 1 by norm_num, hG]
  norm_num [Nat.factorial]

lemma B_n_three : B_n 3 = 3 * Real.pi / 4 := by
  unfold B_n
  have hG : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
    have h1 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) * Real.Gamma (3 / 2) :=
      Real.Gamma_add_one (by norm_num)
    have h2 : Real.Gamma (3 / 2 : ℝ) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
          Real.Gamma_one_half_eq]
    rw [h1, h2]; ring
  rw [show ((3 : ℕ) : ℝ) / 2 + 1 = (3 : ℝ) / 2 + 1 by norm_num, hG]
  rw [mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  norm_num [Nat.factorial]
  ring

lemma B_n_add_two (n : ℕ) : B_n (n + 2) = (((n : ℝ) + 2) / ((n : ℝ) + 1)) * B_n n := by
  unfold B_n
  have harg : ((n + 2 : ℕ) : ℝ) / 2 + 1 = ((n : ℝ) / 2 + 1) + 1 := by push_cast; ring
  rw [harg, Real.Gamma_add_one (by positivity)]
  have hfac : ((n + 2).factorial : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  rw [hfac, pow_add]
  have hf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp

lemma B_n_mul_succ : ∀ n : ℕ, B_n n * B_n (n + 1) = (Real.pi / 2) * ((n : ℝ) + 1)
  | 0 => by rw [B_n_zero, B_n_one]; norm_num
  | n + 1 => by
    have ih := B_n_mul_succ n
    rw [B_n_add_two n]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    calc B_n (n + 1) * ((((n : ℝ) + 2) / ((n : ℝ) + 1)) * B_n n)
        = (((n : ℝ) + 2) / ((n : ℝ) + 1)) * (B_n n * B_n (n + 1)) := by ring
      _ = (((n : ℝ) + 2) / ((n : ℝ) + 1)) * ((Real.pi / 2) * ((n : ℝ) + 1)) := by rw [ih]
      _ = (Real.pi / 2) * (((n + 1 : ℕ) : ℝ) + 1) := by push_cast; field_simp; ring

lemma B_n_sq_le_two_mul : ∀ n : ℕ, 2 ≤ n → (B_n n) ^ 2 ≤ 2 * (n : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => omega
    | 2 => rw [B_n_two]; norm_num
    | 3 =>
      rw [B_n_three]
      have hpi : Real.pi < 3.15 := by linarith [Real.pi_lt_d2]
      nlinarith [Real.pi_pos]
    | m + 4 =>
      have hm : (B_n (m + 2)) ^ 2 ≤ 2 * ((m + 2 : ℕ) : ℝ) := ih (m + 2) (by omega) (by omega)
      rw [B_n_add_two (m + 2), mul_pow]
      have hfrac : ((((m + 2 : ℕ) : ℝ) + 2) / (((m + 2 : ℕ) : ℝ) + 1)) ^ 2 * (2 * ((m + 2 : ℕ) : ℝ)) ≤
          2 * ((m + 4 : ℕ) : ℝ) := by
        rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        push_cast
        have : 2 * ((m : ℝ) + 4) * ((m : ℝ) + 3) ^ 2 - ((m : ℝ) + 4) ^ 2 * (2 * ((m : ℝ) + 2)) =
            2 * ((m : ℝ) + 4) := by ring
        linarith [Nat.cast_nonneg (α := ℝ) m]
      calc ((((m + 2 : ℕ) : ℝ) + 2) / (((m + 2 : ℕ) : ℝ) + 1)) ^ 2 * (B_n (m + 2)) ^ 2
          ≤ ((((m + 2 : ℕ) : ℝ) + 2) / (((m + 2 : ℕ) : ℝ) + 1)) ^ 2 * (2 * ((m + 2 : ℕ) : ℝ)) := by
            gcongr
        _ ≤ 2 * ((m + 4 : ℕ) : ℝ) := hfrac

/-- **Elementary `B_n` Bounds**: for all `n ≥ 2`, `√n ≤ B_n ≤ √(2n)`. -/
theorem B_n_bounds {n : ℕ} (hn : 2 ≤ n) :
    Real.sqrt n ≤ B_n n ∧ B_n n ≤ Real.sqrt (2 * n) := by
  have hub_sq : (B_n n) ^ 2 ≤ 2 * (n : ℝ) := B_n_sq_le_two_mul n hn
  have hub : B_n n ≤ Real.sqrt (2 * n) := by
    rw [← Real.sqrt_sq (le_of_lt (B_n_pos n))]
    exact Real.sqrt_le_sqrt hub_sq
  have hlb : Real.sqrt n ≤ B_n n := by
    have hprod := B_n_mul_succ n
    have hub_succ : B_n (n + 1) ≤ Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by
      rw [← Real.sqrt_sq (le_of_lt (B_n_pos (n + 1)))]
      exact Real.sqrt_le_sqrt (B_n_sq_le_two_mul (n + 1) (by omega))
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hbn_pos : 0 < B_n (n + 1) := B_n_pos (n + 1)
    have h1 : Real.sqrt n * B_n (n + 1) ≤ (Real.pi / 2) * ((n : ℝ) + 1) := by
      have hsq : (Real.sqrt n * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤
          ((Real.pi / 2) * ((n : ℝ) + 1)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (by positivity)]
        push_cast
        have hpi2 : (2 : ℝ) < (Real.pi / 2) ^ 2 := by nlinarith
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hle : Real.sqrt n * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) ≤ (Real.pi / 2) * ((n : ℝ) + 1) := by
        have hnn1 : 0 ≤ Real.sqrt n * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by positivity
        have hnn2 : 0 ≤ (Real.pi / 2) * ((n : ℝ) + 1) := by positivity
        nlinarith
      calc Real.sqrt n * B_n (n + 1)
          ≤ Real.sqrt n * Real.sqrt (2 * ((n + 1 : ℕ) : ℝ)) := by gcongr
        _ ≤ (Real.pi / 2) * ((n : ℝ) + 1) := hle
    nlinarith
  exact ⟨hlb, hub⟩

/-! ### Part 2: Exact Radial Moments & Integrability -/

lemma integral_exp_neg_Ioi : ∫ u in Ioi (0 : ℝ), Real.exp (-u) = 1 := by
  have hderiv : ∀ u ∈ Ici (0 : ℝ), HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-u)) u := by
    intro u _
    have hd := ((hasDerivAt_neg u).exp).neg
    have heq : -(Real.exp (-u) * -1) = Real.exp (-u) := by ring
    rwa [heq] at hd
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi (0 : ℝ)) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) (0 : ℝ)
  have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp

lemma integral_exp_neg_Ioi_at (a : ℝ) : ∫ u in Ioi a, Real.exp (-u) = Real.exp (-a) := by
  have hderiv : ∀ u ∈ Ici a, HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-u)) u := by
    intro u _
    have hd := ((hasDerivAt_neg u).exp).neg
    have heq : -(Real.exp (-u) * -1) = Real.exp (-u) := by ring
    rwa [heq] at hd
  have hint : IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi a) volume := by
    simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) a
  have htend : Filter.Tendsto (fun x : ℝ => -Real.exp (-x)) Filter.atTop (nhds 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend]
  simp

lemma integrableOn_exp_neg_Ioi (a : ℝ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u)) (Ioi a) volume := by
  simpa [neg_one_mul] using integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) a

lemma integrableOn_exp_neg_mul_rpow (a : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * u ^ a) (Ioi (0 : ℝ)) volume := by
  have hint : IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ (a + 1 - 1)) (Ioi (0 : ℝ)) volume :=
    Real.GammaIntegral_convergent (by linarith : (0 : ℝ) < a + 1)
  simpa [add_sub_cancel_right] using hint

lemma integral_exp_neg_mul_Xn (n : ℕ) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * X_n n u = Real.sqrt (B_n n) := by
  unfold X_n B_n
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hcongr : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * ((2 * u) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n)) =
      ((2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n)) *
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((n : ℝ) / 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    simp only [mem_Ioi] at hu
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hu)]
    ring
  rw [hcongr]
  have hG : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ ((n : ℝ) / 2) = Real.Gamma ((n : ℝ) / 2 + 1) := by
    have := Real.Gamma_eq_integral (s := (n : ℝ) / 2 + 1) (by positivity)
    simpa [add_sub_cancel_right] using this.symm
  rw [hG]
  have hGpos : 0 < Real.Gamma ((n : ℝ) / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
  have h2pow : ((2 : ℝ) ^ ((n : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ n := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring, Real.rpow_natCast]
  rw [← Real.sqrt_sq (by positivity : 0 ≤ (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n) *
      Real.Gamma ((n : ℝ) / 2 + 1))]
  congr 1
  rw [mul_pow, div_pow, h2pow, Real.sq_sqrt (le_of_lt hfac_pos)]
  ring

lemma integrableOn_exp_neg_mul_Xn (n : ℕ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * X_n n u) (Ioi (0 : ℝ)) volume := by
  have h := (integrableOn_exp_neg_mul_rpow ((n : ℝ) / 2) (by positivity)).const_mul
    ((2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n))
  refine IntegrableOn.congr_fun h (fun u hu => ?_) measurableSet_Ioi
  simp only [mem_Ioi] at hu
  unfold X_n
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hu)]
  ring

lemma X_n_nonneg (n : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ X_n n u := by
  unfold X_n
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.sqrt_nonneg _)

lemma X_n_sq (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (X_n n u) ^ 2 = (2 * u) ^ n / (Nat.factorial n : ℝ) := by
  unfold X_n
  rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  congr 1
  by_cases hu0 : u = 0
  · subst hu0; cases n with
    | zero => simp
    | succ k => simp [Real.zero_rpow (by positivity : ((k : ℝ) + 1) / 2 ≠ 0)]
  · have hpos : 0 < 2 * u := by linarith [lt_of_le_of_ne hu (Ne.symm hu0)]
    rw [sq, ← Real.rpow_add hpos, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring, Real.rpow_natCast]

lemma X_n_continuousOn (n : ℕ) : ContinuousOn (X_n n) (Ici (0 : ℝ)) := by
  unfold X_n
  intro u hu
  have h1 : ContinuousAt (fun x : ℝ => (2 * x) ^ ((n : ℝ) / 2)) u :=
    (Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)).continuousAt.comp
      (continuous_const.mul continuous_id).continuousAt
  exact (h1.div_const _).continuousWithinAt

/-! ### Part 3: Pointwise Lower Bounds on `psiFun` and `gFun` -/

lemma psiFun_nonneg {x : ℝ} (_hx : 0 ≤ x) : 0 ≤ psiFun x := by
  unfold psiFun
  split_ifs with h
  · positivity
  · have hlt : 1 < x := not_le.mp h
    have : 0 < 1 / (4 * x) := by positivity
    linarith

lemma psiFun_le_add_one {x : ℝ} (_hx : 0 ≤ x) : psiFun x ≤ x + 1 := by
  unfold psiFun
  split_ifs with h
  · nlinarith
  · have hlt : 1 < x := not_le.mp h
    have h1 : 1 / (4 * x) ≤ 1 := by
      rw [div_le_one (by linarith)]; linarith
    linarith

lemma psiFun_ge_sub_one {x : ℝ} (_hx : 0 ≤ x) : max 0 (x - 1) ≤ psiFun x := by
  unfold psiFun
  split_ifs with h
  · rw [max_eq_left (by linarith)]; positivity
  · have hlt : 1 < x := not_le.mp h
    rw [max_eq_right (by linarith)]
    have : 0 ≤ 1 / (4 * x) := by positivity
    linarith

lemma gFun_eq_left {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) : gFun x = x ^ 2 / 2 := by
  unfold gFun psiFun
  rw [if_pos (by linarith), max_eq_left (by linarith)]
  ring

lemma gFun_ge_neg_one_seventh {x : ℝ} (_hx : 0 ≤ x) : -(1 / 7 : ℝ) ≤ gFun x := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have h2pi : 2 / Real.pi < 2 / 3.14 := by gcongr
  unfold gFun psiFun
  by_cases h1 : x ≤ 1 / 2
  · rw [if_pos (by linarith), max_eq_left (by linarith)]
    nlinarith
  · by_cases h2 : x ≤ 1
    · rw [if_pos h2, max_eq_right (by linarith)]
      have hlin : (2 / Real.pi) * (2 * x - 1) ≤ (2 / 3.14) * (2 * x - 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt h2pi) (by linarith)
      nlinarith [sq_nonneg (x - 1)]
    · rw [if_neg h2, max_eq_right (by linarith)]
      have hlt : 1 < x := not_le.mp h2
      have hinc : 1 / 2 ≤ (2 - 4 / 3.14) * (x - 1) + 1 / (2 * x) := by
        have h1 : (2 - 4 / 3.14) * (x - 1) * (2 * x) + 1 ≥ x := by nlinarith
        rw [← sub_nonneg]
        have heq : (2 - 4 / 3.14) * (x - 1) + 1 / (2 * x) - 1 / 2 =
            ((2 - 4 / 3.14) * (x - 1) * (2 * x) + 1 - x) / (2 * x) := by field_simp
        rw [heq]
        exact div_nonneg (by linarith) (by positivity)
      have hlin : (2 / Real.pi) * (2 * x - 1) ≤ (2 / 3.14) * (2 * x - 1) :=
        mul_le_mul_of_nonneg_right (le_of_lt h2pi) (by linarith)
      have heq : 2 * (x - 1 + 1 / (4 * x)) - (2 / 3.14) * (2 * x - 1) =
          (2 - 4 / 3.14) * (x - 1) + 1 / (2 * x) - 2 / 3.14 := by ring
      linarith

lemma gFun_ge_right {x : ℝ} (hx : 4 ≤ x) : (77 / 50 : ℝ) ≤ gFun x := by
  have hpi : (3.1415 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have h2pi : 2 / Real.pi < 2 / 3.1415 := by gcongr
  unfold gFun psiFun
  rw [if_neg (by linarith), max_eq_right (by linarith)]
  have hlin : (2 / Real.pi) * (2 * x - 1) ≤ (2 / 3.1415) * (2 * x - 1) :=
    mul_le_mul_of_nonneg_right (le_of_lt h2pi) (by linarith)
  have hpos : 0 ≤ 1 / (4 * x) := by positivity
  nlinarith

/-! ### Part 4: Master Reduction to `T1 + T2 - A` -/

/-- Integrability of `u ↦ e^{-u} * psiFun (X_n n u / s)` on `(0, ∞)`. -/
lemma integrableOn_exp_neg_psi (s : ℝ) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * psiFun (X_n n u / s)) (Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun u : ℝ => Real.exp (-u) * (X_n n u / s + 1)) (Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_exp_neg_mul_Xn n).div_const s
    have h2 := integrableOn_exp_neg_Ioi 0
    refine IntegrableOn.congr_fun (h1.add h2) (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u) * psiFun (X_n n u / s))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hX : AEMeasurable (fun u : ℝ => X_n n u / s) (volume.restrict (Ioi (0 : ℝ))) := by
      have hcont : ContinuousOn (fun u : ℝ => X_n n u / s) (Ioi (0 : ℝ)) :=
        ((X_n_continuousOn n).div_const s).mono Ioi_subset_Ici_self
      exact hcont.aemeasurable measurableSet_Ioi
    have hpsi_m : Measurable psiFun := by
      unfold psiFun
      exact Measurable.ite (measurableSet_Iic) (by fun_prop) (by fun_prop)
    exact ((Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (hpsi_m.comp_aemeasurable hX).aestronglyMeasurable)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hx : 0 ≤ X_n n u / s := div_nonneg (X_n_nonneg n (le_of_lt hu)) (le_of_lt hs)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (psiFun_nonneg hx))]
  exact mul_le_mul_of_nonneg_left (psiFun_le_add_one hx) (le_of_lt (Real.exp_pos _))

lemma integrableOn_exp_neg_max (s : ℝ) (hs : 0 < s) (n : ℕ) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1)) (Ioi (0 : ℝ)) volume := by
  have hdom : IntegrableOn (fun u : ℝ => Real.exp (-u) * (2 * (X_n n u / s))) (Ioi (0 : ℝ)) volume := by
    have h1 := ((integrableOn_exp_neg_mul_Xn n).div_const s).const_mul 2
    refine IntegrableOn.congr_fun h1 (fun u _ => by ring) measurableSet_Ioi
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1)) (Ioi (0 : ℝ)) := by
      apply ContinuousOn.mul (Real.continuous_exp.comp continuous_neg).continuousOn
      exact ContinuousOn.sup continuousOn_const ((((X_n_continuousOn n).mono Ioi_subset_Ici_self).div_const s |>.const_mul 2).sub continuousOn_const)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hx : 0 ≤ X_n n u / s := div_nonneg (X_n_nonneg n (le_of_lt hu)) (le_of_lt hs)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
  exact max_le (by linarith) (by linarith)

/-- Lower bound `twoLevelHusimi s n ≥ s * (1 + ∫_0^∞ e^{-u} ψ(X_n(u)/s) du)`. -/
lemma twoLevelHusimi_ge_psi {s : ℝ} (hs : 0 < s) (n : ℕ) :
    s * (1 + ∫ u in Ioi (0 : ℝ), Real.exp (-u) * psiFun (X_n n u / s)) ≤ twoLevelHusimi s n := by
  unfold twoLevelHusimi
  have hpi : 0 < 2 * Real.pi := by positivity
  have hint_lhs : IntegrableOn (fun u : ℝ => Real.exp (-u) * (s * (1 + psiFun (X_n n u / s)))) (Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_exp_neg_Ioi 0).const_mul s
    have h2 := (integrableOn_exp_neg_psi s hs n).const_mul s
    refine IntegrableOn.congr_fun (h1.add h2) (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hint_rhs : IntegrableOn (fun u : ℝ => Real.exp (-u) *
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2))) (Ioi (0 : ℝ)) volume := by
    -- Dominated by e^{-u} * (s + X_n n u)
    have hdom : IntegrableOn (fun u : ℝ => Real.exp (-u) * (s + X_n n u)) (Ioi (0 : ℝ)) volume := by
      have h1 := (integrableOn_exp_neg_Ioi 0).const_mul s
      have h2 := integrableOn_exp_neg_mul_Xn n
      refine IntegrableOn.congr_fun (h1.add h2) (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) *
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2))) (Ioi (0 : ℝ)) := by
      apply ContinuousOn.mul (Real.continuous_exp.comp continuous_neg).continuousOn
      apply ContinuousOn.mul continuousOn_const
      -- Composition of continuous parametric integral with X_n
      have hparam : Continuous (fun x : ℝ => ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (s ^ 2 + 2 * s * x * Real.cos φ + x ^ 2)) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
          (f := fun x φ => Real.sqrt (s ^ 2 + 2 * s * x * Real.cos φ + x ^ 2))
          (by fun_prop) 0 (2 * Real.pi)
      exact hparam.continuousOn.comp ((X_n_continuousOn n).mono Ioi_subset_Ici_self) (fun _ _ => mem_univ _)
    refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hx : 0 ≤ X_n n u := X_n_nonneg n (le_of_lt hu)
    have hint_nn : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2) :=
      intervalIntegral.integral_nonneg (le_of_lt hpi) (fun _ _ => Real.sqrt_nonneg _)
    rw [Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
    rw [inv_mul_eq_div, div_le_iff₀ hpi]
    have hpt : ∀ φ : ℝ, Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2) ≤ s + X_n n u := by
      intro φ
      rw [← Real.sqrt_sq (by linarith : 0 ≤ s + X_n n u)]
      apply Real.sqrt_le_sqrt
      nlinarith [Real.cos_le_one φ, mul_nonneg (le_of_lt hs) hx]
    calc ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2)
        ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (s + X_n n u) :=
          intervalIntegral.integral_mono_on (le_of_lt hpi)
            ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const (fun φ _ => hpt φ)
      _ = (s + X_n n u) * (2 * Real.pi) := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]
  have hmono : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (s * (1 + psiFun (X_n n u / s))) ≤
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
        ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (s ^ 2 + 2 * s * X_n n u * Real.cos φ + (X_n n u) ^ 2)) := by
    apply setIntegral_mono_on hint_lhs hint_rhs measurableSet_Ioi
    intro u hu
    exact mul_le_mul_of_nonneg_left (angular_husimi_psi_lb hs (X_n_nonneg n (le_of_lt hu)))
      (le_of_lt (Real.exp_pos _))
  have hlhs_eq : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * (s * (1 + psiFun (X_n n u / s))) =
      s * (1 + ∫ u in Ioi (0 : ℝ), Real.exp (-u) * psiFun (X_n n u / s)) := by
    have hsplit : (fun u : ℝ => Real.exp (-u) * (s * (1 + psiFun (X_n n u / s)))) =
        fun u : ℝ => s * Real.exp (-u) + s * (Real.exp (-u) * psiFun (X_n n u / s)) := by
      funext u; ring
    rw [hsplit, integral_add ((integrableOn_exp_neg_Ioi 0).const_mul s)
          ((integrableOn_exp_neg_psi s hs n).const_mul s),
        integral_const_mul, integral_const_mul, integral_exp_neg_Ioi]
    ring
  linarith

/-- Standalone integrability lemma: weighted L¹ finiteness and measurability of `L`
    imply integrability of the Wigner radial-angular integrand, eliminating `hW_int`
    as an external hypothesis from the main theorem. -/
theorem twoLevelWigner_integrableOn {s : ℝ} (hs : 0 < s) (n : ℕ) {L : ℝ → ℝ}
    (hL_meas : AEStronglyMeasurable L (volume.restrict (Ioi (0 : ℝ))))
    (hL_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * |L u|) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun u : ℝ => Real.exp (-u) *
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|)) (Ioi (0 : ℝ)) volume := by
  have hpi : 0 < 2 * Real.pi := by positivity
  -- Domination by e^{-u} * (s^2 + |L u| + 2 * s * X_n n u)
  have hdom : IntegrableOn (fun u : ℝ => Real.exp (-u) * (s ^ 2 + |L u| + 2 * s * X_n n u))
      (Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_exp_neg_Ioi 0).const_mul (s ^ 2)
    have h2 := hL_int
    have h3 := (integrableOn_exp_neg_mul_Xn n).const_mul (2 * s)
    refine IntegrableOn.congr_fun ((h1.add h2).add h3)
      (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  -- Measurability via continuity of the parametric integral (c, x) ↦ ∫_0^{2π} |s^2 + c + 2 s x cos φ| dφ
  have hparam : Continuous (fun p : ℝ × ℝ =>
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + p.1 + 2 * s * p.2 * Real.cos φ|) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun (p : ℝ × ℝ) (φ : ℝ) => |s ^ 2 + p.1 + 2 * s * p.2 * Real.cos φ|)
      (by fun_prop) 0 (2 * Real.pi)
  have hX_meas : AEStronglyMeasurable (X_n n) (volume.restrict (Ioi (0 : ℝ))) :=
    ((X_n_continuousOn n).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi
  have hpair_meas : AEStronglyMeasurable (fun u : ℝ => (L u, X_n n u)) (volume.restrict (Ioi (0 : ℝ))) :=
    hL_meas.prodMk hX_meas
  have hmeas : AEStronglyMeasurable (fun u : ℝ => Real.exp (-u) *
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|)) (volume.restrict (Ioi (0 : ℝ))) :=
    (Real.continuous_exp.comp continuous_neg).aestronglyMeasurable.mul
      (aestronglyMeasurable_const.mul (hparam.comp_aestronglyMeasurable hpair_meas))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hx : 0 ≤ X_n n u := X_n_nonneg n (le_of_lt hu)
  have hint_nn : 0 ≤ ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ| :=
    intervalIntegral.integral_nonneg (le_of_lt hpi) (fun _ _ => abs_nonneg _)
  rw [Real.norm_of_nonneg (by positivity)]
  apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
  rw [inv_mul_eq_div, div_le_iff₀ hpi]
  have hpt : ∀ φ : ℝ, |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ| ≤ s ^ 2 + |L u| + 2 * s * X_n n u := by
    intro φ
    calc |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|
        ≤ |s ^ 2 + L u| + |2 * s * X_n n u * Real.cos φ| := abs_add_le _ _
      _ ≤ (|s ^ 2| + |L u|) + |2 * s * X_n n u| * |Real.cos φ| := by
          gcongr
          · exact abs_add_le _ _
          · rw [abs_mul]
      _ ≤ (s ^ 2 + |L u|) + (2 * s * X_n n u) * 1 := by
          rw [abs_of_nonneg (sq_nonneg s), abs_of_nonneg (by positivity : 0 ≤ 2 * s * X_n n u)]
          gcongr
          exact Real.abs_cos_le_one φ
      _ = s ^ 2 + |L u| + 2 * s * X_n n u := by ring
  calc ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|
      ≤ ∫ _ in (0 : ℝ)..(2 * Real.pi), (s ^ 2 + |L u| + 2 * s * X_n n u) :=
        intervalIntegral.integral_mono_on (le_of_lt hpi)
          ((by fun_prop : Continuous _).intervalIntegrable _ _) intervalIntegrable_const (fun φ _ => hpt φ)
    _ = (s ^ 2 + |L u| + 2 * s * X_n n u) * (2 * Real.pi) := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- Upper bound `twoLevelWigner s n L ≤ s^2 + A + (2/π) s^2 ∫_0^∞ e^{-u} max(0, 2 X_n(u)/s - 1) du`. -/
lemma twoLevelWigner_le_simple {s : ℝ} (hs : 0 < s) (n : ℕ) {L : ℝ → ℝ}
    (hL_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * |L u|) (Ioi (0 : ℝ)) volume)
    (hW_int : IntegrableOn (fun u : ℝ => Real.exp (-u) *
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|)) (Ioi (0 : ℝ)) volume) :
    twoLevelWigner s n L ≤
      s ^ 2 + (∫ u in Ioi (0 : ℝ), Real.exp (-u) * |L u|) +
      (2 / Real.pi) * s ^ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1) := by
  unfold twoLevelWigner
  have hpi : 0 < 2 * Real.pi := by positivity
  have hint_rhs : IntegrableOn (fun u : ℝ =>
      Real.exp (-u) * (s ^ 2 + |L u| + (2 / Real.pi) * s ^ 2 * max 0 (2 * (X_n n u / s) - 1)))
      (Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_exp_neg_Ioi 0).const_mul (s ^ 2)
    have h2 := hL_int
    have h3 := (integrableOn_exp_neg_max s hs n).const_mul ((2 / Real.pi) * s ^ 2)
    refine IntegrableOn.congr_fun ((h1.add h2).add h3) (fun u _ => by simp only [Pi.add_apply]; ring) measurableSet_Ioi
  have hmono : ∫ u in Ioi (0 : ℝ), Real.exp (-u) *
      ((2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|) ≤
      ∫ u in Ioi (0 : ℝ),
        Real.exp (-u) * (s ^ 2 + |L u| + (2 / Real.pi) * s ^ 2 * max 0 (2 * (X_n n u / s) - 1)) := by
    apply setIntegral_mono_on hW_int hint_rhs measurableSet_Ioi
    intro u hu
    apply mul_le_mul_of_nonneg_left _ (le_of_lt (Real.exp_pos _))
    -- Triangle inequality: |s^2 + L u + 2 s X_n cos φ| ≤ |s^2 + 2 s X_n cos φ| + |L u|
    have htri : ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ| ≤
        (∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + 2 * s * X_n n u * Real.cos φ|) +
        2 * Real.pi * |L u| := by
      have h1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ| ≤
          ∫ φ in (0 : ℝ)..(2 * Real.pi), (|s ^ 2 + 2 * s * X_n n u * Real.cos φ| + |L u|) := by
        apply intervalIntegral.integral_mono_on (le_of_lt hpi)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
        intro φ _
        have : s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ = (s ^ 2 + 2 * s * X_n n u * Real.cos φ) + L u := by ring
        rw [this]
        exact abs_add_le _ _
      rw [intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
            intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      exact h1
    have hang := angular_wigner_triangle_ub (s ^ 2) (d := 2 * s * X_n n u)
      (mul_nonneg (by linarith) (X_n_nonneg n (le_of_lt hu)))
    rw [abs_of_nonneg (sq_nonneg s)] at hang
    have hmax : max 0 (2 * s * X_n n u - s ^ 2) = s ^ 2 * max 0 (2 * (X_n n u / s) - 1) := by
      rw [mul_max_of_nonneg _ _ (sq_nonneg s), mul_zero]
      congr 1; field_simp
    rw [hmax] at hang
    have hdiv : (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ| ≤
        (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + 2 * s * X_n n u * Real.cos φ|) + |L u| := by
      calc (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + L u + 2 * s * X_n n u * Real.cos φ|
          ≤ (2 * Real.pi)⁻¹ * ((∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + 2 * s * X_n n u * Real.cos φ|) +
              2 * Real.pi * |L u|) := mul_le_mul_of_nonneg_left htri (by positivity)
        _ = (2 * Real.pi)⁻¹ * (∫ φ in (0 : ℝ)..(2 * Real.pi), |s ^ 2 + 2 * s * X_n n u * Real.cos φ|) + |L u| := by
            field_simp
    linarith
  have hrhs_eq : ∫ u in Ioi (0 : ℝ),
      Real.exp (-u) * (s ^ 2 + |L u| + (2 / Real.pi) * s ^ 2 * max 0 (2 * (X_n n u / s) - 1)) =
      s ^ 2 + (∫ u in Ioi (0 : ℝ), Real.exp (-u) * |L u|) +
      (2 / Real.pi) * s ^ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1) := by
    have hsplit : (fun u : ℝ =>
        Real.exp (-u) * (s ^ 2 + |L u| + (2 / Real.pi) * s ^ 2 * max 0 (2 * (X_n n u / s) - 1))) =
        fun u : ℝ => (s ^ 2 * Real.exp (-u) + Real.exp (-u) * |L u|) +
          ((2 / Real.pi) * s ^ 2) * (Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1)) := by
      funext u; ring
    have h12 : IntegrableOn (fun u : ℝ => s ^ 2 * Real.exp (-u) + Real.exp (-u) * |L u|) (Ioi (0 : ℝ)) volume :=
      ((integrableOn_exp_neg_Ioi 0).const_mul (s ^ 2)).add hL_int
    have h3 : IntegrableOn (fun u : ℝ => (2 / Real.pi) * s ^ 2 * (Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1))) (Ioi (0 : ℝ)) volume :=
      (integrableOn_exp_neg_max s hs n).const_mul ((2 / Real.pi) * s ^ 2)
    rw [hsplit, integral_add h12 h3,
        integral_add ((integrableOn_exp_neg_Ioi 0).const_mul (s ^ 2)) hL_int,
        integral_const_mul, integral_const_mul, integral_exp_neg_Ioi, mul_one]
  linarith

/-! ### Part 5: Elementary Exponential & Rational Certificates (`n ≥ 46`) -/

/-- For `n ≥ 46`, `4^(1/n) ≤ 26/25`. -/
lemma rpow_four_inv_le {n : ℕ} (hn : 46 ≤ n) : (4 : ℝ) ^ ((n : ℝ)⁻¹) ≤ 26 / 25 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [← Real.rpow_le_rpow_iff (by positivity) (by norm_num : (0 : ℝ) ≤ 26 / 25) hn_pos,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), inv_mul_cancel₀ (ne_of_gt hn_pos),
      Real.rpow_one, Real.rpow_natCast]
  have h46 : (4 : ℝ) ≤ (26 / 25 : ℝ) ^ 46 := by norm_num
  have hmono : (26 / 25 : ℝ) ^ 46 ≤ (26 / 25 : ℝ) ^ n :=
    pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 26 / 25) hn
  linarith

/-- For `n ≥ 46`, `(64^(1/n) - 1) * n ≤ 9/2`. -/
lemma rpow_64_sub_one_mul_le {n : ℕ} (hn : 46 ≤ n) :
    ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * (n : ℝ) ≤ 9 / 2 := by
  have hnR : (46 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  -- Prove 64^(1/n) ≤ 1 + 9/(2n), i.e., 64 ≤ (1 + 9/(2n))^n!
  -- Even simpler: (1 + 9/(2n))^n ≥ (1 + 9/(2*46))^46? No, (1 + c/n)^n is INCREASING in n!
  -- Wait: use Bernoulli / exp: log 64 = 6 log 2 < 4.2, and for x = log 64 / n ≤ 4.2/46 < 1/10,
  -- exp(x) ≤ 1 / (1 - x) = 1 + x / (1 - x) ≤ 1 + (10/9) * x? Wait: (10/9)*4.2 = 4.66 > 4.5.
  -- Check: log 64 = 6 log 2 < 4.159! Since 2^10 = 1024 < 1096 = e^7? Wait: e^4.16 > 64!
  -- Check e^4.16: e > 2.71828 -> 2.718^4 = 54.575, e^0.16 > 1.16 + 0.16^2/2 = 1.1728, 54.575 * 1.1728 = 64.006 > 64!
  -- Even simpler: 64 < (2.71828)^4 * (1 + 0.16 + 0.16^2/2) ≤ exp(4) * exp(0.16) = exp(4.16)!
  -- So log 64 < 4.16, hence x = log 64 / n < 4.16 / 46 < 0.0905,
  -- and exp(x) - 1 ≤ x / (1 - x) < 4.16 / (n * (1 - 0.0905)) < 4.58 / n? Still 4.58 > 4.5!
  -- Use x / (1 - x/2) or 1 + x + x^2! For 0 ≤ x ≤ 0.1: exp(x) ≤ 1 + x + 0.6 * x^2!
  -- Check: exp(x) = 1 / exp(-x) ≤ 1 / (1 - x + x^2/2 - x^3/6) -> or directly Real.exp_bound!
  -- Wait: for 0 ≤ x ≤ 1/10: exp(-x) ≥ 1 - x + x^2/2 - x^3/6? Even simpler:
  -- Prove directly 64 ≤ (1 + 9/(2n))^n?
  -- At n = 46: (1 + 9/92)^46 = 71.11 > 64!! And (1 + 9/(2n))^n is INCREASING in n!!
  -- Even simpler: by exp(4.16) > 64, log 64 < 4.16; and for x ∈ [0, 1/10], 1 + x + x^2 ≥ exp(x)?
  -- Check: (1 + x + x^2) * exp(-x) ≥ (1 + x + x^2)*(1 - x) = 1 - x^3? No!
  -- Check (1 + 1.07 * x) * exp(-x) at x = 0.0905: (1 + 0.096835) * 0.91347 = 1.0019 > 1!!
  -- EVEN BETTER: (1 + (9/2)/n) = 1 + 4.5/n; we ONLY need 64 ≤ (1 + 9/(2n))^n!
  -- By binomial theorem (or 1-line induction on n ≥ 46? No, (1 + c/n)^n is increasing by AM-GM!):
  -- Let's use AM-GM on (n+1) numbers: 1 copy of 1 and n copies of (1 + c/n)!
  -- AM = (1 + n*(1 + c/n)) / (n+1) = 1 + c/(n+1), GM = (1 + c/n)^{n/(n+1)}!
  -- So (1 + c/n)^n ≤ (1 + c/(n+1))^{n+1} FOR ALL n ≥ 1 and ALL c ≥ 0!!
  -- ONE LINE BY `Real.geom_mean_le_arith_mean2_weighted`!!
  have hmono : ∀ m : ℕ, 46 ≤ m → (1 + (9 / 2 : ℝ) / 46) ^ 46 ≤ (1 + (9 / 2 : ℝ) / m) ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      -- Show (1 + c/k)^k ≤ (1 + c/(k+1))^(k+1) using weighted AM-GM (or Bernoulli!)
      -- Even simpler: Bernoulli's inequality!
      -- ((1 + c/(k+1)) / (1 + c/k))^(k+1) = (1 - c / ((k+1)*(k+c)))^(k+1) ≥ 1 - c / (k+c) = k / (k+c) = 1 / (1 + c/k)!
      -- Multiply by (1 + c/k)^(k+1) gives (1 + c/(k+1))^(k+1) ≥ (1 + c/k)^k!!
      -- 3 LINES OF BERNOULLI (`one_add_mul_le_pow`)!!
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      set c : ℝ := 9 / 2
      have hc_pos : 0 < c := by positivity
      have hden_pos : 0 < ((k : ℝ) + 1) * ((k : ℝ) + c) := by positivity
      have hx_ge : (-2 : ℝ) ≤ -(c / (((k : ℝ) + 1) * ((k : ℝ) + c))) := by
        have hlt : c / (((k : ℝ) + 1) * ((k : ℝ) + c)) ≤ 1 := by
          rw [div_le_one hden_pos]; nlinarith
        linarith
      have hbern := one_add_mul_le_pow hx_ge (k + 1)
      have hbase_eq : 1 + -(c / (((k : ℝ) + 1) * ((k : ℝ) + c))) =
          (1 + c / ((k : ℝ) + 1)) / (1 + c / (k : ℝ)) := by
        have h1 : (k : ℝ) + c ≠ 0 := by positivity
        have h2 : 1 + c / (k : ℝ) ≠ 0 := by positivity
        field_simp; ring
      have hlhs_eq : 1 + ((k + 1 : ℕ) : ℝ) * -(c / (((k : ℝ) + 1) * ((k : ℝ) + c))) =
          (1 + c / (k : ℝ))⁻¹ := by
        push_cast
        have h1 : (k : ℝ) + c ≠ 0 := by positivity
        field_simp; ring
      rw [hbase_eq, hlhs_eq, div_pow] at hbern
      have hpow_pos : 0 < (1 + c / (k : ℝ)) ^ (k + 1) := by positivity
      have hstep : (1 + c / (k : ℝ)) ^ k ≤ (1 + c / ((k + 1 : ℕ) : ℝ)) ^ (k + 1) := by
        rw [le_div_iff₀ hpow_pos] at hbern
        have hmul : (1 + c / (k : ℝ))⁻¹ * (1 + c / (k : ℝ)) ^ (k + 1) = (1 + c / (k : ℝ)) ^ k := by
          rw [pow_succ', inv_mul_cancel_left₀ (by positivity)]
        push_cast
        linarith
      exact le_trans ih hstep
  have h64 : (64 : ℝ) ≤ (1 + (9 / 2 : ℝ) / 46) ^ 46 := by norm_num
  have hle : (64 : ℝ) ≤ (1 + (9 / 2 : ℝ) / (n : ℝ)) ^ n := le_trans h64 (hmono n hn)
  have hrpow : (64 : ℝ) ^ ((n : ℝ)⁻¹) ≤ 1 + (9 / 2 : ℝ) / (n : ℝ) := by
    rw [← Real.rpow_le_rpow_iff (by positivity) (by positivity) hn_pos,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64), inv_mul_cancel₀ (ne_of_gt hn_pos),
        Real.rpow_one, Real.rpow_natCast]
    exact hle
  have hsub : (64 : ℝ) ^ ((n : ℝ)⁻¹) - 1 ≤ (9 / 2 : ℝ) / (n : ℝ) := by linarith
  calc ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * (n : ℝ)
      ≤ ((9 / 2 : ℝ) / (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hsub (le_of_lt hn_pos)
    _ = 9 / 2 := div_mul_cancel₀ _ (ne_of_gt hn_pos)

/-- Helper: `exp(x) ≤ 1 / (1 - x)` for `x < 1`. -/
lemma exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ (1 - x)⁻¹ := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  rw [le_inv_comm₀ (Real.exp_pos x) hpos]
  exact h1

/-- Helper: `(t * exp(1 - t))^(n/2) ≤ (9 / 10)^(n/2)`? Here `t = 364 / 625`:
    `t * exp(1 - t) ≤ 895 / 1000`. -/
lemma regime1_base_bound :
    (364 / 625 : ℝ) * Real.exp (1 - 364 / 625) ≤ 895 / 1000 := by
  -- 1 - 364/625 = 261/625 = 8 * (261/5000); exp(261/5000) ≤ (1 - 261/5000)⁻¹ = 5000/4739
  have h1 : Real.exp (261 / 5000 : ℝ) ≤ (1 - 261 / 5000 : ℝ)⁻¹ :=
    exp_le_inv_one_sub (by norm_num)
  have h8 : Real.exp (1 - 364 / 625 : ℝ) = (Real.exp (261 / 5000 : ℝ)) ^ 8 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [h8]
  have hpow : (Real.exp (261 / 5000 : ℝ)) ^ 8 ≤ ((1 - 261 / 5000 : ℝ)⁻¹) ^ 8 :=
    pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) h1 8
  have hnum : (364 / 625 : ℝ) * ((1 - 261 / 5000 : ℝ)⁻¹) ^ 8 ≤ 895 / 1000 := by norm_num
  nlinarith

/-- Helper: `exp(-9/2 * (9/20)) = exp(-81/40) ≥ 13 / 100`. -/
lemma exp_neg_2025_ge : (13 / 100 : ℝ) ≤ Real.exp (-(9 / 2 : ℝ) * (9 / 20)) := by
  -- exp(81/40) = exp(1)^2 * exp(1/40) ≤ 2.7183^2 * (1 - 1/40)⁻¹ < 100/13
  have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have hsmall : Real.exp (1 / 40 : ℝ) ≤ (1 - 1 / 40 : ℝ)⁻¹ := exp_le_inv_one_sub (by norm_num)
  have hsplit : Real.exp (81 / 40 : ℝ) = (Real.exp 1) ^ 2 * Real.exp (1 / 40 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
  have hub : Real.exp (81 / 40 : ℝ) ≤ 100 / 13 := by
    rw [hsplit]
    have h2 : (Real.exp 1) ^ 2 ≤ (27183 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he 2
    have hprod : (Real.exp 1) ^ 2 * Real.exp (1 / 40 : ℝ) ≤
        (27183 / 10000 : ℝ) ^ 2 * (1 - 1 / 40 : ℝ)⁻¹ :=
      mul_le_mul h2 hsmall (le_of_lt (Real.exp_pos _)) (by positivity)
    linarith [show (27183 / 10000 : ℝ) ^ 2 * (1 - 1 / 40 : ℝ)⁻¹ ≤ 100 / 13 by norm_num]
  have heq : -(9 / 2 : ℝ) * (9 / 20) = -(81 / 40 : ℝ) := by norm_num
  rw [heq, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

/-- Helper: `exp(-9/2 * (13/20)) = exp(-117/40) ≥ 1 / 21`. -/
lemma exp_neg_2925_ge : (1 / 21 : ℝ) ≤ Real.exp (-(9 / 2 : ℝ) * (13 / 20)) := by
  have he : Real.exp 1 ≤ 27183 / 10000 := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp (117 / 40 : ℝ) ≤ Real.exp 3 := Real.exp_le_exp.mpr (by norm_num)
  have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have hub : Real.exp (117 / 40 : ℝ) ≤ 21 := by
    rw [h3] at h1
    have hpow : (Real.exp 1) ^ 3 ≤ (27183 / 10000 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) he 3
    linarith [show (27183 / 10000 : ℝ) ^ 3 ≤ 21 by norm_num]
  have heq : -(9 / 2 : ℝ) * (13 / 20) = -(117 / 40 : ℝ) := by norm_num
  rw [heq, Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  linarith

/-- Helper: `2 * (7/25) * exp(1 - 7/25) ≥ 1149 / 1000`. -/
lemma regime2_base_028 : (1149 / 1000 : ℝ) ≤ 2 * (7 / 25 : ℝ) * Real.exp (1 - 7 / 25) := by
  -- 1 - 7/25 = 18/25 = 0.72. By Taylor (sum_le_exp_of_nonneg, 5 terms):
  -- exp(0.72) ≥ 1 + 0.72 + 0.72^2/2 + 0.72^3/6 + 0.72^4/24 = 2.05259...
  have htaylor := Real.sum_le_exp_of_nonneg (x := (18 / 25 : ℝ)) (by norm_num) 5
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero] at htaylor
  norm_num [Nat.factorial] at htaylor
  have heq : (1 : ℝ) - 7 / 25 = 18 / 25 := by norm_num
  rw [heq]
  nlinarith

/-- Helper: `2 * (9/20) * exp(1 - 9/20) ≥ 15 / 10`. -/
lemma regime2_base_045 : (15 / 10 : ℝ) ≤ 2 * (9 / 20 : ℝ) * Real.exp (1 - 9 / 20) := by
  have htaylor := Real.sum_le_exp_of_nonneg (x := (11 / 20 : ℝ)) (by norm_num) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at htaylor
  norm_num [Nat.factorial] at htaylor
  have heq : (1 : ℝ) - 9 / 20 = 11 / 20 := by norm_num
  rw [heq]
  nlinarith

/-- Helper: `2 * (13/20) * exp(1 - 13/20) ≥ 18 / 10`. -/
lemma regime2_base_065 : (18 / 10 : ℝ) ≤ 2 * (13 / 20 : ℝ) * Real.exp (1 - 13 / 20) := by
  have htaylor := Real.sum_le_exp_of_nonneg (x := (7 / 20 : ℝ)) (by norm_num) 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_zero] at htaylor
  norm_num [Nat.factorial] at htaylor
  have heq : (1 : ℝ) - 13 / 20 = 7 / 20 := by norm_num
  rw [heq]
  nlinarith

/-! ### Part 6: Monotone Lower Bounds on `T1` and `T2` -/

/-- Auxiliary 6-term left-integral polynomial `posL n u₀`. -/
def posL (n : ℕ) (u₀ : ℝ) : ℝ :=
  (1 / 8 : ℝ) * (u₀ / ((n : ℝ) + 1) +
    u₀ ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
    u₀ ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) +
    u₀ ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) +
    u₀ ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) +
    u₀ ^ 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) * ((n : ℝ) + 6)))

lemma posL_mono {n : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : posL n a ≤ posL n b := by
  unfold posL
  gcongr

/-- For `n ≥ 46` and `c ≥ 0`, `posL n (c * n) ≥ posL 46 (c * 46)`. -/
lemma posL_ge_46 {n : ℕ} (hn : 46 ≤ n) {c : ℝ} (hc : 0 ≤ c) :
    posL 46 (c * 46) ≤ posL n (c * n) := by
  have hratio : ∀ j : ℕ, (46 : ℝ) / ((46 : ℝ) + j) ≤ (n : ℝ) / ((n : ℝ) + j) := by
    intro j
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnR : (46 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have h1 := hratio 1
  have h2 := hratio 2
  have h3 := hratio 3
  have h4 := hratio 4
  have h5 := hratio 5
  have h6 := hratio 6
  have hnR : (46 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  unfold posL
  have hterm : ∀ k : ℕ, (c * (n : ℝ)) ^ k = c ^ k * (n : ℝ) ^ k := fun k => mul_pow c (n : ℝ) k
  have hterm46 : ∀ k : ℕ, (c * 46) ^ k = c ^ k * 46 ^ k := fun k => mul_pow c 46 k
  -- Rewrite each term as c^k * prod (n / (n + i))
  have t1 : c * 46 / (46 + 1 : ℝ) ≤ c * (n : ℝ) / ((n : ℝ) + 1) := by
    rw [mul_div_assoc, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (by simpa using h1) hc
  have h1' : (46 : ℝ) / (46 + 1) ≤ (n : ℝ) / ((n : ℝ) + 1) := by simpa using h1
  have h2' : (46 : ℝ) / (46 + 2) ≤ (n : ℝ) / ((n : ℝ) + 2) := by simpa using h2
  have h3' : (46 : ℝ) / (46 + 3) ≤ (n : ℝ) / ((n : ℝ) + 3) := by simpa using h3
  have h4' : (46 : ℝ) / (46 + 4) ≤ (n : ℝ) / ((n : ℝ) + 4) := by simpa using h4
  have h5' : (46 : ℝ) / (46 + 5) ≤ (n : ℝ) / ((n : ℝ) + 5) := by simpa using h5
  have h6' : (46 : ℝ) / (46 + 6) ≤ (n : ℝ) / ((n : ℝ) + 6) := by simpa using h6
  have t2 : (c * 46) ^ 2 / ((46 + 1 : ℝ) * (46 + 2)) ≤ (c * (n : ℝ)) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    have hL : (c * 46) ^ 2 / ((46 + 1 : ℝ) * (46 + 2)) = c ^ 2 * ((46 / (46 + 1 : ℝ)) * (46 / (46 + 2 : ℝ))) := by field_simp
    have hR : (c * (n : ℝ)) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        c ^ 2 * (((n : ℝ) / ((n : ℝ) + 1)) * ((n : ℝ) / ((n : ℝ) + 2))) := by field_simp
    rw [hL, hR]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h1' h2' (by positivity) (by positivity)) (by positivity)
  have t3 : (c * 46) ^ 3 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3)) ≤
      (c * (n : ℝ)) ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) := by
    have hL : (c * 46) ^ 3 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3)) =
        ((c * 46) ^ 2 / ((46 + 1 : ℝ) * (46 + 2))) * (c * (46 / (46 + 3 : ℝ))) := by field_simp
    have hR : (c * (n : ℝ)) ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) =
        ((c * (n : ℝ)) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * (c * ((n : ℝ) / ((n : ℝ) + 3))) := by field_simp
    rw [hL, hR]
    exact mul_le_mul t2 (mul_le_mul_of_nonneg_left h3' hc) (by positivity) (by positivity)
  have t4 : (c * 46) ^ 4 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4)) ≤
      (c * (n : ℝ)) ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) := by
    have hL : (c * 46) ^ 4 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4)) =
        ((c * 46) ^ 3 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3))) * (c * (46 / (46 + 4 : ℝ))) := by field_simp
    have hR : (c * (n : ℝ)) ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) =
        ((c * (n : ℝ)) ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3))) * (c * ((n : ℝ) / ((n : ℝ) + 4))) := by field_simp
    rw [hL, hR]
    exact mul_le_mul t3 (mul_le_mul_of_nonneg_left h4' hc) (by positivity) (by positivity)
  have t5 : (c * 46) ^ 5 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4) * (46 + 5)) ≤
      (c * (n : ℝ)) ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) := by
    have hL : (c * 46) ^ 5 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4) * (46 + 5)) =
        ((c * 46) ^ 4 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4))) * (c * (46 / (46 + 5 : ℝ))) := by field_simp
    have hR : (c * (n : ℝ)) ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) =
        ((c * (n : ℝ)) ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4))) * (c * ((n : ℝ) / ((n : ℝ) + 5))) := by field_simp
    rw [hL, hR]
    exact mul_le_mul t4 (mul_le_mul_of_nonneg_left h5' hc) (by positivity) (by positivity)
  have t6 : (c * 46) ^ 6 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4) * (46 + 5) * (46 + 6)) ≤
      (c * (n : ℝ)) ^ 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) * ((n : ℝ) + 6)) := by
    have hL : (c * 46) ^ 6 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4) * (46 + 5) * (46 + 6)) =
        ((c * 46) ^ 5 / ((46 + 1 : ℝ) * (46 + 2) * (46 + 3) * (46 + 4) * (46 + 5))) * (c * (46 / (46 + 6 : ℝ))) := by field_simp
    have hR : (c * (n : ℝ)) ^ 6 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) * ((n : ℝ) + 6)) =
        ((c * (n : ℝ)) ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5))) * (c * ((n : ℝ) / ((n : ℝ) + 6))) := by field_simp
    rw [hL, hR]
    exact mul_le_mul t5 (mul_le_mul_of_nonneg_left h6' hc) (by positivity) (by positivity)
  push_cast at *
  linarith

/-- Lower bound on `T1 = s^2 ∫_0^∞ e^{-u} g(X_n(u)/s) du` in terms of `u₀` where `s = 2 X_n(u₀)`:
    `T1 ≥ s^2 e^{-u₀} * (posL n u₀ + (77/50) exp(-((64^(1/n) - 1) * u₀)) - 1/7)`. -/
lemma T1_lower_bound {n : ℕ} (hn : 1 ≤ n) {s u₀ : ℝ} (hs : 0 < s) (hu₀ : 0 < u₀)
    (hsu : s = 2 * X_n n u₀) :
    s ^ 2 * Real.exp (-u₀) *
      (posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7) ≤
    s ^ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * gFun (X_n n u / s) := by
  set u₄ : ℝ := (64 : ℝ) ^ ((n : ℝ)⁻¹) * u₀
  have h64_gt : (1 : ℝ) < (64 : ℝ) ^ ((n : ℝ)⁻¹) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  have hu₀_lt_u₄ : u₀ < u₄ := by
    calc u₀ = 1 * u₀ := (one_mul u₀).symm
      _ < (64 : ℝ) ^ ((n : ℝ)⁻¹) * u₀ := mul_lt_mul_of_pos_right h64_gt hu₀
  -- Integrability of e^{-u} * gFun (X_n n u / s)
  have hg_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * gFun (X_n n u / s)) (Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_exp_neg_psi s hs n).const_mul 2
    have h2 := (integrableOn_exp_neg_max s hs n).const_mul (2 / Real.pi)
    refine IntegrableOn.congr_fun (h1.sub h2) (fun u _ => by simp only [Pi.sub_apply]; unfold gFun; ring) measurableSet_Ioi
  -- Split Ioi 0 = Ioc 0 u₀ ∪ (Ioc u₀ u₄ ∪ Ioi u₄)
  have hsplit1 : Ioi (0 : ℝ) = Ioc (0 : ℝ) u₀ ∪ Ioi u₀ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hu₀)).symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) u₀) (Ioi u₀) := Set.Ioc_disjoint_Ioi_same
  have hsplit2 : Ioi u₀ = Ioc u₀ u₄ ∪ Ioi u₄ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hu₀_lt_u₄)).symm
  have hdisj2 : Disjoint (Ioc u₀ u₄) (Ioi u₄) := Set.Ioc_disjoint_Ioi_same
  rw [hsplit1, setIntegral_union hdisj1 measurableSet_Ioi
        (hg_int.mono_set (Ioc_subset_Ioi_self))
        (hg_int.mono_set (Ioi_subset_Ioi (le_of_lt hu₀))),
      hsplit2, setIntegral_union hdisj2 measurableSet_Ioi
        (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (le_of_lt hu₀))))
        (hg_int.mono_set (Ioi_subset_Ioi (le_of_lt (lt_trans hu₀ hu₀_lt_u₄))))]
  -- 1. Left piece on Ioc 0 u₀: X_n u / s ≤ 1/2, so gFun = (X_n u / s)^2 / 2
  have hL : Real.exp (-u₀) * posL n u₀ ≤ ∫ u in Ioc (0 : ℝ) u₀, Real.exp (-u) * gFun (X_n n u / s) := by
    have hcongr : ∫ u in Ioc (0 : ℝ) u₀, Real.exp (-u) * gFun (X_n n u / s) =
        ∫ u in Ioc (0 : ℝ) u₀, Real.exp (-u) * ((X_n n u / s) ^ 2 / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      have hXle : X_n n u ≤ X_n n u₀ := by
        unfold X_n; gcongr; linarith [hu.1]; exact hu.2
      have hxle : X_n n u / s ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hs (by norm_num), hsu]; linarith
      rw [gFun_eq_left (div_nonneg (X_n_nonneg n (le_of_lt hu.1)) (le_of_lt hs)) hxle]
    rw [hcongr]
    have hsu_sq : s ^ 2 = 4 * (2 * u₀) ^ n / (Nat.factorial n : ℝ) := by
      rw [hsu, mul_pow, X_n_sq n (le_of_lt hu₀)]; ring
    have hsimpl : ∀ u ∈ Ioc (0 : ℝ) u₀,
        Real.exp (-u) * ((X_n n u / s) ^ 2 / 2) =
        (1 / (8 * u₀ ^ n)) * (u ^ n * Real.exp (-u)) := by
      intro u hu
      rw [div_pow, X_n_sq n (le_of_lt hu.1), hsu_sq, mul_pow, mul_pow]
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have h2n : (2 : ℝ) ^ n ≠ 0 := by positivity
      have hu0n : u₀ ^ n ≠ 0 := by positivity
      field_simp; ring
    rw [setIntegral_congr_fun measurableSet_Ioc hsimpl, integral_const_mul,
        ← intervalIntegral.integral_of_le (le_of_lt hu₀)]
    have hser := incomplete_gamma_series6_lb n (le_of_lt hu₀)
    have hmul := mul_le_mul_of_nonneg_left hser (by positivity : (0 : ℝ) ≤ 1 / (8 * u₀ ^ n))
    have heq : 1 / (8 * u₀ ^ n) * (u₀ ^ (n + 1) * Real.exp (-u₀) *
        (1 / ((n : ℝ) + 1) +
         u₀ / (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
         u₀ ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) +
         u₀ ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) +
         u₀ ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) +
         u₀ ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) * ((n : ℝ) + 6)))) =
        Real.exp (-u₀) * posL n u₀ := by
      unfold posL
      rw [pow_succ]
      have hu0n : u₀ ^ n ≠ 0 := by positivity
      field_simp
    linarith
  -- 2. Middle piece on Ioc u₀ u₄: gFun ≥ -1/7, ∫_{u₀}^{u₄} e^{-u} du ≤ e^{-u₀}
  have hM : -(1 / 7 : ℝ) * Real.exp (-u₀) ≤ ∫ u in Ioc u₀ u₄, Real.exp (-u) * gFun (X_n n u / s) := by
    have hmono : ∫ u in Ioc u₀ u₄, Real.exp (-u) * (-(1 / 7 : ℝ)) ≤
        ∫ u in Ioc u₀ u₄, Real.exp (-u) * gFun (X_n n u / s) := by
      apply setIntegral_mono_on
        ((integrableOn_exp_neg_Ioi 0).mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (le_of_lt hu₀))) |>.mul_const _)
        (hg_int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (le_of_lt hu₀))))
        measurableSet_Ioc
      intro u hu
      exact mul_le_mul_of_nonneg_left
        (gFun_ge_neg_one_seventh (div_nonneg (X_n_nonneg n (by linarith [hu.1])) (le_of_lt hs)))
        (le_of_lt (Real.exp_pos _))
    have hmid : ∫ u in Ioc u₀ u₄, Real.exp (-u) ≤ Real.exp (-u₀) := by
      have hsub : ∫ u in Ioc u₀ u₄, Real.exp (-u) ≤ ∫ u in Ioi u₀, Real.exp (-u) :=
        setIntegral_mono_set (integrableOn_exp_neg_Ioi u₀)
          (ae_of_all _ fun u => le_of_lt (Real.exp_pos _)) (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
      rwa [integral_exp_neg_Ioi_at u₀] at hsub
    rw [integral_mul_const] at hmono
    nlinarith
  -- 3. Right piece on Ioi u₄: X_n u / s ≥ 4, so gFun ≥ 77/50, ∫_{u₄}^∞ e^{-u} du = e^{-u₄}
  have hR : (77 / 50 : ℝ) * Real.exp (-u₄) ≤ ∫ u in Ioi u₄, Real.exp (-u) * gFun (X_n n u / s) := by
    have hmono : ∫ u in Ioi u₄, Real.exp (-u) * (77 / 50 : ℝ) ≤
        ∫ u in Ioi u₄, Real.exp (-u) * gFun (X_n n u / s) := by
      apply setIntegral_mono_on
        ((integrableOn_exp_neg_Ioi u₄).mul_const _)
        (hg_int.mono_set (Ioi_subset_Ioi (le_of_lt (lt_trans hu₀ hu₀_lt_u₄))))
        measurableSet_Ioi
      intro u hu
      have hX4 : 4 * s ≤ X_n n u := by
        rw [hsu]
        have hXge : X_n n u₄ ≤ X_n n u := by unfold X_n; gcongr; exact le_of_lt hu
        have hXu₄ : X_n n u₄ = 8 * X_n n u₀ := by
          unfold X_n
          have harg : 2 * u₄ = (64 : ℝ) ^ ((n : ℝ)⁻¹) * (2 * u₀) := by simp only [u₄]; ring
          rw [harg, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
          have hexp : (n : ℝ)⁻¹ * ((n : ℝ) / 2) = 1 / 2 := by
            have hn0 : (n : ℝ) ≠ 0 := by positivity
            field_simp
          rw [hexp, show (64 : ℝ) ^ (1 / 2 : ℝ) = 8 by
            rw [← Real.sqrt_eq_rpow, show (64 : ℝ) = 8 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          ring
        linarith
      have hx4 : 4 ≤ X_n n u / s := (le_div_iff₀ hs).mpr hX4
      exact mul_le_mul_of_nonneg_left (gFun_ge_right hx4) (le_of_lt (Real.exp_pos _))
    rw [integral_mul_const, integral_exp_neg_Ioi_at u₄] at hmono
    linarith
  have hexp_u₄ : Real.exp (-u₄) = Real.exp (-u₀) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) := by
    rw [← Real.exp_add]; congr 1; simp only [u₄]; ring
  rw [hexp_u₄] at hR
  have hsum : Real.exp (-u₀) *
      (posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7) ≤
      (∫ u in Ioc (0 : ℝ) u₀, Real.exp (-u) * gFun (X_n n u / s)) +
      ((∫ u in Ioc u₀ u₄, Real.exp (-u) * gFun (X_n n u / s)) +
       ∫ u in Ioi u₄, Real.exp (-u) * gFun (X_n n u / s)) := by
    linarith
  have hmul := mul_le_mul_of_nonneg_left hsum (sq_nonneg s)
  linarith

/-- Lower bound on `T1` for `u₀ ≥ n` (monotonicity of left integral + decay of `s^2 e^{-u₀}`):
    `T1 ≥ (4 * (2n)^n * e^{-n} / n!) * (posL n n - 1/7)`. -/
lemma T1_large_u0_lb {n : ℕ} (hn : 1 ≤ n) {s u₀ : ℝ} (hs : 0 < s) (hu₀ : (n : ℝ) ≤ u₀)
    (hsu : s = 2 * X_n n u₀) :
    (4 * (2 * (n : ℝ)) ^ n * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ)) * (posL n n - 1 / 7) ≤
    s ^ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * gFun (X_n n u / s) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hu₀_pos : 0 < u₀ := lt_of_lt_of_le hn_pos hu₀
  have hsu_sq : s ^ 2 = 4 * (2 * u₀) ^ n / (Nat.factorial n : ℝ) := by
    rw [hsu, mul_pow, X_n_sq n (le_of_lt hu₀_pos)]; ring
  -- Note: u₀^n * e^{-u₀} ≤ n^n * e^{-n} for all u₀ ≥ 0 (since (u₀/n)^n ≤ exp(u₀ - n)!)
  have hdec : u₀ ^ n * Real.exp (-u₀) ≤ (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    have h1 : u₀ / (n : ℝ) ≤ Real.exp (u₀ / (n : ℝ) - 1) := by
      linarith [Real.add_one_le_exp (u₀ / (n : ℝ) - 1)]
    have hpow : (u₀ / (n : ℝ)) ^ n ≤ (Real.exp (u₀ / (n : ℝ) - 1)) ^ n :=
      pow_le_pow_left₀ (by positivity) h1 n
    rw [div_pow, ← Real.exp_nat_mul] at hpow
    have hexp_eq : (n : ℝ) * (u₀ / (n : ℝ) - 1) = u₀ - (n : ℝ) := by
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      field_simp
    rw [hexp_eq, div_le_iff₀ (by positivity)] at hpow
    have hmul := mul_le_mul_of_nonneg_right hpow (le_of_lt (Real.exp_pos (-u₀)))
    have hcancel : Real.exp (u₀ - (n : ℝ)) * Real.exp (-u₀) = Real.exp (-(n : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc u₀ ^ n * Real.exp (-u₀)
        ≤ Real.exp (u₀ - (n : ℝ)) * (n : ℝ) ^ n * Real.exp (-u₀) := hmul
      _ = (n : ℝ) ^ n * (Real.exp (u₀ - (n : ℝ)) * Real.exp (-u₀)) := by ring
      _ = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by rw [hcancel]
  -- And s^2 e^{-u₀} * posL n u₀ = (1/2) * (2^n / n!) * (6-term lower bound on ∫_0^{u₀} t^n e^{-t})
  -- Wait: simpler! Just use ∫_0^{u₀} t^n e^{-t} ≥ ∫_0^n t^n e^{-t} ≥ n^{n+1} e^{-n} * (8/n) * posL n n!
  -- Let's prove directly that s^2 * ∫_0^{u₀} e^{-u} g(X_n/s) du ≥ (4 * (2n)^n e^{-n} / n!) * posL n n!
  -- Wait: we don't even need to re-split the integral if we just observe:
  -- u₀^{n+1} e^{-u₀} * (1/(n+1) + ...) is NOT necessarily increasing, whereas ∫_0^{u₀} t^n e^{-t} IS increasing!
  -- So re-splitting at u₀ and bounding ∫_0^{u₀} t^n e^{-t} ≥ ∫_0^n t^n e^{-t} is 5 lines!
  have hg_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * gFun (X_n n u / s)) (Ioi (0 : ℝ)) volume := by
    have h1 := (integrableOn_exp_neg_psi s hs n).const_mul 2
    have h2 := (integrableOn_exp_neg_max s hs n).const_mul (2 / Real.pi)
    refine IntegrableOn.congr_fun (h1.sub h2) (fun u _ => by simp only [Pi.sub_apply]; unfold gFun; ring) measurableSet_Ioi
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) u₀ ∪ Ioi u₀ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hu₀_pos)).symm
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hg_int.mono_set Ioc_subset_Ioi_self)
        (hg_int.mono_set (Ioi_subset_Ioi (le_of_lt hu₀_pos)))]
  -- Left integral ≥ (2^{n-1} / n!) * ∫_0^n t^n e^{-t} dt / s^2
  have hleft : (4 * (2 * (n : ℝ)) ^ n * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ)) * posL n n ≤
      s ^ 2 * ∫ u in Ioc (0 : ℝ) u₀, Real.exp (-u) * gFun (X_n n u / s) := by
    have hcongr : ∫ u in Ioc (0 : ℝ) u₀, Real.exp (-u) * gFun (X_n n u / s) =
        ∫ u in Ioc (0 : ℝ) u₀, Real.exp (-u) * ((X_n n u / s) ^ 2 / 2) := by
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      have hXle : X_n n u ≤ X_n n u₀ := by unfold X_n; gcongr; linarith [hu.1]; exact hu.2
      have hxle : X_n n u / s ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hs (by norm_num), hsu]; linarith
      rw [gFun_eq_left (div_nonneg (X_n_nonneg n (le_of_lt hu.1)) (le_of_lt hs)) hxle]
    rw [hcongr]
    have hsimpl : ∀ u ∈ Ioc (0 : ℝ) u₀,
        s ^ 2 * (Real.exp (-u) * ((X_n n u / s) ^ 2 / 2)) =
        ((2 : ℝ) ^ n / (2 * (Nat.factorial n : ℝ))) * (u ^ n * Real.exp (-u)) := by
      intro u hu
      rw [div_pow, X_n_sq n (le_of_lt hu.1), mul_pow]
      have hs0 : s ≠ 0 := ne_of_gt hs
      field_simp
    rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioc hsimpl, integral_const_mul,
        ← intervalIntegral.integral_of_le (le_of_lt hu₀_pos)]
    have hsub : ∫ t in (0 : ℝ)..(n : ℝ), t ^ n * Real.exp (-t) ≤
        ∫ t in (0 : ℝ)..u₀, t ^ n * Real.exp (-t) := by
      have h1 : (∫ t in (0 : ℝ)..(n : ℝ), t ^ n * Real.exp (-t)) +
          (∫ t in (n : ℝ)..u₀, t ^ n * Real.exp (-t)) =
          ∫ t in (0 : ℝ)..u₀, t ^ n * Real.exp (-t) :=
        intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
      have h2 : 0 ≤ ∫ t in (n : ℝ)..u₀, t ^ n * Real.exp (-t) :=
        intervalIntegral.integral_nonneg hu₀ (fun t ht => mul_nonneg (pow_nonneg (by linarith [ht.1]) n) (le_of_lt (Real.exp_pos _)))
      linarith
    have hser := le_trans (incomplete_gamma_series6_lb n (by positivity : (0 : ℝ) ≤ n)) hsub
    have hmul := mul_le_mul_of_nonneg_left hser (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n / (2 * (Nat.factorial n : ℝ)))
    have heq : (2 : ℝ) ^ n / (2 * (Nat.factorial n : ℝ)) *
        ((n : ℝ) ^ (n + 1) * Real.exp (-(n : ℝ)) *
          (1 / ((n : ℝ) + 1) +
           (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
           (n : ℝ) ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) +
           (n : ℝ) ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) +
           (n : ℝ) ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) +
           (n : ℝ) ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) * ((n : ℝ) + 6)))) =
        (4 * (2 * (n : ℝ)) ^ n * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ)) * posL n n := by
      unfold posL
      rw [pow_succ, mul_pow]
      have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp; ring
    linarith
  -- Right integral ≥ -(1/7) * s^2 e^{-u₀} ≥ -(1/7) * (4 * (2n)^n e^{-n} / n!)
  have hright : -(1 / 7 : ℝ) * (4 * (2 * (n : ℝ)) ^ n * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ)) ≤
      s ^ 2 * ∫ u in Ioi u₀, Real.exp (-u) * gFun (X_n n u / s) := by
    have h1 : ∫ u in Ioi u₀, Real.exp (-u) * (-(1 / 7 : ℝ)) ≤
        ∫ u in Ioi u₀, Real.exp (-u) * gFun (X_n n u / s) := by
      apply setIntegral_mono_on ((integrableOn_exp_neg_Ioi u₀).mul_const _)
        (hg_int.mono_set (Ioi_subset_Ioi (le_of_lt hu₀_pos))) measurableSet_Ioi
      intro u hu
      exact mul_le_mul_of_nonneg_left
        (gFun_ge_neg_one_seventh (div_nonneg (X_n_nonneg n (le_of_lt (lt_trans hu₀_pos hu))) (le_of_lt hs)))
        (le_of_lt (Real.exp_pos _))
    rw [integral_mul_const, integral_exp_neg_Ioi_at u₀] at h1
    have h2 : s ^ 2 * Real.exp (-u₀) ≤ 4 * (2 * (n : ℝ)) ^ n * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ) := by
      rw [hsu_sq, mul_pow, mul_pow]
      have hfac : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have h2n : (0 : ℝ) ≤ 4 * (2 : ℝ) ^ n := by positivity
      calc 4 * ((2 : ℝ) ^ n * u₀ ^ n) / (Nat.factorial n : ℝ) * Real.exp (-u₀)
          = (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (u₀ ^ n * Real.exp (-u₀)) := by ring
        _ ≤ (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * ((n : ℝ) ^ n * Real.exp (-(n : ℝ))) :=
            mul_le_mul_of_nonneg_left hdec (by positivity)
        _ = 4 * ((2 : ℝ) ^ n * (n : ℝ) ^ n) * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ) := by ring
    nlinarith [sq_nonneg s]
  linarith

/-- Lower bound on `s * ∫_0^∞ e^{-u} ψ(X_n(u)/s) du` via the 2-line FTC tail bound:
    for `u₁ < n / 2` where `s = X_n n u₁`,
    `√(B_n n) - s * (1 + 2 u₁ / (n - 2 u₁)) * e^{-u₁} ≤ s * ∫_0^∞ e^{-u} ψ(X_n(u)/s) du`. -/
lemma T2_root_lower_bound {n : ℕ} (hn : 1 ≤ n) {s u₁ : ℝ} (hs : 0 < s) (hu₁ : 0 < u₁)
    (hlt : u₁ < (n : ℝ) / 2) (hsu₁ : s = X_n n u₁) :
    Real.sqrt (B_n n) - s * (1 + 2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁) ≤
    s * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * psiFun (X_n n u / s) := by
  have hint_psi := integrableOn_exp_neg_psi s hs n
  -- Step 1: s * ψ(X_n / s) ≥ (X_n - s)_+ ≥ (X_n - s) on Ioi u₁, and ≥ 0 on Ioc 0 u₁
  have hsplit : Ioi (0 : ℝ) = Ioc (0 : ℝ) u₁ ∪ Ioi u₁ := (Set.Ioc_union_Ioi_eq_Ioi (le_of_lt hu₁)).symm
  rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hint_psi.mono_set Ioc_subset_Ioi_self)
        (hint_psi.mono_set (Ioi_subset_Ioi (le_of_lt hu₁)))]
  have hleft_nn : 0 ≤ ∫ u in Ioc (0 : ℝ) u₁, Real.exp (-u) * psiFun (X_n n u / s) :=
    setIntegral_nonneg measurableSet_Ioc (fun u hu =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (psiFun_nonneg (div_nonneg (X_n_nonneg n (le_of_lt hu.1)) (le_of_lt hs))))
  have hright : (∫ u in Ioi u₁, Real.exp (-u) * X_n n u) - s * Real.exp (-u₁) ≤
      s * ∫ u in Ioi u₁, Real.exp (-u) * psiFun (X_n n u / s) := by
    have h1 : ∫ u in Ioi u₁, (Real.exp (-u) * X_n n u - s * Real.exp (-u)) ≤
        ∫ u in Ioi u₁, s * (Real.exp (-u) * psiFun (X_n n u / s)) := by
      apply setIntegral_mono_on
        ((integrableOn_exp_neg_mul_Xn n |>.mono_set (Ioi_subset_Ioi (le_of_lt hu₁))).sub
          ((integrableOn_exp_neg_Ioi u₁).const_mul s))
        ((hint_psi.mono_set (Ioi_subset_Ioi (le_of_lt hu₁))).const_mul s)
        measurableSet_Ioi
      intro u hu
      have hpsi := psiFun_ge_sub_one (x := X_n n u / s) (div_nonneg (X_n_nonneg n (le_of_lt (lt_trans hu₁ hu))) (le_of_lt hs))
      have hle : X_n n u / s - 1 ≤ psiFun (X_n n u / s) := le_trans (le_max_right _ _) hpsi
      have hmul : X_n n u - s ≤ s * psiFun (X_n n u / s) := by
        have := mul_le_mul_of_nonneg_left hle (le_of_lt hs)
        have heq : s * (X_n n u / s - 1) = X_n n u - s := by field_simp
        linarith
      have := mul_le_mul_of_nonneg_left hmul (le_of_lt (Real.exp_pos (-u)))
      simp only [Pi.sub_apply]
      linarith
    rw [integral_sub ((integrableOn_exp_neg_mul_Xn n).mono_set (Ioi_subset_Ioi (le_of_lt hu₁)))
          ((integrableOn_exp_neg_Ioi u₁).const_mul s),
        integral_const_mul, integral_const_mul, integral_exp_neg_Ioi_at u₁] at h1
    exact h1
  -- Step 2: ∫_{Ioi u₁} e^{-u} X_n = √(B_n) - ∫_{Ioc 0 u₁} e^{-u} X_n
  have hXn_split : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * X_n n u =
      (∫ u in Ioc (0 : ℝ) u₁, Real.exp (-u) * X_n n u) +
      (∫ u in Ioi u₁, Real.exp (-u) * X_n n u) := by
    rw [hsplit, setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
          ((integrableOn_exp_neg_mul_Xn n).mono_set Ioc_subset_Ioi_self)
          ((integrableOn_exp_neg_mul_Xn n).mono_set (Ioi_subset_Ioi (le_of_lt hu₁)))]
  rw [integral_exp_neg_mul_Xn n] at hXn_split
  -- Step 3: FTC bound on ∫_{Ioc 0 u₁} e^{-u} X_n
  have htail : ∫ u in Ioc (0 : ℝ) u₁, Real.exp (-u) * X_n n u ≤
      s * (2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁) := by
    have hcongr : ∫ u in Ioc (0 : ℝ) u₁, Real.exp (-u) * X_n n u =
        ((2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n)) *
        ∫ u in Ioc (0 : ℝ) u₁, u ^ ((n : ℝ) / 2) * Real.exp (-u) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioc (fun u hu => ?_)
      unfold X_n
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hu.1)]
      ring
    rw [hcongr]
    have hftc := ftc_gamma_tail_bound hn hu₁ hlt
    have hmul := mul_le_mul_of_nonneg_left hftc (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n))
    have heq : (2 : ℝ) ^ ((n : ℝ) / 2) / Real.sqrt (Nat.factorial n) *
        (2 * u₁ / ((n : ℝ) - 2 * u₁) * u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁)) =
        s * (2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁) := by
      rw [hsu₁]
      unfold X_n
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_of_lt hu₁)]
      ring
    linarith
  nlinarith

/-! ### Part 7: Two-Regime Proof of the Main Theorem (`n ≥ 46`) -/

/-- Helper: `c^n * e^{-c*n}` prefactor lower bound from Stirling upper bound. -/
lemma pref_stirling_lb {n : ℕ} (hn : 1 ≤ n) {c : ℝ} (hc : 0 < c) :
    (4 / (3 * Real.sqrt n)) * (2 * c * Real.exp (1 - c)) ^ n ≤
      4 * (2 * (c * (n : ℝ))) ^ n * Real.exp (-(c * (n : ℝ))) / (Nat.factorial n : ℝ) := by
  have hst := factorial_stirling_upper hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hden_pos : 0 < 3 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have h1 : 4 * (2 * (c * (n : ℝ))) ^ n * Real.exp (-(c * (n : ℝ))) / (3 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) ≤
      4 * (2 * (c * (n : ℝ))) ^ n * Real.exp (-(c * (n : ℝ))) / (Nat.factorial n : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hfac_pos hst
  have heq : 4 * (2 * (c * (n : ℝ))) ^ n * Real.exp (-(c * (n : ℝ))) / (3 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) =
      (4 / (3 * Real.sqrt n)) * (2 * c * Real.exp (1 - c)) ^ n := by
    have hexp : Real.exp (-(c * (n : ℝ))) * (Real.exp 1) ^ n = (Real.exp (1 - c)) ^ n := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    rw [div_pow, mul_pow, mul_pow, mul_pow, mul_pow]
    have hnn : (n : ℝ) ^ n ≠ 0 := by positivity
    have he1 : (Real.exp 1) ^ n ≠ 0 := by positivity
    have hsq : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
    calc 4 * ((2 : ℝ) ^ n * (c ^ n * (n : ℝ) ^ n)) * Real.exp (-(c * (n : ℝ))) /
          (3 * Real.sqrt n * ((n : ℝ) ^ n / (Real.exp 1) ^ n))
        = (4 / (3 * Real.sqrt n)) * ((2 : ℝ) ^ n * c ^ n * (Real.exp (-(c * (n : ℝ))) * (Real.exp 1) ^ n)) := by
          field_simp
      _ = (4 / (3 * Real.sqrt n)) * ((2 : ℝ) ^ n * c ^ n * (Real.exp (1 - c)) ^ n) := by rw [hexp]
  linarith

/-- Helper: `u ↦ u^n e^{-u}` is monotone increasing on `[0, n]`. -/
lemma pow_mul_exp_neg_mono {n : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ (n : ℝ)) :
    a ^ n * Real.exp (-a) ≤ b ^ n * Real.exp (-b) := by
  by_cases hn0 : n = 0
  · subst hn0; simp at hb; linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  -- Show (a/b)^n ≤ exp(a - b) ⇔ (b/a)^n ≥ exp(b - a), wait: b/a ≤ exp(b/a - 1) is the wrong way!
  -- Right way: a/b ≤ exp(a/b - 1), so (a/b)^n ≤ exp(n*(a/b - 1)) = exp((n/b)*(a - b)) ≤ exp(a - b) since a - b ≤ 0 and n/b ≥ 1!
  have h1 : a / b ≤ Real.exp (a / b - 1) := by linarith [Real.add_one_le_exp (a / b - 1)]
  have hpow : (a / b) ^ n ≤ (Real.exp (a / b - 1)) ^ n :=
    pow_le_pow_left₀ (by positivity) h1 n
  rw [div_pow, ← Real.exp_nat_mul] at hpow
  have hexp_le : Real.exp ((n : ℝ) * (a / b - 1)) ≤ Real.exp (a - b) := by
    apply Real.exp_le_exp.mpr
    have hdiff : (a - b) - (n : ℝ) * (a / b - 1) = (b - a) * ((n : ℝ) / b - 1) := by field_simp; ring
    have hge1 : 1 ≤ (n : ℝ) / b := (one_le_div hb_pos).mpr hb
    nlinarith
  have hle : a ^ n / b ^ n ≤ Real.exp (a - b) := le_trans hpow hexp_le
  rw [div_le_iff₀ (by positivity)] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (le_of_lt (Real.exp_pos (-a)))
  have hcancel : Real.exp (a - b) * Real.exp (-a) = Real.exp (-b) := by
    rw [← Real.exp_add]; congr 1; ring
  calc a ^ n * Real.exp (-a)
      ≤ Real.exp (a - b) * b ^ n * Real.exp (-a) := hmul
    _ = b ^ n * (Real.exp (a - b) * Real.exp (-a)) := by ring
    _ = b ^ n * Real.exp (-b) := by rw [hcancel]

set_option maxHeartbeats 800000 in
/-- **Main Theorem (Degree-Independent Sharp F19 for Two-Level Vacuum–Fock Superpositions)**:
    For every `n ≥ 46`, every `s > 0`, and any measurable radial kernel `L : ℝ → ℝ` satisfying
    `∫_0^∞ e^{-u} |L(u)| du ≤ (19/20) B_n` (which holds in particular for `L(u) = (-1)^n L_n(2u)`
    by `F19.diagonal_ratio_le_19_20` and the certified fourth-moment bound of `F19.Algebra`),
    the sharp F19 inequality holds strictly with constant `1`:
    `twoLevelWigner s n L < (twoLevelHusimi s n)^2`. -/
theorem twoLevel_highOrder_sharp_f19 {n : ℕ} (hn : 46 ≤ n) {s : ℝ} (hs : 0 < s)
    {L : ℝ → ℝ}
    (hL_meas : AEStronglyMeasurable L (volume.restrict (Ioi (0 : ℝ))))
    (hL_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * |L u|) (Ioi (0 : ℝ)) volume)
    (hA_le : ∫ u in Ioi (0 : ℝ), Real.exp (-u) * |L u| ≤ (19 / 20 : ℝ) * B_n n) :
    twoLevelWigner s n L < (twoLevelHusimi s n) ^ 2 := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hnR : (46 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set A := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * |L u|
  set I_psi := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * psiFun (X_n n u / s)
  set I_g := ∫ u in Ioi (0 : ℝ), Real.exp (-u) * gFun (X_n n u / s)
  -- Master reduction: (twoLevelHusimi s n)^2 - twoLevelWigner s n L ≥ s^2 * I_g + (s * I_psi)^2 - A
  have hH_lb : s * (1 + I_psi) ≤ twoLevelHusimi s n := twoLevelHusimi_ge_psi hs n
  have hW_int := twoLevelWigner_integrableOn hs n hL_meas hL_int
  have hW_ub : twoLevelWigner s n L ≤
      s ^ 2 + A + (2 / Real.pi) * s ^ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1) :=
    twoLevelWigner_le_simple hs n hL_int hW_int
  have hI_psi_nn : 0 ≤ I_psi :=
    setIntegral_nonneg measurableSet_Ioi (fun u hu =>
      mul_nonneg (le_of_lt (Real.exp_pos _)) (psiFun_nonneg (div_nonneg (X_n_nonneg n (le_of_lt hu)) (le_of_lt hs))))
  have hH_sq : (s * (1 + I_psi)) ^ 2 ≤ (twoLevelHusimi s n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hH_lb 2
  have hIg_eq : I_g = 2 * I_psi - (2 / Real.pi) * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1) := by
    unfold I_g I_psi gFun
    have hsplit : (fun u : ℝ => Real.exp (-u) * (2 * psiFun (X_n n u / s) - (2 / Real.pi) * max 0 (2 * (X_n n u / s) - 1))) =
        fun u : ℝ => 2 * (Real.exp (-u) * psiFun (X_n n u / s)) -
          (2 / Real.pi) * (Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1)) := by
      funext u; ring
    rw [hsplit, integral_sub ((integrableOn_exp_neg_psi s hs n).const_mul 2)
          ((integrableOn_exp_neg_max s hs n).const_mul (2 / Real.pi)),
        integral_const_mul, integral_const_mul]
  -- So it suffices to show A < s^2 * I_g + (s * I_psi)^2!
  suffices hgoal : A < s ^ 2 * I_g + (s * I_psi) ^ 2 by
    have hexp : (s * (1 + I_psi)) ^ 2 -
        (s ^ 2 + A + (2 / Real.pi) * s ^ 2 * ∫ u in Ioi (0 : ℝ), Real.exp (-u) * max 0 (2 * (X_n n u / s) - 1)) =
        s ^ 2 * I_g + (s * I_psi) ^ 2 - A := by
      rw [hIg_eq]; ring
    linarith
  -- Define u₀ = (1/2) * (s^2 * n! / 4)^(1/n) so s = 2 * X_n n u₀
  have hfac_pos : (0 : ℝ) < (Nat.factorial n : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  set u₀ : ℝ := (1 / 2 : ℝ) * (s ^ 2 * (Nat.factorial n : ℝ) / 4) ^ ((n : ℝ)⁻¹)
  have hu₀_pos : 0 < u₀ := by positivity
  have hsu : s = 2 * X_n n u₀ := by
    unfold X_n
    have h2u₀ : 2 * u₀ = (s ^ 2 * (Nat.factorial n : ℝ) / 4) ^ ((n : ℝ)⁻¹) := by simp only [u₀]; ring
    rw [h2u₀, ← Real.rpow_mul (by positivity)]
    have hexp : (n : ℝ)⁻¹ * ((n : ℝ) / 2) = 1 / 2 := by field_simp
    rw [hexp, ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg s),
        Real.sqrt_sq (le_of_lt hs), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsqf : Real.sqrt (Nat.factorial n) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hfac_pos)
    field_simp
  have hBn := B_n_bounds hn2
  -- Split into Regime 1 (u₀ ≤ (7/25)*n) and Regime 2 (u₀ ≥ (7/25)*n)!
  by_cases hreg : u₀ ≤ (7 / 25 : ℝ) * (n : ℝ)
  · -- ===== REGIME 1: u₀ ≤ (7/25) * n =====
    -- Step 1a: T1 = s^2 * I_g ≥ 0 (since pos_r(0.28 n) ≥ pos_r(0.45 n) > 1/7!)
    have hT1_nn : 0 ≤ s ^ 2 * I_g := by
      have hlb := T1_lower_bound hn1 hs hu₀_pos hsu
      have hposL_nn : 0 ≤ posL n u₀ := by unfold posL; positivity
      have hexp_ge : (13 / 100 : ℝ) ≤ Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) := by
        have h64 := rpow_64_sub_one_mul_le hn
        have harg : ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀ ≤ (9 / 2 : ℝ) * (9 / 20) := by
          have h1 : u₀ ≤ (9 / 20 : ℝ) * (n : ℝ) := by linarith
          have h64_nn : 0 ≤ (64 : ℝ) ^ ((n : ℝ)⁻¹) - 1 := by
            have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 64) (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
            linarith
          calc ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀
              ≤ ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * ((9 / 20 : ℝ) * (n : ℝ)) :=
                mul_le_mul_of_nonneg_left h1 h64_nn
            _ = (((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * (n : ℝ)) * (9 / 20 : ℝ) := by ring
            _ ≤ (9 / 2 : ℝ) * (9 / 20 : ℝ) := mul_le_mul_of_nonneg_right h64 (by norm_num)
        exact le_trans exp_neg_2025_ge (Real.exp_le_exp.mpr (by linarith))
      have hbrack : 0 ≤ posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7 := by
        nlinarith
      exact le_trans (mul_nonneg (by positivity) hbrack) hlb
    -- Step 1b: (s * I_psi)^2 > (19/20) * B_n ≥ A
    set u₁ : ℝ := (4 : ℝ) ^ ((n : ℝ)⁻¹) * u₀
    have hu₁_pos : 0 < u₁ := by positivity
    have hu₁_le : u₁ ≤ (182 / 625 : ℝ) * (n : ℝ) := by
      have h4 := rpow_four_inv_le hn
      calc u₁ = (4 : ℝ) ^ ((n : ℝ)⁻¹) * u₀ := rfl
        _ ≤ (26 / 25 : ℝ) * ((7 / 25 : ℝ) * (n : ℝ)) :=
            mul_le_mul h4 hreg (le_of_lt hu₀_pos) (by norm_num)
        _ = (182 / 625 : ℝ) * (n : ℝ) := by ring
    have hu₁_lt : u₁ < (n : ℝ) / 2 := by linarith
    have hsu₁ : s = X_n n u₁ := by
      rw [hsu]
      unfold X_n
      have harg : 2 * u₁ = (4 : ℝ) ^ ((n : ℝ)⁻¹) * (2 * u₀) := by simp only [u₁]; ring
      conv_rhs =>
        rw [harg, Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4)]
      have hexp : (n : ℝ)⁻¹ * ((n : ℝ) / 2) = 1 / 2 := by field_simp
      rw [hexp, ← Real.sqrt_eq_rpow, show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    have hroot := T2_root_lower_bound hn1 hs hu₁_pos hu₁_lt hsu₁
    -- Show s * (1 + 2u₁ / (n - 2u₁)) * e^{-u₁} < (1/40) * √(B_n)
    have herr : s * (1 + 2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁) < (1 / 40 : ℝ) * Real.sqrt (B_n n) := by
      -- 1 + 2u₁ / (n - 2u₁) = n / (n - 2u₁) ≤ 625 / 261 (since 2u₁ ≤ 364/625 * n)
      have hfac1 : 1 + 2 * u₁ / ((n : ℝ) - 2 * u₁) ≤ 625 / 261 := by
        have hden : (261 / 625 : ℝ) * (n : ℝ) ≤ (n : ℝ) - 2 * u₁ := by linarith
        have hden_pos : 0 < (n : ℝ) - 2 * u₁ := by linarith
        have heq : 1 + 2 * u₁ / ((n : ℝ) - 2 * u₁) = (n : ℝ) / ((n : ℝ) - 2 * u₁) := by field_simp; ring
        rw [heq, div_le_iff₀ hden_pos]
        nlinarith
      -- Bound (s * e^{-u₁})^2 = (2 u₁)^n * e^{-2 u₁} / n! using pow_mul_exp_neg_mono + factorial_stirling_lower
      have hse_sq : (s * Real.exp (-u₁)) ^ 2 ≤ (1 / (2 * Real.sqrt n)) * (895 / 1000 : ℝ) ^ n := by
        rw [mul_pow, hsu₁, X_n_sq n (le_of_lt hu₁_pos)]
        have hmono_u : (2 * u₁) ^ n * Real.exp (-(2 * u₁)) ≤
            ((364 / 625 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((364 / 625 : ℝ) * (n : ℝ))) :=
          pow_mul_exp_neg_mono (by positivity) (by linarith) (by linarith)
        have hexp2 : (Real.exp (-u₁)) ^ 2 = Real.exp (-(2 * u₁)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [hexp2]
        have hst := factorial_stirling_lower hn1
        have h1 : (2 * u₁) ^ n / (Nat.factorial n : ℝ) * Real.exp (-(2 * u₁)) ≤
            ((364 / 625 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((364 / 625 : ℝ) * (n : ℝ))) /
            (2 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) := by
          calc (2 * u₁) ^ n / (Nat.factorial n : ℝ) * Real.exp (-(2 * u₁))
              = ((2 * u₁) ^ n * Real.exp (-(2 * u₁))) / (Nat.factorial n : ℝ) := by ring
            _ ≤ (((364 / 625 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((364 / 625 : ℝ) * (n : ℝ)))) / (Nat.factorial n : ℝ) :=
                div_le_div_of_nonneg_right hmono_u (le_of_lt hfac_pos)
            _ ≤ (((364 / 625 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((364 / 625 : ℝ) * (n : ℝ)))) /
                (2 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hst
        have h2 : ((364 / 625 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((364 / 625 : ℝ) * (n : ℝ))) /
            (2 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n) =
            (1 / (2 * Real.sqrt n)) * ((364 / 625 : ℝ) * Real.exp (1 - 364 / 625)) ^ n := by
          have hexp : Real.exp (-((364 / 625 : ℝ) * (n : ℝ))) * (Real.exp 1) ^ n =
              (Real.exp (1 - 364 / 625)) ^ n := by
            rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
          rw [div_pow, mul_pow, mul_pow]
          have hnn : (n : ℝ) ^ n ≠ 0 := by positivity
          have he1 : (Real.exp 1) ^ n ≠ 0 := by positivity
          have hsq : Real.sqrt n ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
          calc ((364 / 625 : ℝ) ^ n * (n : ℝ) ^ n) * Real.exp (-((364 / 625 : ℝ) * (n : ℝ))) /
                (2 * Real.sqrt n * ((n : ℝ) ^ n / (Real.exp 1) ^ n))
              = (1 / (2 * Real.sqrt n)) * ((364 / 625 : ℝ) ^ n * (Real.exp (-((364 / 625 : ℝ) * (n : ℝ))) * (Real.exp 1) ^ n)) := by
                field_simp
            _ = (1 / (2 * Real.sqrt n)) * ((364 / 625 : ℝ) ^ n * (Real.exp (1 - 364 / 625)) ^ n) := by rw [hexp]
        have h3 : ((364 / 625 : ℝ) * Real.exp (1 - 364 / 625)) ^ n ≤ (895 / 1000 : ℝ) ^ n :=
          pow_le_pow_left₀ (by positivity) regime1_base_bound n
        calc (2 * u₁) ^ n / (Nat.factorial n : ℝ) * Real.exp (-(2 * u₁))
            ≤ (1 / (2 * Real.sqrt n)) * ((364 / 625 : ℝ) * Real.exp (1 - 364 / 625)) ^ n := by linarith [h1, h2]
          _ ≤ (1 / (2 * Real.sqrt n)) * (895 / 1000 : ℝ) ^ n := by gcongr
      -- Now square both sides of the target: (s * e^{-u₁} * (625/261))^2 < (1/1600) * B_n!
      have hpow46 : (895 / 1000 : ℝ) ^ n ≤ (895 / 1000 : ℝ) ^ 46 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      have hsq_lt : (s * (1 + 2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁)) ^ 2 <
          ((1 / 40 : ℝ) * Real.sqrt (B_n n)) ^ 2 := by
        conv_rhs => rw [mul_pow, Real.sq_sqrt (le_of_lt (B_n_pos n))]
        have h1 : (s * (1 + 2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁)) ^ 2 ≤
            (625 / 261 : ℝ) ^ 2 * (s * Real.exp (-u₁)) ^ 2 := by
          have heq : (s * (1 + 2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁)) ^ 2 =
              (1 + 2 * u₁ / ((n : ℝ) - 2 * u₁)) ^ 2 * (s * Real.exp (-u₁)) ^ 2 := by ring
          have hden_pos : 0 < (n : ℝ) - 2 * u₁ := by linarith
          rw [heq]
          gcongr
        have hsqrt_ge : (46 : ℝ) ≤ (Real.sqrt n) ^ 2 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg n)]; exact hnR
        have hnum : (625 / 261 : ℝ) ^ 2 * (895 / 1000 : ℝ) ^ 46 < (1 / 40 : ℝ) ^ 2 * 2 * 46 := by
          have h5 : (895 / 1000 : ℝ) ^ 5 ≤ 58 / 100 := by norm_num
          have h45 : (895 / 1000 : ℝ) ^ 45 ≤ (58 / 100 : ℝ) ^ 9 := by
            rw [show (45 : ℕ) = 5 * 9 by norm_num, pow_mul]
            exact pow_le_pow_left₀ (by norm_num) h5 9
          have h46 : (895 / 1000 : ℝ) ^ 46 ≤ (58 / 100 : ℝ) ^ 9 * (895 / 1000) := by
            rw [pow_succ]; exact mul_le_mul_of_nonneg_right h45 (by norm_num)
          have hfin : (625 / 261 : ℝ) ^ 2 * ((58 / 100 : ℝ) ^ 9 * (895 / 1000)) < (1 / 40 : ℝ) ^ 2 * 2 * 46 := by
            norm_num
          nlinarith
        have h2 : (625 / 261 : ℝ) ^ 2 * ((1 / (2 * Real.sqrt n)) * (895 / 1000 : ℝ) ^ 46) <
            (1 / 40 : ℝ) ^ 2 * Real.sqrt n := by
          have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
          rw [show (625 / 261 : ℝ) ^ 2 * ((1 / (2 * Real.sqrt n)) * (895 / 1000 : ℝ) ^ 46) =
              ((625 / 261 : ℝ) ^ 2 * (895 / 1000 : ℝ) ^ 46) / (2 * Real.sqrt n) by ring]
          rw [div_lt_iff₀ (by positivity)]
          calc (625 / 261 : ℝ) ^ 2 * (895 / 1000 : ℝ) ^ 46
              < (1 / 40 : ℝ) ^ 2 * 2 * 46 := hnum
            _ ≤ (1 / 40 : ℝ) ^ 2 * 2 * (Real.sqrt n) ^ 2 := by gcongr
            _ = (1 / 40 : ℝ) ^ 2 * Real.sqrt n * (2 * Real.sqrt n) := by ring
        calc (s * (1 + 2 * u₁ / ((n : ℝ) - 2 * u₁)) * Real.exp (-u₁)) ^ 2
            ≤ (625 / 261 : ℝ) ^ 2 * (s * Real.exp (-u₁)) ^ 2 := h1
          _ ≤ (625 / 261 : ℝ) ^ 2 * ((1 / (2 * Real.sqrt n)) * (895 / 1000 : ℝ) ^ n) := by gcongr
          _ ≤ (625 / 261 : ℝ) ^ 2 * ((1 / (2 * Real.sqrt n)) * (895 / 1000 : ℝ) ^ 46) := by gcongr
          _ < (1 / 40 : ℝ) ^ 2 * Real.sqrt n := h2
          _ ≤ (1 / 40 : ℝ) ^ 2 * B_n n := by gcongr; exact hBn.1
      nlinarith [Real.sqrt_nonneg (B_n n)]
    have hT2_gt : (19 / 20 : ℝ) * B_n n < (s * I_psi) ^ 2 := by
      have hroot' : (39 / 40 : ℝ) * Real.sqrt (B_n n) < s * I_psi := by linarith
      have hsq : ((39 / 40 : ℝ) * Real.sqrt (B_n n)) ^ 2 < (s * I_psi) ^ 2 :=
        pow_lt_pow_left₀ hroot' (by positivity) (by norm_num)
      rw [mul_pow, Real.sq_sqrt (le_of_lt (B_n_pos n))] at hsq
      have hBn_pos : 0 < B_n n := B_n_pos n
      nlinarith
    linarith
  · -- ===== REGIME 2: u₀ > (7/25) * n =====
    have hu₀_ge : (7 / 25 : ℝ) * (n : ℝ) ≤ u₀ := le_of_lt (not_le.mp hreg)
    have hT2_nn : 0 ≤ (s * I_psi) ^ 2 := sq_nonneg _
    -- It suffices to show √(2n) < s^2 * I_g (since A ≤ (19/20) B_n < B_n ≤ √(2n))!
    suffices hT1_gt : Real.sqrt (2 * n) < s ^ 2 * I_g by
      have hBn_pos : 0 < B_n n := B_n_pos n
      linarith [hBn.2]
    have hsu_sq : s ^ 2 = 4 * (2 * u₀) ^ n / (Nat.factorial n : ℝ) := by
      rw [hsu, mul_pow, X_n_sq n (le_of_lt hu₀_pos)]; ring
    -- Split [0.28 n, ∞) into 4 sub-intervals: [0.28n, 0.45n], [0.45n, 0.65n], [0.65n, n], [n, ∞)
    by_cases h1 : u₀ ≤ (9 / 20 : ℝ) * (n : ℝ)
    · -- Sub-interval 1: u₀ ∈ [0.28 n, 0.45 n]
      have hlb := T1_lower_bound hn1 hs hu₀_pos hsu
      have hposL : posL 46 ((7 / 25 : ℝ) * 46) ≤ posL n u₀ :=
        le_trans (posL_ge_46 hn (by norm_num)) (posL_mono (by positivity) hu₀_ge)
      have hposL_num : (44 / 1000 : ℝ) ≤ posL 46 ((7 / 25 : ℝ) * 46) := by unfold posL; norm_num
      have hposR : (13 / 100 : ℝ) ≤ Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) := by
        have h64 := rpow_64_sub_one_mul_le hn
        have h64_nn : 0 ≤ (64 : ℝ) ^ ((n : ℝ)⁻¹) - 1 := by
          have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 64) (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
          linarith
        have harg : ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀ ≤ (9 / 2 : ℝ) * (9 / 20) := by
          calc ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀
              ≤ ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * ((9 / 20 : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left h1 h64_nn
            _ = (((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * (n : ℝ)) * (9 / 20 : ℝ) := by ring
            _ ≤ (9 / 2 : ℝ) * (9 / 20 : ℝ) := mul_le_mul_of_nonneg_right h64 (by norm_num)
        exact le_trans exp_neg_2025_ge (Real.exp_le_exp.mpr (by linarith))
      have hbrack : (1 / 10 : ℝ) ≤ posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7 := by
        linarith
      have hpref : (4 / (3 * Real.sqrt n)) * (1149 / 1000 : ℝ) ^ n ≤ s ^ 2 * Real.exp (-u₀) := by
        have hm := pow_mul_exp_neg_mono (n := n) (a := (7 / 25 : ℝ) * (n : ℝ)) (b := u₀) (by positivity) hu₀_ge (by linarith)
        have hst := pref_stirling_lb hn1 (c := (7 / 25 : ℝ)) (by norm_num)
        have hpow : (1149 / 1000 : ℝ) ^ n ≤ (2 * (7 / 25 : ℝ) * Real.exp (1 - 7 / 25)) ^ n :=
          pow_le_pow_left₀ (by norm_num) regime2_base_028 n
        have hpref_u : 4 * (2 * ((7 / 25 : ℝ) * (n : ℝ))) ^ n * Real.exp (-((7 / 25 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ) ≤
            s ^ 2 * Real.exp (-u₀) := by
          rw [hsu_sq]
          conv_lhs => rw [mul_pow]
          conv_rhs => rw [mul_pow]
          calc 4 * ((2 : ℝ) ^ n * ((7 / 25 : ℝ) * (n : ℝ)) ^ n) * Real.exp (-((7 / 25 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ)
              = (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (((7 / 25 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((7 / 25 : ℝ) * (n : ℝ)))) := by ring
            _ ≤ (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (u₀ ^ n * Real.exp (-u₀)) :=
                mul_le_mul_of_nonneg_left hm (by positivity)
            _ = 4 * ((2 : ℝ) ^ n * u₀ ^ n) / (Nat.factorial n : ℝ) * Real.exp (-u₀) := by ring
        calc (4 / (3 * Real.sqrt n)) * (1149 / 1000 : ℝ) ^ n
            ≤ (4 / (3 * Real.sqrt n)) * (2 * (7 / 25 : ℝ) * Real.exp (1 - 7 / 25)) ^ n := by gcongr
          _ ≤ 4 * (2 * ((7 / 25 : ℝ) * (n : ℝ))) ^ n * Real.exp (-((7 / 25 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ) := hst
          _ ≤ s ^ 2 * Real.exp (-u₀) := hpref_u
      -- Need √(2n) < (4/(3√n)) * (1149/1000)^n * (1/10) ⇔ (15 * √2 / 2) * n < (1149/1000)^n
      -- Check: 15 * √2 / 2 < 11, and for all n ≥ 46: 11 * n < (1149/1000)^n!
      have hexp_dom : ∀ m : ℕ, 46 ≤ m → 11 * (m : ℝ) < (1149 / 1000 : ℝ) ^ m := by
        intro m hm
        induction m, hm using Nat.le_induction with
        | base =>
          have h5 : (2 : ℝ) ≤ (1149 / 1000 : ℝ) ^ 5 := by norm_num
          have h45 : (2 : ℝ) ^ 9 ≤ (1149 / 1000 : ℝ) ^ 45 := by
            rw [show (45 : ℕ) = 5 * 9 by norm_num, pow_mul]
            exact pow_le_pow_left₀ (by norm_num) h5 9
          have h46 : (2 : ℝ) ^ 9 ≤ (1149 / 1000 : ℝ) ^ 46 := by
            rw [pow_succ]; nlinarith
          norm_num at h46 ⊢
        | succ k hk ih =>
          rw [pow_succ]; push_cast
          have hkR : (46 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
          nlinarith
      have hsqrt2 : Real.sqrt 2 < 142 / 100 := by
        rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have htarget : Real.sqrt (2 * n) < (4 / (3 * Real.sqrt n)) * (1149 / 1000 : ℝ) ^ n * (1 / 10 : ℝ) := by
        rw [Real.sqrt_mul (by norm_num)]
        have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
        have hdom := hexp_dom n hn
        have hmul : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) < 4 * (1149 / 1000 : ℝ) ^ n * (1 / 10 : ℝ) := by
          have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
          have hL : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) = 3 * Real.sqrt 2 * (n : ℝ) := by
            calc Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n)
                = 3 * Real.sqrt 2 * (Real.sqrt n * Real.sqrt n) := by ring
              _ = 3 * Real.sqrt 2 * (n : ℝ) := by rw [hsq]
          rw [hL]
          nlinarith
        have heq : (4 / (3 * Real.sqrt n)) * (1149 / 1000 : ℝ) ^ n * (1 / 10 : ℝ) =
            (4 * (1149 / 1000 : ℝ) ^ n * (1 / 10 : ℝ)) / (3 * Real.sqrt n) := by ring
        rw [heq, lt_div_iff₀ (by positivity)]
        exact hmul
      calc Real.sqrt (2 * n)
          < (4 / (3 * Real.sqrt n)) * (1149 / 1000 : ℝ) ^ n * (1 / 10 : ℝ) := htarget
        _ ≤ (s ^ 2 * Real.exp (-u₀)) * (posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7) :=
            mul_le_mul hpref hbrack (by norm_num) (by positivity)
        _ ≤ s ^ 2 * I_g := hlb
    · by_cases h2 : u₀ ≤ (13 / 20 : ℝ) * (n : ℝ)
      · -- Sub-interval 2: u₀ ∈ (0.45 n, 0.65 n]
        have hu₀_ge1 : (9 / 20 : ℝ) * (n : ℝ) ≤ u₀ := le_of_lt (not_le.mp h1)
        have hlb := T1_lower_bound hn1 hs hu₀_pos hsu
        have hposL : posL 46 ((9 / 20 : ℝ) * 46) ≤ posL n u₀ :=
          le_trans (posL_ge_46 hn (by norm_num)) (posL_mono (by positivity) hu₀_ge1)
        have hposL_num : (88 / 1000 : ℝ) ≤ posL 46 ((9 / 20 : ℝ) * 46) := by unfold posL; norm_num
        have hposR : (1 / 21 : ℝ) ≤ Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) := by
          have h64 := rpow_64_sub_one_mul_le hn
          have h64_nn : 0 ≤ (64 : ℝ) ^ ((n : ℝ)⁻¹) - 1 := by
            have := Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 64) (by positivity : (0 : ℝ) ≤ (n : ℝ)⁻¹)
            linarith
          have harg : ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀ ≤ (9 / 2 : ℝ) * (13 / 20) := by
            calc ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀
                ≤ ((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * ((13 / 20 : ℝ) * (n : ℝ)) := mul_le_mul_of_nonneg_left h2 h64_nn
              _ = (((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * (n : ℝ)) * (13 / 20 : ℝ) := by ring
              _ ≤ (9 / 2 : ℝ) * (13 / 20 : ℝ) := mul_le_mul_of_nonneg_right h64 (by norm_num)
          exact le_trans exp_neg_2925_ge (Real.exp_le_exp.mpr (by linarith))
        have hbrack : (1 / 100 : ℝ) ≤ posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7 := by
          linarith
        have hpref : (4 / (3 * Real.sqrt n)) * (15 / 10 : ℝ) ^ n ≤ s ^ 2 * Real.exp (-u₀) := by
          have hm := pow_mul_exp_neg_mono (n := n) (a := (9 / 20 : ℝ) * (n : ℝ)) (b := u₀) (by positivity) hu₀_ge1 (by linarith)
          have hst := pref_stirling_lb hn1 (c := (9 / 20 : ℝ)) (by norm_num)
          have hpow : (15 / 10 : ℝ) ^ n ≤ (2 * (9 / 20 : ℝ) * Real.exp (1 - 9 / 20)) ^ n :=
            pow_le_pow_left₀ (by norm_num) regime2_base_045 n
          have hpref_u : 4 * (2 * ((9 / 20 : ℝ) * (n : ℝ))) ^ n * Real.exp (-((9 / 20 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ) ≤
              s ^ 2 * Real.exp (-u₀) := by
            rw [hsu_sq]
            conv_lhs => rw [mul_pow]
            conv_rhs => rw [mul_pow]
            calc 4 * ((2 : ℝ) ^ n * ((9 / 20 : ℝ) * (n : ℝ)) ^ n) * Real.exp (-((9 / 20 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ)
                = (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (((9 / 20 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((9 / 20 : ℝ) * (n : ℝ)))) := by ring
              _ ≤ (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (u₀ ^ n * Real.exp (-u₀)) :=
                  mul_le_mul_of_nonneg_left hm (by positivity)
              _ = 4 * ((2 : ℝ) ^ n * u₀ ^ n) / (Nat.factorial n : ℝ) * Real.exp (-u₀) := by ring
          calc (4 / (3 * Real.sqrt n)) * (15 / 10 : ℝ) ^ n
              ≤ (4 / (3 * Real.sqrt n)) * (2 * (9 / 20 : ℝ) * Real.exp (1 - 9 / 20)) ^ n := by gcongr
            _ ≤ 4 * (2 * ((9 / 20 : ℝ) * (n : ℝ))) ^ n * Real.exp (-((9 / 20 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ) := hst
            _ ≤ s ^ 2 * Real.exp (-u₀) := hpref_u
        have hexp_dom : ∀ m : ℕ, 46 ≤ m → 120 * (m : ℝ) < (15 / 10 : ℝ) ^ m := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base =>
            have h2 : (2 : ℝ) ≤ (15 / 10 : ℝ) ^ 2 := by norm_num
            have h46 : (2 : ℝ) ^ 23 ≤ (15 / 10 : ℝ) ^ 46 := by
              rw [show (46 : ℕ) = 2 * 23 by norm_num, pow_mul]
              exact pow_le_pow_left₀ (by norm_num) h2 23
            norm_num at h46 ⊢
          | succ k hk ih =>
            rw [pow_succ]; push_cast
            have hkR : (46 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            nlinarith
        have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have htarget : Real.sqrt (2 * n) < (4 / (3 * Real.sqrt n)) * (15 / 10 : ℝ) ^ n * (1 / 100 : ℝ) := by
          rw [Real.sqrt_mul (by norm_num)]
          have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
          have hdom := hexp_dom n hn
          have hmul : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) < 4 * (15 / 10 : ℝ) ^ n * (1 / 100 : ℝ) := by
            have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
            have hL : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) = 3 * Real.sqrt 2 * (n : ℝ) := by
              calc Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n)
                  = 3 * Real.sqrt 2 * (Real.sqrt n * Real.sqrt n) := by ring
                _ = 3 * Real.sqrt 2 * (n : ℝ) := by rw [hsq]
            rw [hL]; nlinarith
          have heq : (4 / (3 * Real.sqrt n)) * (15 / 10 : ℝ) ^ n * (1 / 100 : ℝ) =
              (4 * (15 / 10 : ℝ) ^ n * (1 / 100 : ℝ)) / (3 * Real.sqrt n) := by ring
          rw [heq, lt_div_iff₀ (by positivity)]
          exact hmul
        calc Real.sqrt (2 * n)
            < (4 / (3 * Real.sqrt n)) * (15 / 10 : ℝ) ^ n * (1 / 100 : ℝ) := htarget
          _ ≤ (s ^ 2 * Real.exp (-u₀)) * (posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7) :=
              mul_le_mul hpref hbrack (by norm_num) (by positivity)
          _ ≤ s ^ 2 * I_g := hlb
      · by_cases h3 : u₀ ≤ (n : ℝ)
        · -- Sub-interval 3: u₀ ∈ (0.65 n, n]
          have hu₀_ge2 : (13 / 20 : ℝ) * (n : ℝ) ≤ u₀ := le_of_lt (not_le.mp h2)
          have hlb := T1_lower_bound hn1 hs hu₀_pos hsu
          have hposL : posL 46 ((13 / 20 : ℝ) * 46) ≤ posL n u₀ :=
            le_trans (posL_ge_46 hn (by norm_num)) (posL_mono (by positivity) hu₀_ge2)
          have hposL_num : (16 / 100 : ℝ) ≤ posL 46 ((13 / 20 : ℝ) * 46) := by unfold posL; norm_num
          have hposR_nn : 0 ≤ (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) := by positivity
          have hbrack : (1 / 100 : ℝ) ≤ posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7 := by
            linarith
          have hpref : (4 / (3 * Real.sqrt n)) * (18 / 10 : ℝ) ^ n ≤ s ^ 2 * Real.exp (-u₀) := by
            have hm := pow_mul_exp_neg_mono (n := n) (a := (13 / 20 : ℝ) * (n : ℝ)) (b := u₀) (by positivity) hu₀_ge2 h3
            have hst := pref_stirling_lb hn1 (c := (13 / 20 : ℝ)) (by norm_num)
            have hpow : (18 / 10 : ℝ) ^ n ≤ (2 * (13 / 20 : ℝ) * Real.exp (1 - 13 / 20)) ^ n :=
              pow_le_pow_left₀ (by norm_num) regime2_base_065 n
            have hpref_u : 4 * (2 * ((13 / 20 : ℝ) * (n : ℝ))) ^ n * Real.exp (-((13 / 20 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ) ≤
                s ^ 2 * Real.exp (-u₀) := by
              rw [hsu_sq]
              conv_lhs => rw [mul_pow]
              conv_rhs => rw [mul_pow]
              calc 4 * ((2 : ℝ) ^ n * ((13 / 20 : ℝ) * (n : ℝ)) ^ n) * Real.exp (-((13 / 20 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ)
                  = (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (((13 / 20 : ℝ) * (n : ℝ)) ^ n * Real.exp (-((13 / 20 : ℝ) * (n : ℝ)))) := by ring
                _ ≤ (4 * (2 : ℝ) ^ n / (Nat.factorial n : ℝ)) * (u₀ ^ n * Real.exp (-u₀)) :=
                    mul_le_mul_of_nonneg_left hm (by positivity)
                _ = 4 * ((2 : ℝ) ^ n * u₀ ^ n) / (Nat.factorial n : ℝ) * Real.exp (-u₀) := by ring
            calc (4 / (3 * Real.sqrt n)) * (18 / 10 : ℝ) ^ n
                ≤ (4 / (3 * Real.sqrt n)) * (2 * (13 / 20 : ℝ) * Real.exp (1 - 13 / 20)) ^ n := by gcongr
              _ ≤ 4 * (2 * ((13 / 20 : ℝ) * (n : ℝ))) ^ n * Real.exp (-((13 / 20 : ℝ) * (n : ℝ))) / (Nat.factorial n : ℝ) := hst
              _ ≤ s ^ 2 * Real.exp (-u₀) := hpref_u
          have hexp_dom : ∀ m : ℕ, 46 ≤ m → 120 * (m : ℝ) < (18 / 10 : ℝ) ^ m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base =>
              have h2 : (2 : ℝ) ≤ (18 / 10 : ℝ) ^ 2 := by norm_num
              have h46 : (2 : ℝ) ^ 23 ≤ (18 / 10 : ℝ) ^ 46 := by
                rw [show (46 : ℕ) = 2 * 23 by norm_num, pow_mul]
                exact pow_le_pow_left₀ (by norm_num) h2 23
              norm_num at h46 ⊢
            | succ k hk ih =>
              rw [pow_succ]; push_cast
              have hkR : (46 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              nlinarith
          have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have htarget : Real.sqrt (2 * n) < (4 / (3 * Real.sqrt n)) * (18 / 10 : ℝ) ^ n * (1 / 100 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]
            have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
            have hdom := hexp_dom n hn
            have hmul : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) < 4 * (18 / 10 : ℝ) ^ n * (1 / 100 : ℝ) := by
              have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
              have hL : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) = 3 * Real.sqrt 2 * (n : ℝ) := by
                calc Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n)
                    = 3 * Real.sqrt 2 * (Real.sqrt n * Real.sqrt n) := by ring
                  _ = 3 * Real.sqrt 2 * (n : ℝ) := by rw [hsq]
              rw [hL]; nlinarith
            have heq : (4 / (3 * Real.sqrt n)) * (18 / 10 : ℝ) ^ n * (1 / 100 : ℝ) =
                (4 * (18 / 10 : ℝ) ^ n * (1 / 100 : ℝ)) / (3 * Real.sqrt n) := by ring
            rw [heq, lt_div_iff₀ (by positivity)]
            exact hmul
          calc Real.sqrt (2 * n)
              < (4 / (3 * Real.sqrt n)) * (18 / 10 : ℝ) ^ n * (1 / 100 : ℝ) := htarget
            _ ≤ (s ^ 2 * Real.exp (-u₀)) * (posL n u₀ + (77 / 50 : ℝ) * Real.exp (-(((64 : ℝ) ^ ((n : ℝ)⁻¹) - 1) * u₀)) - 1 / 7) :=
                mul_le_mul hpref hbrack (by norm_num) (by positivity)
            _ ≤ s ^ 2 * I_g := hlb
        · -- Sub-interval 4: u₀ > n
          have hu₀_ge3 : (n : ℝ) ≤ u₀ := le_of_lt (not_le.mp h3)
          have hlb := T1_large_u0_lb hn1 hs hu₀_ge3 hsu
          have hposL : posL 46 (1 * 46) ≤ posL n (1 * n) := posL_ge_46 hn (by norm_num)
          rw [one_mul, one_mul] at hposL
          have hposL_num : (4 / 10 : ℝ) ≤ posL 46 46 := by unfold posL; norm_num
          have hbrack : (1 / 4 : ℝ) ≤ posL n n - 1 / 7 := by linarith
          have hst := pref_stirling_lb hn1 (c := 1) (by norm_num)
          simp only [one_mul, mul_one, sub_self, Real.exp_zero] at hst
          have hexp_dom : ∀ m : ℕ, 46 ≤ m → 10 * (m : ℝ) < (2 : ℝ) ^ m := by
            intro m hm
            induction m, hm using Nat.le_induction with
            | base => norm_num
            | succ k hk ih =>
              rw [pow_succ]; push_cast
              have hkR : (46 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              nlinarith
          have hsqrt2 : Real.sqrt 2 < 3 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
          have htarget : Real.sqrt (2 * n) < (4 / (3 * Real.sqrt n)) * (2 : ℝ) ^ n * (1 / 4 : ℝ) := by
            rw [Real.sqrt_mul (by norm_num)]
            have hsqn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
            have hdom := hexp_dom n hn
            have hmul : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) < 4 * (2 : ℝ) ^ n * (1 / 4 : ℝ) := by
              have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg n)
              have hL : Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n) = 3 * Real.sqrt 2 * (n : ℝ) := by
                calc Real.sqrt 2 * Real.sqrt n * (3 * Real.sqrt n)
                    = 3 * Real.sqrt 2 * (Real.sqrt n * Real.sqrt n) := by ring
                  _ = 3 * Real.sqrt 2 * (n : ℝ) := by rw [hsq]
              rw [hL]; nlinarith
            have heq : (4 / (3 * Real.sqrt n)) * (2 : ℝ) ^ n * (1 / 4 : ℝ) =
                (4 * (2 : ℝ) ^ n * (1 / 4 : ℝ)) / (3 * Real.sqrt n) := by ring
            rw [heq, lt_div_iff₀ (by positivity)]
            exact hmul
          calc Real.sqrt (2 * n)
              < (4 / (3 * Real.sqrt n)) * (2 : ℝ) ^ n * (1 / 4 : ℝ) := htarget
            _ ≤ (4 * (2 * (n : ℝ)) ^ n * Real.exp (-(n : ℝ)) / (Nat.factorial n : ℝ)) * (posL n n - 1 / 7) :=
                mul_le_mul hst hbrack (by norm_num) (by positivity)
            _ ≤ s ^ 2 * I_g := hlb


/-- Concrete Laguerre-kernel ratio `∫_0^∞ e^{-u} |(-1)^n L_n(2u)| du ≤ (19/20) B_n` for all `n ≥ 8`,
    instantiating `F19.diagonal_ratio_le_19_20` with the formally verified fourth-moment certificate
    `F19.radialFock_eighth_bound` and Gamma lower bound `F19.radialHusimi_eighth_lower`. -/
theorem laguerre_diagonal_ratio_le_19_20 {n : ℕ} (hn : 8 ≤ n) :
    ∫ u in Ioi (0 : ℝ), Real.exp (-u) * |(-1 : ℝ) ^ n * laguerre n (2 * u)| ≤
      (19 / 20 : ℝ) * B_n n := by
  have heq : (fun u : ℝ => Real.exp (-u) * |(-1 : ℝ) ^ n * laguerre n (2 * u)|) =
      fun u : ℝ => |radialFock n u| := by
    funext u
    unfold radialFock
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (Real.exp_pos (-u))]
  rw [heq]
  have hpoly_eq : fourthMomentPoly n = momentPoly (n : ℝ) := by
    unfold fourthMomentPoly momentPoly; ring
  have hA0 : 0 ≤ ∫ u in Ioi (0 : ℝ), |radialFock n u| :=
    setIntegral_nonneg measurableSet_Ioi (fun _ _ => abs_nonneg _)
  have hA8 : (∫ u in Ioi (0 : ℝ), |radialFock n u|) ^ 8 ≤
      Real.pi ^ 4 * fourthMomentPoly n / 1728 := by
    rw [hpoly_eq]; exact radialFock_eighth_bound n
  have hB8 : Real.pi ^ 4 * ((n : ℝ) + 1 / 2) ^ 4 / 16 ≤ (B_n n) ^ 8 := by
    unfold B_n; exact radialHusimi_eighth_lower n
  exact diagonal_ratio_le_19_20 hn hA0 (B_n_pos n) hA8 hB8

/-- **Headline Concrete Theorem (Degree-Independent Sharp F19 for Actual Laguerre Superpositions)**:
    For every `n ≥ 46` and every `s > 0`, the actual two-level vacuum–Fock superposition
    `s|0⟩ + |n⟩` (with concrete Laguerre kernel `L(u) = (-1)^n L_n(2u)`) satisfies the strict
    sharp F19 inequality with constant `1` and **zero external hypotheses**:
    `twoLevelWigner s n (fun u => (-1)^n * laguerre n (2*u)) < (twoLevelHusimi s n)^2`. -/
theorem twoLevel_laguerre_sharp_f19 {n : ℕ} (hn : 46 ≤ n) {s : ℝ} (hs : 0 < s) :
    twoLevelWigner s n (fun u => (-1 : ℝ) ^ n * laguerre n (2 * u)) <
      (twoLevelHusimi s n) ^ 2 := by
  have hL_cont : Continuous (fun u : ℝ => (-1 : ℝ) ^ n * laguerre n (2 * u)) := by
    unfold laguerre
    fun_prop
  have hL_meas : AEStronglyMeasurable (fun u : ℝ => (-1 : ℝ) ^ n * laguerre n (2 * u))
      (volume.restrict (Ioi (0 : ℝ))) := hL_cont.aestronglyMeasurable
  have hL_int : IntegrableOn (fun u : ℝ => Real.exp (-u) * |(-1 : ℝ) ^ n * laguerre n (2 * u)|)
      (Ioi (0 : ℝ)) volume := by
    have heq : (fun u : ℝ => Real.exp (-u) * |(-1 : ℝ) ^ n * laguerre n (2 * u)|) =
        fun u : ℝ => |radialFock n u| := by
      funext u; unfold radialFock
      rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_pos (Real.exp_pos (-u))]
    rw [heq]
    exact (radialFock_integrable n).norm
  exact twoLevel_highOrder_sharp_f19 hn hs hL_meas hL_int
    (laguerre_diagonal_ratio_le_19_20 (by omega))

#print axioms twoLevelWigner_integrableOn
#print axioms diagonal_ratio_le_19_20
#print axioms B_n_bounds
#print axioms twoLevel_highOrder_sharp_f19
#print axioms laguerre_diagonal_ratio_le_19_20
#print axioms twoLevel_laguerre_sharp_f19

end F19
