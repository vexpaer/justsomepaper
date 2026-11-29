import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Tactic

/-!
# Core Analytic Bounds for High-Order Two-Level Vacuum–Fock Superpositions

This module proves the five elementary building blocks of the degree-independent
sharp F19 proof for `c₀|0⟩ + c_n|n⟩`:

1. **Bessel angular lower bound** (`angular_husimi_bessel_lb`):
   `(2π)⁻¹ ∫_{0}^{2π} √(1 + 2t cos φ + t²) dφ ≥ 1 + t² / 4` for all `t ∈ [0, 1]`.
2. **Triangle angular upper bound** (`angular_wigner_triangle_ub`):
   `(2π)⁻¹ ∫_{0}^{2π} |c + d cos φ| dφ ≤ |c| + (2/π) max(0, d - |c|)` for all `c : ℝ`, `d ≥ 0`.
3. **FTC truncated Gamma tail bound** (`ftc_gamma_tail_bound`):
   `∫_{0}^{u₁} u^{n/2} e^{-u} du ≤ (2 u₁ / (n - 2 u₁)) u₁^{n/2} e^{-u₁}` for `0 < u₁ < n/2`.
4. **Incomplete Gamma 6-term series lower bound** (`incomplete_gamma_series6_lb`):
   `∫_{0}^{u₀} u^n e^{-u} du ≥ u₀^{n+1} e^{-u₀} ∑_{j=0}^{5} u₀^j / ∏_{i=0}^{j} (n + 1 + i)`.
5. **Elementary Stirling bounds** (`factorial_stirling_lower`, `factorial_stirling_upper`):
   `2 √n (n/e)^n ≤ n! ≤ 3 √n (n/e)^n` for all `n ≥ 1`.
-/

noncomputable section

open MeasureTheory Set Real

namespace F19

/-! ### Part 1: Bessel Angular Lower Bound -/

/-- Binomial coefficients `a_k = C(1/2, k)` defined recursively. -/
def halfBinom : ℕ → ℝ
  | 0 => 1
  | k + 1 => halfBinom k * ((1 / 2 : ℝ) - k) / (k + 1 : ℝ)

lemma halfBinom_zero : halfBinom 0 = 1 := rfl

lemma halfBinom_one : halfBinom 1 = 1 / 2 := by
  change halfBinom 0 * ((1 / 2 : ℝ) - (0 : ℕ)) / ((0 : ℕ) + 1 : ℝ) = 1 / 2
  rw [halfBinom_zero]; norm_num

lemma halfBinom_abs_le_one : ∀ k : ℕ, |halfBinom k| ≤ 1
  | 0 => by rw [halfBinom_zero]; norm_num
  | k + 1 => by
    change |halfBinom k * ((1 / 2 : ℝ) - k) / ((k : ℝ) + 1)| ≤ 1
    have hk := halfBinom_abs_le_one k
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [abs_div, abs_mul, abs_of_pos hpos, div_le_one hpos]
    have h1 : |(1 / 2 : ℝ) - k| ≤ (k : ℝ) + 1 := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    calc |halfBinom k| * |(1 / 2 : ℝ) - k|
        ≤ 1 * ((k : ℝ) + 1) := mul_le_mul hk h1 (abs_nonneg _) zero_le_one
      _ = (k : ℝ) + 1 := one_mul _

/-- Complex square-root series `g(z) = ∑_{k=0}^∞ C(1/2, k) z^k` for `‖z‖ < 1`. -/
def sqrtSeries (z : ℂ) : ℂ :=
  ∑' k : ℕ, (halfBinom k : ℂ) * z ^ k

lemma sqrtSeries_summable {z : ℂ} (hz : ‖z‖ < 1) :
    Summable (fun k : ℕ => (halfBinom k : ℂ) * z ^ k) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz)
  intro k
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
  calc |halfBinom k| * ‖z‖ ^ k
      ≤ 1 * ‖z‖ ^ k := mul_le_mul_of_nonneg_right (halfBinom_abs_le_one k) (by positivity)
    _ = ‖z‖ ^ k := one_mul _

/-- Helper: `∑_{k=0}^∞ k * r^k` converges for `0 ≤ r < 1`. -/
lemma summable_nat_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun k : ℕ => (k : ℝ) * r ^ k) := by
  set q := (1 + r) / 2 with hq
  have hq0 : 0 < q := by linarith
  have hq1 : q < 1 := by linarith
  have hrq : r < q := by linarith
  have h_ev : ∀ᶠ k : ℕ in Filter.atTop, (k : ℝ) * r ^ k ≤ q ^ k := by
    by_cases hr_zero : r = 0
    · filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      rw [hr_zero, zero_pow (by omega), mul_zero]
      positivity
    · have htend : Filter.Tendsto (fun k : ℕ => (k : ℝ) * (r / q) ^ k) Filter.atTop (nhds 0) :=
        tendsto_self_mul_const_pow_of_lt_one (by positivity) ((div_lt_one hq0).mpr hrq)
      filter_upwards [htend.eventually (gt_mem_nhds zero_lt_one)] with k hk
      have h1 : (k : ℝ) * (r / q) ^ k ≤ 1 := le_of_lt hk
      rw [div_pow] at h1
      have hqp : 0 < q ^ k := pow_pos hq0 k
      calc (k : ℝ) * r ^ k
          = ((k : ℝ) * (r ^ k / q ^ k)) * q ^ k := by field_simp
        _ ≤ 1 * q ^ k := mul_le_mul_of_nonneg_right h1 (le_of_lt hqp)
        _ = q ^ k := one_mul _
  refine Summable.of_norm_bounded_eventually (summable_geometric_of_lt_one (le_of_lt hq0) hq1) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [h_ev] with k hk
  rw [Real.norm_of_nonneg (by positivity)]
  exact hk

/-- For `z : ℂ` with `‖z‖ < 1`, `(sqrtSeries z) ^ 2 = 1 + z`.
    Proved by differentiating `t ↦ (sqrtSeries (t * z))^2 / (1 + t * z)` on `[0, 1]`. -/
lemma sqrtSeries_sq {z : ℂ} (hz : ‖z‖ < 1) : (sqrtSeries z) ^ 2 = 1 + z := by
  have hrad : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(t : ℂ) * z‖ ≤ ‖z‖ := by
    intro t ht
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
  have hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 : ℂ) + (t : ℂ) * z ≠ 0 := by
    intro t ht h0
    have h1 : ‖(t : ℂ) * z‖ = 1 := by
      have : (t : ℂ) * z = -1 := eq_neg_of_add_eq_zero_right h0
      rw [this, norm_neg, norm_one]
    linarith [hrad t ht]
  let g : ℝ → ℂ := fun t => sqrtSeries ((t : ℂ) * z)
  let g' : ℝ → ℂ := fun t => ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) * (halfBinom (k + 1) : ℂ) * z * ((t : ℂ) * z) ^ k
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := by
    intro t ht
    set r0 : ℝ := (1 + ‖z‖) / 2 with hr0_def
    have hr0_lt : r0 < 1 := by linarith
    have hr0_pos : 0 < r0 := by linarith [norm_nonneg z]
    set δ : ℝ := (1 - ‖z‖) / 2 with hδ_def
    have hδ : 0 < δ := by linarith
    have hball : ∀ s : ℝ, |s| ≤ 1 + δ → ‖(s : ℂ) * z‖ ≤ r0 := by
      intro s hs
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h1 : (1 + δ) * ‖z‖ ≤ r0 := by
        have : r0 - (1 + δ) * ‖z‖ = (1 - ‖z‖) ^ 2 / 2 := by
          simp only [r0, δ]; ring
        nlinarith [sq_nonneg (1 - ‖z‖)]
      calc |s| * ‖z‖ ≤ (1 + δ) * ‖z‖ := mul_le_mul_of_nonneg_right hs (norm_nonneg z)
        _ ≤ r0 := h1
    let u : ℕ → ℝ := fun k => (k : ℝ) * ‖z‖ * r0 ^ (k - 1)
    have hu : Summable u := by
      have hs := summable_nat_mul_pow (le_of_lt hr0_pos) hr0_lt
      have hshift : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * r0 ^ k) := by
        have h1 : Summable (fun k : ℕ => (k : ℝ) * r0 ^ k + r0 ^ k) :=
          hs.add (summable_geometric_of_lt_one (le_of_lt hr0_pos) hr0_lt)
        refine h1.congr (fun k => by push_cast; ring)
      rw [← summable_nat_add_iff 1]
      simpa [u, mul_assoc, mul_left_comm] using hshift.mul_left ‖z‖
    have hterm_deriv : ∀ k : ℕ, ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun x : ℝ => (halfBinom k : ℂ) * ((x : ℂ) * z) ^ k)
          ((k : ℂ) * (halfBinom k : ℂ) * z * ((s : ℂ) * z) ^ (k - 1)) s := by
      intro k s _
      cases k with
      | zero => simp [hasDerivAt_const]
      | succ k =>
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ) * z) z s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const z
        have h2 := h1.pow (k + 1)
        have h3 := h2.const_mul (halfBinom (k + 1) : ℂ)
        simp only [Nat.add_sub_cancel, Pi.pow_apply] at h3 ⊢
        have heq : (halfBinom (k + 1) : ℂ) * ((((k + 1 : ℕ) : ℂ) * ((s : ℂ) * z) ^ k) * z) =
            ((k + 1 : ℕ) : ℂ) * (halfBinom (k + 1) : ℂ) * z * ((s : ℂ) * z) ^ k := by ring
        rwa [heq] at h3
    have hbound : ∀ k : ℕ, ∀ s ∈ Metric.ball t δ,
        ‖(k : ℂ) * (halfBinom k : ℂ) * z * ((s : ℂ) * z) ^ (k - 1)‖ ≤ u k := by
      intro k s hs
      have hs_abs : |s| ≤ 1 + δ := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have h1 : s - t ≤ δ := le_of_lt (abs_lt.mp hs).2
        have h2 : -δ ≤ s - t := le_of_lt (abs_lt.mp hs).1
        rw [abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hsz : ‖(s : ℂ) * z‖ ≤ r0 := hball s hs_abs
      have hsz' : |s| * ‖z‖ ≤ r0 := by
        simpa [norm_mul, Complex.norm_real, Real.norm_eq_abs] using hsz
      simp only [u, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      calc (k : ℝ) * |halfBinom k| * ‖z‖ * (|s| * ‖z‖) ^ (k - 1)
          ≤ (k : ℝ) * 1 * ‖z‖ * r0 ^ (k - 1) := by
            gcongr
            exact halfBinom_abs_le_one k
        _ = (k : ℝ) * ‖z‖ * r0 ^ (k - 1) := by ring
    have hsum0 : Summable (fun k : ℕ => (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k) :=
      sqrtSeries_summable (lt_of_le_of_lt (hrad t ht) hz)
    have hd := hasDerivAt_tsum_of_isPreconnected
      (g := fun k (x : ℝ) => (halfBinom k : ℂ) * ((x : ℂ) * z) ^ k)
      (g' := fun k (x : ℝ) => (k : ℂ) * (halfBinom k : ℂ) * z * ((x : ℂ) * z) ^ (k - 1))
      (t := Metric.ball t δ) hu Metric.isOpen_ball (convex_ball t δ).isPreconnected
      hterm_deriv hbound (Metric.mem_ball_self hδ) hsum0 (Metric.mem_ball_self hδ)
    have hshift_eq : (∑' k : ℕ, (k : ℂ) * (halfBinom k : ℂ) * z * ((t : ℂ) * z) ^ (k - 1)) = g' t := by
      have hsum_d : Summable (fun k : ℕ => (k : ℂ) * (halfBinom k : ℂ) * z * ((t : ℂ) * z) ^ (k - 1)) :=
        Summable.of_norm_bounded hu (fun k => hbound k t (Metric.mem_ball_self hδ))
      rw [hsum_d.tsum_eq_zero_add]
      simp [g']
    rwa [hshift_eq] at hd
  have hode : ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 + (t : ℂ) * z) * g' t = (1 / 2 : ℂ) * z * g t := by
    intro t ht
    have htz : ‖(t : ℂ) * z‖ < 1 := lt_of_le_of_lt (hrad t ht) hz
    have hsum_g : Summable (fun k : ℕ => (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k) :=
      sqrtSeries_summable htz
    have hsum_kg : Summable (fun k : ℕ => (k : ℂ) * (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k) := by
      apply Summable.of_norm_bounded (summable_nat_mul_pow (norm_nonneg _) htz)
      intro k
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      calc (k : ℝ) * |halfBinom k| * ‖(t : ℂ) * z‖ ^ k
          ≤ (k : ℝ) * 1 * ‖(t : ℂ) * z‖ ^ k := by gcongr; exact halfBinom_abs_le_one k
        _ = (k : ℝ) * ‖(t : ℂ) * z‖ ^ k := by ring
    have hrec : ∀ k : ℕ, ((k + 1 : ℕ) : ℂ) * (halfBinom (k + 1) : ℂ) =
        ((1 / 2 : ℂ) - (k : ℂ)) * (halfBinom k : ℂ) := by
      intro k
      have hR : ((k : ℝ) + 1) * halfBinom (k + 1) = ((1 / 2 : ℝ) - k) * halfBinom k := by
        change ((k : ℝ) + 1) * (halfBinom k * ((1 / 2 : ℝ) - k) / ((k : ℝ) + 1)) =
          ((1 / 2 : ℝ) - k) * halfBinom k
        have hpos : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      have hC : (((k : ℝ) + 1 : ℝ) : ℂ) * (halfBinom (k + 1) : ℂ) =
          (((1 / 2 : ℝ) - (k : ℝ) : ℝ) : ℂ) * (halfBinom k : ℂ) := by
        exact_mod_cast hR
      simpa using hC
    have hg'_eq : g' t = z * ((1 / 2 : ℂ) * g t - ∑' k : ℕ, (k : ℂ) * (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k) := by
      unfold g' g sqrtSeries
      have h1 : (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * (halfBinom (k + 1) : ℂ) * z * ((t : ℂ) * z) ^ k) =
          fun k : ℕ => z * ((1 / 2 : ℂ) * ((halfBinom k : ℂ) * ((t : ℂ) * z) ^ k) -
            (k : ℂ) * (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k) := by
        funext k; rw [hrec k]; ring
      rw [h1, tsum_mul_left, (hsum_g.mul_left (1 / 2 : ℂ)).tsum_sub hsum_kg, tsum_mul_left]
    have htz_g' : (t : ℂ) * z * g' t = z * ∑' k : ℕ, (k : ℂ) * (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k := by
      rw [hsum_kg.tsum_eq_zero_add]
      simp only [Nat.cast_zero, zero_mul, zero_add]
      unfold g'
      rw [← tsum_mul_left, ← tsum_mul_left]
      congr 1; funext k
      rw [pow_succ]; ring
    calc (1 + (t : ℂ) * z) * g' t
        = g' t + (t : ℂ) * z * g' t := by ring
      _ = g' t + z * ∑' k : ℕ, (k : ℂ) * (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k := by rw [htz_g']
      _ = z * ((1 / 2 : ℂ) * g t - ∑' k : ℕ, (k : ℂ) * (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k) +
          z * ∑' k : ℕ, (k : ℂ) * (halfBinom k : ℂ) * ((t : ℂ) * z) ^ k := by rw [hg'_eq]
      _ = (1 / 2 : ℂ) * z * g t := by ring
  let F : ℝ → ℂ := fun t => (g t) ^ 2 / (1 + (t : ℂ) * z)
  have hF_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    have hd1 : HasDerivAt (fun x : ℝ => (g x) ^ 2) (2 * g t * g' t) t := by
      have h := (hg_deriv t ht).mul (hg_deriv t ht)
      have heq : g' t * g t + g t * g' t = 2 * g t * g' t := by ring
      have hfn : g * g = fun x : ℝ => (g x) ^ 2 := by funext x; simp [Pi.mul_apply, sq]
      rw [hfn, heq] at h
      exact h
    have hd2 : HasDerivAt (fun x : ℝ => (1 : ℂ) + (x : ℂ) * z) z t := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).const_add 1
    have hd := hd1.div hd2 (hne t ht)
    have hnum : 2 * g t * g' t * (1 + (t : ℂ) * z) - (g t) ^ 2 * z = 0 := by
      have := hode t ht
      calc 2 * g t * g' t * (1 + (t : ℂ) * z) - (g t) ^ 2 * z
          = 2 * g t * ((1 + (t : ℂ) * z) * g' t) - (g t) ^ 2 * z := by ring
        _ = 2 * g t * ((1 / 2 : ℂ) * z * g t) - (g t) ^ 2 * z := by rw [this]
        _ = 0 := by ring
    rw [hnum, zero_div] at hd
    exact hd
  have hF_const : F 1 = F 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => hF_deriv t (by rwa [Set.uIcc_of_le zero_le_one] at ht))
      intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.mp hftc.symm
  have hF0 : F 0 = 1 := by
    have hg0 : g 0 = 1 := by
      change sqrtSeries ((0 : ℂ) * z) = 1
      rw [zero_mul]
      unfold sqrtSeries
      rw [(sqrtSeries_summable (by simp : ‖(0 : ℂ)‖ < 1)).tsum_eq_zero_add]
      simp [halfBinom_zero]
    simp [F, hg0]
  have hF1 : F 1 = (sqrtSeries z) ^ 2 / (1 + z) := by simp [F, g]
  rw [hF1, hF0] at hF_const
  have h1z : (1 : ℂ) + z ≠ 0 := by simpa using hne 1 ⟨zero_le_one, le_rfl⟩
  exact (div_eq_one_iff_eq h1z).mp hF_const

/-- Orthogonality: `∫_{0}^{2π} exp(i * m * φ) dφ = 0` for `m : ℤ`, `m ≠ 0`. -/
private lemma integral_cexp_int_mul_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) = 0 := by
  have hne : Complex.I * (m : ℂ) ≠ 0 := by
    simp [Complex.I_ne_zero, hm]
  have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ)) / (Complex.I * (m : ℂ)))
        (Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) φ := by
    intro φ _
    have h1 : HasDerivAt (fun x : ℝ => Complex.I * (m : ℂ) * (x : ℂ)) (Complex.I * (m : ℂ)) φ := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (Complex.I * (m : ℂ))
    have h2 := h1.cexp.div_const (Complex.I * (m : ℂ))
    have heq : Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * (Complex.I * (m : ℂ)) / (Complex.I * (m : ℂ)) =
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := mul_div_cancel_right₀ _ hne
    rwa [heq] at h2
  have hint : IntervalIntegrable (fun x : ℝ => Complex.exp (Complex.I * (m : ℂ) * (x : ℂ))) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hper : Complex.exp (Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have : Complex.I * (m : ℂ) * ((2 * Real.pi : ℝ) : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_int_mul_two_pi_mul_I]
  rw [hper]
  simp

/-- **Lemma 1 (Bessel Angular Lower Bound)**:
    For every `t ∈ [0, 1]`,
    `(2π)⁻¹ ∫_{0}^{2π} √(1 + 2 t cos φ + t²) dφ ≥ 1 + t² / 4`. -/
theorem angular_husimi_bessel_lb {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t ^ 2 / 4 ≤
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (1 + 2 * t * Real.cos φ + t ^ 2) := by
  have hstrict : ∀ s : ℝ, 0 ≤ s → s < 1 →
      1 + s ^ 2 / 4 ≤
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
          Real.sqrt (1 + 2 * s * Real.cos φ + s ^ 2) := by
    intro s hs0 hs1
    let e : ℝ → ℂ := fun φ => Complex.exp (Complex.I * (φ : ℂ))
    let g : ℝ → ℂ := fun φ => sqrtSeries ((s : ℂ) * e φ)
    let p : ℝ → ℂ := fun φ => 1 + ((s / 2 : ℝ) : ℂ) * e φ
    have he_re : ∀ φ : ℝ, (e φ).re = Real.cos φ := fun φ => by
      simp only [e, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    have he_im : ∀ φ : ℝ, (e φ).im = Real.sin φ := fun φ => by
      simp only [e, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    have hnorm_e : ∀ φ : ℝ, ‖e φ‖ = 1 := fun φ => by
      simp [e, Complex.norm_exp_I_mul_ofReal]
    have hnorm_se : ∀ φ : ℝ, ‖(s : ℂ) * e φ‖ = s := fun φ => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, hnorm_e, mul_one]
    have hg_sq_norm : ∀ φ : ℝ, ‖g φ‖ ^ 2 = Real.sqrt (1 + 2 * s * Real.cos φ + s ^ 2) := by
      intro φ
      have hsq : (g φ) ^ 2 = 1 + (s : ℂ) * e φ :=
        sqrtSeries_sq (by rw [hnorm_se]; exact hs1)
      rw [← norm_pow, hsq]
      have hre : ((1 : ℂ) + (s : ℂ) * e φ).re = 1 + s * Real.cos φ := by
        simp [he_re]
      have him : ((1 : ℂ) + (s : ℂ) * e φ).im = s * Real.sin φ := by
        simp [he_im]
      rw [Complex.norm_def, Complex.normSq_apply, hre, him]
      congr 1
      have hcs := Real.cos_sq_add_sin_sq φ
      nlinarith [sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]
    have hpt : ∀ φ : ℝ,
        2 * (g φ * starRingEnd ℂ (p φ)).re - ‖p φ‖ ^ 2 ≤ ‖g φ‖ ^ 2 := by
      intro φ
      have h0 : 0 ≤ ‖g φ - p φ‖ ^ 2 := sq_nonneg _
      have hexp : ‖g φ - p φ‖ ^ 2 = ‖g φ‖ ^ 2 + ‖p φ‖ ^ 2 - 2 * (g φ * starRingEnd ℂ (p φ)).re := by
        rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub]
      linarith
    have hg_cont : Continuous g := by
      refine continuous_tsum (fun k => by fun_prop) (summable_geometric_of_lt_one hs0 hs1) ?_
      intro k φ
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hnorm_se]
      calc |halfBinom k| * s ^ k ≤ 1 * s ^ k := mul_le_mul_of_nonneg_right (halfBinom_abs_le_one k) (by positivity)
        _ = s ^ k := one_mul _
    have hp_cont : Continuous p := by fun_prop
    have hterm_int : ∀ m : ℤ,
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) =
        ∑' k : ℕ, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by
      intro m
      have h1 : (fun φ => g φ * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) =
          fun φ => ∑' k : ℕ, ((halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))) := by
        funext φ; unfold g sqrtSeries; rw [tsum_mul_right]
      rw [h1]
      rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      simp_rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      apply MeasureTheory.integral_tsum
      · intro k; exact (by fun_prop : Continuous _).aestronglyMeasurable
      · have hbound_k : ∀ k : ℕ, ∫⁻ φ in Ioc (0 : ℝ) (2 * Real.pi),
            ‖(halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ₑ ≤
            ENNReal.ofReal (2 * Real.pi * s ^ k) := by
          intro k
          have hpt_k : ∀ φ : ℝ,
              ‖(halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ ≤ s ^ k := by
            intro φ
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hnorm_se]
            have hce : ‖Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ = 1 := by
              have : Complex.I * (m : ℂ) * (φ : ℂ) = (((m : ℝ) * φ : ℝ) : ℂ) * Complex.I := by push_cast; ring
              rw [this, Complex.norm_exp_ofReal_mul_I]
            rw [hce, mul_one]
            calc |halfBinom k| * s ^ k ≤ 1 * s ^ k := mul_le_mul_of_nonneg_right (halfBinom_abs_le_one k) (by positivity)
              _ = s ^ k := one_mul _
          calc ∫⁻ φ in Ioc (0 : ℝ) (2 * Real.pi),
                ‖(halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ₑ
              ≤ ∫⁻ _ in Ioc (0 : ℝ) (2 * Real.pi), ENNReal.ofReal (s ^ k) := by
                apply lintegral_mono; intro φ
                dsimp only
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal (hpt_k φ)
            _ = ENNReal.ofReal (s ^ k) * volume (Ioc (0 : ℝ) (2 * Real.pi)) := by
                rw [setLIntegral_const]
            _ = ENNReal.ofReal (2 * Real.pi * s ^ k) := by
                rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by positivity), mul_comm]
        exact ne_of_lt (calc ∑' k : ℕ, ∫⁻ φ in Ioc (0 : ℝ) (2 * Real.pi),
              ‖(halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))‖ₑ
            ≤ ∑' k : ℕ, ENNReal.ofReal (2 * Real.pi * s ^ k) := ENNReal.tsum_le_tsum hbound_k
          _ < ⊤ := by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
              ((summable_geometric_of_lt_one hs0 hs1).mul_left (2 * Real.pi))]
            exact ENNReal.ofReal_lt_top)
    have hint_g0 : ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ = (2 * Real.pi : ℂ) := by
      have h0 := hterm_int 0
      simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at h0
      rw [h0, tsum_eq_single 0]
      · simp [halfBinom_zero, intervalIntegral.integral_const, Complex.real_smul]
      · intro k hk
        have hsimp : (fun φ : ℝ => (halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k) =
            fun φ : ℝ => ((halfBinom k : ℂ) * (s : ℂ) ^ k) * Complex.exp (Complex.I * ((k : ℤ) : ℂ) * (φ : ℂ)) := by
          funext φ; simp only [e, mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
        rw [hsimp, intervalIntegral.integral_const_mul, integral_cexp_int_mul_zero (Int.natCast_ne_zero.mpr hk), mul_zero]
    have hint_g1 : ∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * starRingEnd ℂ (e φ) = (Real.pi * s : ℂ) := by
      have hconj : ∀ φ : ℝ, starRingEnd ℂ (e φ) = Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ)) := by
        intro φ
        simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
        congr 1; push_cast; ring
      simp_rw [hconj]
      rw [hterm_int (-1), tsum_eq_single 1]
      · have hsimp : (fun φ : ℝ => (halfBinom 1 : ℂ) * ((s : ℂ) * e φ) ^ 1 * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ))) =
            fun _ : ℝ => ((s / 2 : ℝ) : ℂ) := by
          funext φ
          rw [pow_one, halfBinom_one]
          have hmul : e φ * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ)) = 1 := by
            simp only [e, ← Complex.exp_add]
            convert Complex.exp_zero using 2; push_cast; ring
          calc ((1 / 2 : ℝ) : ℂ) * ((s : ℂ) * e φ) * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ))
              = ((1 / 2 : ℝ) : ℂ) * (s : ℂ) * (e φ * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ))) := by ring
            _ = ((s / 2 : ℝ) : ℂ) := by rw [hmul, mul_one]; push_cast; ring
        rw [hsimp, intervalIntegral.integral_const, Complex.real_smul, sub_zero]
        push_cast; ring
      · intro k hk
        have hsimp : (fun φ : ℝ => (halfBinom k : ℂ) * ((s : ℂ) * e φ) ^ k * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ))) =
            fun φ : ℝ => ((halfBinom k : ℂ) * (s : ℂ) ^ k) * Complex.exp (Complex.I * (((k : ℤ) - 1 : ℤ) : ℂ) * (φ : ℂ)) := by
          funext φ
          simp only [e, mul_pow, ← Complex.exp_nat_mul]
          have hadd : Complex.exp ((k : ℂ) * (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ)) =
              Complex.exp (Complex.I * (((k : ℤ) - 1 : ℤ) : ℂ) * (φ : ℂ)) := by
            rw [← Complex.exp_add]; congr 1; push_cast; ring
          calc (halfBinom k : ℂ) * ((s : ℂ) ^ k * Complex.exp ((k : ℂ) * (Complex.I * (φ : ℂ)))) *
                Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ))
              = ((halfBinom k : ℂ) * (s : ℂ) ^ k) *
                (Complex.exp ((k : ℂ) * (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * (φ : ℂ))) := by ring
            _ = _ := by rw [hadd]
        rw [hsimp, intervalIntegral.integral_const_mul,
            integral_cexp_int_mul_zero (sub_ne_zero.mpr (by exact_mod_cast hk)), mul_zero]
    have hint_cross : ∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ * starRingEnd ℂ (p φ)).re =
        2 * Real.pi * (1 + s ^ 2 / 4) := by
      have hre_int : ∫ φ in (0 : ℝ)..(2 * Real.pi), (g φ * starRingEnd ℂ (p φ)).re =
          (∫ φ in (0 : ℝ)..(2 * Real.pi), g φ * starRingEnd ℂ (p φ)).re :=
        Complex.reCLM.intervalIntegral_comp_comm
          ((hg_cont.mul (Complex.continuous_conj.comp hp_cont)).intervalIntegrable _ _)
      rw [hre_int]
      have hsplit : (fun φ => g φ * starRingEnd ℂ (p φ)) =
          fun φ => g φ + ((s / 2 : ℝ) : ℂ) * (g φ * starRingEnd ℂ (e φ)) := by
        funext φ; simp only [p, map_add, map_one, map_mul, Complex.conj_ofReal]; ring
      rw [hsplit, intervalIntegral.integral_add (hg_cont.intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const_mul, hint_g0, hint_g1]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat]
      ring
    have hint_p : ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖p φ‖ ^ 2 = 2 * Real.pi * (1 + s ^ 2 / 4) := by
      have hp_sq : ∀ φ : ℝ, ‖p φ‖ ^ 2 = (1 + s ^ 2 / 4) + s * Real.cos φ := by
        intro φ
        have hre : (p φ).re = 1 + (s / 2) * Real.cos φ := by simp [p, he_re]
        have him : (p φ).im = (s / 2) * Real.sin φ := by simp [p, he_im]
        rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
        have hcs := Real.cos_sq_add_sin_sq φ
        nlinarith [sq_nonneg (Real.cos φ), sq_nonneg (Real.sin φ)]
      simp_rw [hp_sq]
      rw [intervalIntegral.integral_add intervalIntegrable_const
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul, integral_cos]
      simp
    have hpi : 0 < 2 * Real.pi := by positivity
    have hmono : ∫ φ in (0 : ℝ)..(2 * Real.pi), (2 * (g φ * starRingEnd ℂ (p φ)).re - ‖p φ‖ ^ 2) ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi), ‖g φ‖ ^ 2 := by
      apply intervalIntegral.integral_mono_on (le_of_lt hpi)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro φ _; exact hpt φ
    rw [intervalIntegral.integral_sub
          ((by fun_prop : Continuous _).intervalIntegrable _ _)
          ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, hint_cross, hint_p] at hmono
    simp_rw [hg_sq_norm] at hmono
    rw [inv_mul_eq_div, le_div_iff₀ hpi]
    linarith
  by_cases hlt : t < 1
  · exact hstrict t ht0 hlt
  · have ht_eq : t = 1 := le_antisymm ht1 (not_lt.mp hlt)
    rw [ht_eq]
    have hcont : Continuous (fun s : ℝ => (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (1 + 2 * s * Real.cos φ + s ^ 2)) := by
      apply Continuous.mul continuous_const
      apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      fun_prop
    have hs_tend : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hinv
    have htend_rhs := (hcont.tendsto 1).comp hs_tend
    have htend_lhs := ((by fun_prop : Continuous fun s : ℝ => 1 + s ^ 2 / 4).tendsto 1).comp hs_tend
    apply le_of_tendsto_of_tendsto htend_lhs htend_rhs
    refine Filter.Eventually.of_forall fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hinv_lt : ((k : ℝ) + 2)⁻¹ < 1 := by rw [inv_lt_one₀ hk]; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact hstrict _ (by linarith) (by linarith [inv_pos.mpr hk])

/-- Helper function `ψ(x) = x²/4` for `x ≤ 1`, `x - 1 + 1/(4x)` for `x > 1`. -/
def psiFun (x : ℝ) : ℝ :=
  if x ≤ 1 then x ^ 2 / 4 else x - 1 + 1 / (4 * x)

/-- Scaled Bessel lower bound for arbitrary `s > 0` and `x ≥ 0`:
    `(2π)⁻¹ ∫_{0}^{2π} √(s² + 2sx cos φ + x²) dφ ≥ s * (1 + ψ(x / s))`. -/
theorem angular_husimi_psi_lb {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    s * (1 + psiFun (x / s)) ≤
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (s ^ 2 + 2 * s * x * Real.cos φ + x ^ 2) := by
  by_cases hxs : x ≤ s
  · have ht0 : 0 ≤ x / s := div_nonneg hx (le_of_lt hs)
    have ht1 : x / s ≤ 1 := (div_le_one hs).mpr hxs
    have hpsi : psiFun (x / s) = (x / s) ^ 2 / 4 := if_pos ht1
    rw [hpsi]
    have hscale : ∀ φ : ℝ,
        Real.sqrt (s ^ 2 + 2 * s * x * Real.cos φ + x ^ 2) =
        s * Real.sqrt (1 + 2 * (x / s) * Real.cos φ + (x / s) ^ 2) := by
      intro φ
      have harg : s ^ 2 + 2 * s * x * Real.cos φ + x ^ 2 =
          s ^ 2 * (1 + 2 * (x / s) * Real.cos φ + (x / s) ^ 2) := by field_simp
      rw [harg, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq (le_of_lt hs)]
    simp_rw [hscale]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ s, mul_assoc]
    exact mul_le_mul_of_nonneg_left (angular_husimi_bessel_lb ht0 ht1) (le_of_lt hs)
  · have hlt : s < x := not_le.mp hxs
    have hx_pos : 0 < x := lt_trans hs hlt
    have ht1 : ¬ (x / s ≤ 1) := not_le.mpr ((one_lt_div hs).mpr hlt)
    have hpsi : psiFun (x / s) = x / s - 1 + 1 / (4 * (x / s)) := if_neg ht1
    rw [hpsi]
    have hu0 : 0 ≤ s / x := div_nonneg (le_of_lt hs) (le_of_lt hx_pos)
    have hu1 : s / x ≤ 1 := (div_le_one hx_pos).mpr (le_of_lt hlt)
    have hscale : ∀ φ : ℝ,
        Real.sqrt (s ^ 2 + 2 * s * x * Real.cos φ + x ^ 2) =
        x * Real.sqrt (1 + 2 * (s / x) * Real.cos φ + (s / x) ^ 2) := by
      intro φ
      have harg : s ^ 2 + 2 * s * x * Real.cos φ + x ^ 2 =
          x ^ 2 * (1 + 2 * (s / x) * Real.cos φ + (s / x) ^ 2) := by field_simp; ring
      rw [harg, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq (le_of_lt hx_pos)]
    simp_rw [hscale]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * Real.pi)⁻¹ x, mul_assoc]
    have h1 := mul_le_mul_of_nonneg_left (angular_husimi_bessel_lb hu0 hu1) (le_of_lt hx_pos)
    have heq : s * (1 + (x / s - 1 + 1 / (4 * (x / s)))) = x * (1 + (s / x) ^ 2 / 4) := by
      field_simp; ring
    rwa [heq]

/-! ### Part 2: Triangle Angular Upper Bound for Wigner Integrals -/

/-- Exact integral `∫_{0}^{2π} |cos φ| dφ = 4`. -/
lemma integral_abs_cos_two_pi : ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos φ| = 4 := by
  have hc : Continuous (fun φ : ℝ => |Real.cos φ|) := by fun_prop
  have h1 : ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.cos φ| = 1 := by
    have hcongr : ∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.cos φ| = ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ := by
      apply intervalIntegral.integral_congr; intro φ hφ
      rw [Set.uIcc_of_le (by positivity)] at hφ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
    rw [hcongr, integral_cos, Real.sin_pi_div_two, Real.sin_zero, sub_zero]
  have h2 : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos φ| = 2 := by
    have hcongr : ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos φ| =
        ∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos φ := by
      apply intervalIntegral.integral_congr; intro φ hφ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hle : Real.cos φ ≤ 0 := by
        have hshift : Real.cos φ = -Real.cos (φ - Real.pi) := by
          rw [Real.cos_sub_pi, neg_neg]
        rw [hshift]
        have hnonneg : 0 ≤ Real.cos (φ - Real.pi) :=
          Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
        linarith
      exact abs_of_nonpos hle
    rw [hcongr, intervalIntegral.integral_neg, integral_cos]
    have hs1 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [hs1, Real.sin_pi_div_two]; norm_num
  have h3 : ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos φ| = 1 := by
    have hcongr : ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos φ| =
        ∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos φ := by
      apply intervalIntegral.integral_congr; intro φ hφ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hφ
      have hshift : Real.cos φ = Real.cos (φ - 2 * Real.pi) := by
        rw [show φ - 2 * Real.pi = -(2 * Real.pi - φ) by ring, Real.cos_neg, Real.cos_two_pi_sub]
      dsimp only
      rw [hshift]
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2, Real.pi_pos]⟩)
    rw [hcongr, integral_cos]
    have hs1 : Real.sin (3 * Real.pi / 2) = -1 := by
      have : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [Real.sin_two_pi, hs1]; norm_num
  have hsplit1 : (∫ φ in (0 : ℝ)..(Real.pi / 2), |Real.cos φ|) +
      (∫ φ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos φ|) =
      ∫ φ in (0 : ℝ)..(3 * Real.pi / 2), |Real.cos φ| :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  have hsplit2 : (∫ φ in (0 : ℝ)..(3 * Real.pi / 2), |Real.cos φ|) +
      (∫ φ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos φ|) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), |Real.cos φ| :=
    intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  linarith

/-- **Lemma 2 (Triangle Angular Upper Bound)**:
    For all `c : ℝ` and `d ≥ 0`,
    `(2π)⁻¹ ∫_{0}^{2π} |c + d cos φ| dφ ≤ |c| + (2/π) max(0, d - |c|)`. -/
theorem angular_wigner_triangle_ub (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), |c + d * Real.cos φ| ≤
      |c| + (2 / Real.pi) * max 0 (d - |c|) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  by_cases hle : d ≤ |c|
  · rw [max_eq_left (by linarith : d - |c| ≤ 0), mul_zero, add_zero]
    have hsign : ∫ φ in (0 : ℝ)..(2 * Real.pi), |c + d * Real.cos φ| = 2 * Real.pi * |c| := by
      by_cases hc : 0 ≤ c
      · have hcongr : ∀ φ : ℝ, |c + d * Real.cos φ| = c + d * Real.cos φ := fun φ => by
          apply abs_of_nonneg
          have h1 : -1 ≤ Real.cos φ := Real.neg_one_le_cos φ
          rw [abs_of_nonneg hc] at hle
          nlinarith
        simp_rw [hcongr]
        rw [intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
            sub_self, mul_zero, add_zero, abs_of_nonneg hc]
      · have hc' : c < 0 := not_le.mp hc
        have hcongr : ∀ φ : ℝ, |c + d * Real.cos φ| = -(c + d * Real.cos φ) := fun φ => by
          apply abs_of_nonpos
          have h1 : Real.cos φ ≤ 1 := Real.cos_le_one φ
          rw [abs_of_neg hc'] at hle
          nlinarith
        simp_rw [hcongr]
        rw [intervalIntegral.integral_neg,
            intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous _).intervalIntegrable _ _),
            intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
            sub_self, mul_zero, add_zero, abs_of_neg hc']
        ring
    rw [hsign, inv_mul_cancel_left₀ (ne_of_gt hpi)]
  · have hlt : |c| < d := not_le.mp hle
    have hd_pos : 0 < d := lt_of_le_of_lt (abs_nonneg c) hlt
    rw [max_eq_right (by linarith : 0 ≤ d - |c|)]
    set t := |c| / d
    have ht1 : t ≤ 1 := le_of_lt ((div_lt_one hd_pos).mpr hlt)
    have hpt : ∀ φ : ℝ, |c + d * Real.cos φ| ≤
        (1 - t) * d * |Real.cos φ| + |c| + (if 0 ≤ c then |c| else -|c|) * Real.cos φ := by
      intro φ
      by_cases hc : 0 ≤ c
      · rw [if_pos hc]
        have heq : c + d * Real.cos φ = (1 - t) * (d * Real.cos φ) + (|c| + |c| * Real.cos φ) := by
          simp only [t, abs_of_nonneg hc]; field_simp; ring
        rw [heq]
        calc |(1 - t) * (d * Real.cos φ) + (|c| + |c| * Real.cos φ)|
            ≤ |(1 - t) * (d * Real.cos φ)| + |(|c| + |c| * Real.cos φ)| := abs_add_le _ _
          _ = (1 - t) * d * |Real.cos φ| + (|c| + |c| * Real.cos φ) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg hd,
                  abs_of_nonneg (by nlinarith [Real.neg_one_le_cos φ, abs_nonneg c] : 0 ≤ |c| + |c| * Real.cos φ)]
              ring
          _ = (1 - t) * d * |Real.cos φ| + |c| + |c| * Real.cos φ := by ring
      · rw [if_neg hc]
        have hc' : c < 0 := not_le.mp hc
        have heq : c + d * Real.cos φ = (1 - t) * (d * Real.cos φ) + (-|c| + |c| * Real.cos φ) := by
          simp only [t, abs_of_neg hc']; field_simp; ring
        rw [heq]
        calc |(1 - t) * (d * Real.cos φ) + (-|c| + |c| * Real.cos φ)|
            ≤ |(1 - t) * (d * Real.cos φ)| + |(-|c| + |c| * Real.cos φ)| := abs_add_le _ _
          _ = (1 - t) * d * |Real.cos φ| + (|c| - |c| * Real.cos φ) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - t), abs_of_nonneg hd,
                  abs_of_nonpos (by nlinarith [Real.cos_le_one φ, abs_nonneg c] : -|c| + |c| * Real.cos φ ≤ 0)]
              ring
          _ = (1 - t) * d * |Real.cos φ| + |c| + -|c| * Real.cos φ := by ring
    have hmono : ∫ φ in (0 : ℝ)..(2 * Real.pi), |c + d * Real.cos φ| ≤
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          ((1 - t) * d * |Real.cos φ| + |c| + (if 0 ≤ c then |c| else -|c|) * Real.cos φ) := by
      apply intervalIntegral.integral_mono_on (le_of_lt hpi)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
      intro φ _; exact hpt φ
    have hrhs : ∫ φ in (0 : ℝ)..(2 * Real.pi),
        ((1 - t) * d * |Real.cos φ| + |c| + (if 0 ≤ c then |c| else -|c|) * Real.cos φ) =
        4 * (d - |c|) + 2 * Real.pi * |c| := by
      rw [intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
            ((by fun_prop : Continuous _).intervalIntegrable _ _),
          intervalIntegral.integral_add
            ((by fun_prop : Continuous _).intervalIntegrable _ _)
            intervalIntegrable_const,
          intervalIntegral.integral_const_mul, integral_abs_cos_two_pi,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
          sub_self, mul_zero, add_zero]
      simp only [t]
      field_simp
    rw [hrhs] at hmono
    rw [inv_mul_eq_div, div_le_iff₀ hpi]
    have : (|c| + 2 / Real.pi * (d - |c|)) * (2 * Real.pi) = 4 * (d - |c|) + 2 * Real.pi * |c| := by
      field_simp; ring
    linarith

/-! ### Part 3: FTC Truncated Gamma Tail Bound -/

/-- **Lemma 3 (Two-Line FTC Tail Bound)**:
    For `n ≥ 1` and `0 < u₁ < n / 2`,
    `∫ u in Ioc 0 u₁, u^(n/2) * e^{-u} ≤ (2 u₁ / (n - 2 u₁)) * u₁^(n/2) * e^{-u₁}`. -/
theorem ftc_gamma_tail_bound {n : ℕ} (_hn : 1 ≤ n) {u₁ : ℝ} (hu₁ : 0 < u₁) (hlt : u₁ < (n : ℝ) / 2) :
    ∫ u in Ioc (0 : ℝ) u₁, u ^ ((n : ℝ) / 2) * Real.exp (-u) ≤
      (2 * u₁ / ((n : ℝ) - 2 * u₁)) * u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁) := by
  rw [← intervalIntegral.integral_of_le (le_of_lt hu₁)]
  have hden : 0 < (n : ℝ) - 2 * u₁ := by linarith
  have h_eps : ∀ ε : ℝ, 0 < ε → ε < u₁ →
      ((n : ℝ) / (2 * u₁) - 1) * ∫ u in ε..u₁, u ^ ((n : ℝ) / 2) * Real.exp (-u) ≤
      u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁) := by
    intro ε hε hεu
    have hpt : ∀ u ∈ Set.Icc ε u₁,
        ((n : ℝ) / (2 * u₁) - 1) * (u ^ ((n : ℝ) / 2) * Real.exp (-u)) ≤
        ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) - u ^ ((n : ℝ) / 2)) * Real.exp (-u) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le hε hu.1
      have hrpow : u ^ ((n : ℝ) / 2 - 1) * u = u ^ ((n : ℝ) / 2) := by
        rw [← Real.rpow_add_one (ne_of_gt hu_pos)]; congr 1; ring
      have h1 : (n : ℝ) / (2 * u₁) * u ^ ((n : ℝ) / 2) ≤ (n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) := by
        rw [← hrpow]
        have hle : u / u₁ ≤ 1 := (div_le_one hu₁).mpr hu.2
        have hnonneg : 0 ≤ (n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) := by positivity
        calc (n : ℝ) / (2 * u₁) * (u ^ ((n : ℝ) / 2 - 1) * u)
            = ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1)) * (u / u₁) := by field_simp
          _ ≤ ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1)) * 1 := mul_le_mul_of_nonneg_left hle hnonneg
          _ = (n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) := mul_one _
      have hexp : 0 ≤ Real.exp (-u) := le_of_lt (Real.exp_pos _)
      have hsub : ((n : ℝ) / (2 * u₁) - 1) * u ^ ((n : ℝ) / 2) ≤
          (n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) - u ^ ((n : ℝ) / 2) := by linarith
      calc ((n : ℝ) / (2 * u₁) - 1) * (u ^ ((n : ℝ) / 2) * Real.exp (-u))
          = (((n : ℝ) / (2 * u₁) - 1) * u ^ ((n : ℝ) / 2)) * Real.exp (-u) := by ring
        _ ≤ ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) - u ^ ((n : ℝ) / 2)) * Real.exp (-u) :=
            mul_le_mul_of_nonneg_right hsub hexp
    have hc1 : ContinuousOn (fun u : ℝ => u ^ ((n : ℝ) / 2) * Real.exp (-u)) (Set.Icc ε u₁) := by
      intro u hu; exact ((Real.continuousAt_rpow_const u _ (Or.inl (ne_of_gt (lt_of_lt_of_le hε hu.1)))).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    have hc2 : ContinuousOn (fun u : ℝ => ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) - u ^ ((n : ℝ) / 2)) * Real.exp (-u)) (Set.Icc ε u₁) := by
      intro u hu
      have hne0 : u ≠ 0 := ne_of_gt (lt_of_lt_of_le hε hu.1)
      exact ((((Real.continuousAt_rpow_const u _ (Or.inl hne0)).const_mul _).sub
        (Real.continuousAt_rpow_const u _ (Or.inl hne0))).mul
        (Real.continuous_exp.comp continuous_neg).continuousAt).continuousWithinAt
    have hmono : ∫ u in ε..u₁, ((n : ℝ) / (2 * u₁) - 1) * (u ^ ((n : ℝ) / 2) * Real.exp (-u)) ≤
        ∫ u in ε..u₁, ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) - u ^ ((n : ℝ) / 2)) * Real.exp (-u) := by
      apply intervalIntegral.integral_mono_on (le_of_lt hεu)
        ((hc1.const_mul _).intervalIntegrable_of_Icc (le_of_lt hεu))
        (hc2.intervalIntegrable_of_Icc (le_of_lt hεu))
      exact hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hftc : ∫ u in ε..u₁, ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) - u ^ ((n : ℝ) / 2)) * Real.exp (-u) =
        u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁) - ε ^ ((n : ℝ) / 2) * Real.exp (-ε) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro u hu
        rw [Set.uIcc_of_le (le_of_lt hεu)] at hu
        have hu_pos : 0 < u := lt_of_lt_of_le hε hu.1
        have hd1 : HasDerivAt (fun x : ℝ => x ^ ((n : ℝ) / 2)) ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1)) u :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu_pos))
        have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-u) * (-1)) u :=
          (hasDerivAt_neg u).exp
        have hd := hd1.mul hd2
        have heq : (n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) * Real.exp (-u) +
            u ^ ((n : ℝ) / 2) * (Real.exp (-u) * -1) =
            ((n : ℝ) / 2 * u ^ ((n : ℝ) / 2 - 1) - u ^ ((n : ℝ) / 2)) * Real.exp (-u) := by ring
        rwa [heq] at hd
      · exact hc2.intervalIntegrable_of_Icc (le_of_lt hεu)
    rw [hftc] at hmono
    have hnonneg : 0 ≤ ε ^ ((n : ℝ) / 2) * Real.exp (-ε) := by positivity
    linarith
  have hc0 : Continuous (fun u : ℝ => u ^ ((n : ℝ) / 2) * Real.exp (-u)) := by
    apply Continuous.mul
    · exact Real.continuous_rpow_const (by positivity : (0 : ℝ) ≤ (n : ℝ) / 2)
    · fun_prop
  have hcont_int : Continuous (fun ε : ℝ => ((n : ℝ) / (2 * u₁) - 1) * ∫ u in ε..u₁, u ^ ((n : ℝ) / 2) * Real.exp (-u)) := by
    apply Continuous.mul continuous_const
    have hprim : Continuous (fun ε : ℝ => -(∫ u in u₁..ε, u ^ ((n : ℝ) / 2) * Real.exp (-u))) :=
      (intervalIntegral.continuous_primitive (fun a b => hc0.intervalIntegrable a b) u₁).neg
    exact hprim.congr (fun x => by rw [intervalIntegral.integral_symm, neg_neg])
  have htend : Filter.Tendsto (fun k : ℕ => u₁ / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv] using h1.const_mul u₁
  have hlim : ((n : ℝ) / (2 * u₁) - 1) * ∫ u in (0 : ℝ)..u₁, u ^ ((n : ℝ) / 2) * Real.exp (-u) ≤
      u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁) := by
    apply le_of_tendsto ((hcont_int.tendsto 0).comp htend)
    refine Filter.Eventually.of_forall fun k => ?_
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact h_eps (u₁ / ((k : ℝ) + 2)) (div_pos hu₁ hk) (div_lt_self hu₁ (by linarith [Nat.cast_nonneg (α := ℝ) k]))
  have heq_coef : (n : ℝ) / (2 * u₁) - 1 = ((n : ℝ) - 2 * u₁) / (2 * u₁) := by field_simp
  rw [heq_coef] at hlim
  have h1 : ∫ u in (0 : ℝ)..u₁, u ^ ((n : ℝ) / 2) * Real.exp (-u) ≤
      u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁) / (((n : ℝ) - 2 * u₁) / (2 * u₁)) := by
    rwa [le_div_iff₀' (div_pos hden (by positivity))]
  calc ∫ u in (0 : ℝ)..u₁, u ^ ((n : ℝ) / 2) * Real.exp (-u)
      ≤ u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁) / (((n : ℝ) - 2 * u₁) / (2 * u₁)) := h1
    _ = (2 * u₁ / ((n : ℝ) - 2 * u₁)) * u₁ ^ ((n : ℝ) / 2) * Real.exp (-u₁) := by field_simp

/-! ### Part 4: Incomplete Gamma Iterated Integration-by-Parts Lower Bound -/

/-- One-step integration by parts:
    `∫_{0}^{u} t^m e^{-t} dt = u^{m+1} e^{-u} / (m+1) + (1 / (m+1)) ∫_{0}^{u} t^{m+1} e^{-t} dt`. -/
lemma incomplete_gamma_step (m : ℕ) {u : ℝ} :
    ∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-t) =
      u ^ (m + 1) * Real.exp (-u) / ((m : ℝ) + 1) +
      ((m : ℝ) + 1)⁻¹ * ∫ t in (0 : ℝ)..u, t ^ (m + 1) * Real.exp (-t) := by
  have hm : (m : ℝ) + 1 ≠ 0 := by positivity
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) u,
      HasDerivAt (fun x : ℝ => x ^ (m + 1) * Real.exp (-x) / ((m : ℝ) + 1))
        (t ^ m * Real.exp (-t) - ((m : ℝ) + 1)⁻¹ * (t ^ (m + 1) * Real.exp (-t))) t := by
    intro t _
    have hd1 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
      simpa using hasDerivAt_pow (m + 1) t
    have hd2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
      (hasDerivAt_neg t).exp
    have hd := (hd1.mul hd2).div_const ((m : ℝ) + 1)
    have heq : ((((m + 1 : ℕ) : ℝ) * t ^ m) * Real.exp (-t) + t ^ (m + 1) * (Real.exp (-t) * -1)) / ((m : ℝ) + 1) =
        t ^ m * Real.exp (-t) - ((m : ℝ) + 1)⁻¹ * (t ^ (m + 1) * Real.exp (-t)) := by
      push_cast; field_simp; ring
    rwa [heq] at hd
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)
  rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hftc
  simp only [zero_pow (Nat.succ_ne_zero m), zero_mul, zero_div, sub_zero] at hftc
  linarith

/-- Nonnegativity of `∫_{0}^{u} t^m e^{-t} dt` for `u ≥ 0`. -/
lemma incomplete_gamma_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ ∫ t in (0 : ℝ)..u, t ^ m * Real.exp (-t) := by
  apply intervalIntegral.integral_nonneg hu
  intro t ht; exact mul_nonneg (pow_nonneg ht.1 m) (le_of_lt (Real.exp_pos _))

/-- **Lemma 4 (6-Term Incomplete Gamma Lower Bound)**:
    For all `n : ℕ` and `u ≥ 0`,
    `∫_{0}^{u} t^n e^{-t} dt ≥ u^{n+1} e^{-u} ∑_{j=0}^{5} u^j / ∏_{i=0}^{j} (n + 1 + i)`. -/
theorem incomplete_gamma_series6_lb (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    u ^ (n + 1) * Real.exp (-u) *
      (1 / ((n : ℝ) + 1) +
       u / (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
       u ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) +
       u ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) +
       u ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) +
       u ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) * ((n : ℝ) + 6))) ≤
      ∫ t in (0 : ℝ)..u, t ^ n * Real.exp (-t) := by
  have h0 := incomplete_gamma_step n (u := u)
  have h1 := incomplete_gamma_step (n + 1) (u := u)
  have h2 := incomplete_gamma_step (n + 2) (u := u)
  have h3 := incomplete_gamma_step (n + 3) (u := u)
  have h4 := incomplete_gamma_step (n + 4) (u := u)
  have h5 := incomplete_gamma_step (n + 5) (u := u)
  have hnn := incomplete_gamma_nonneg (n + 6) hu
  have hd1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hd3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
  have hd4 : (0 : ℝ) < (n : ℝ) + 4 := by positivity
  have hd5 : (0 : ℝ) < (n : ℝ) + 5 := by positivity
  have hd6 : (0 : ℝ) < (n : ℝ) + 6 := by positivity
  rw [h0, h1, h2, h3, h4, h5]
  push_cast
  have htail : 0 ≤ ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1 + 1)⁻¹ * (((n : ℝ) + 2 + 1)⁻¹ *
      (((n : ℝ) + 3 + 1)⁻¹ * (((n : ℝ) + 4 + 1)⁻¹ * (((n : ℝ) + 5 + 1)⁻¹ *
        ∫ t in (0 : ℝ)..u, t ^ (n + 6) * Real.exp (-t)))))) := by
    positivity
  have hdiff :
      (u ^ (n + 1) * Real.exp (-u) / ((n : ℝ) + 1) +
      ((n : ℝ) + 1)⁻¹ * (u ^ (n + 1 + 1) * Real.exp (-u) / ((n : ℝ) + 1 + 1) +
      ((n : ℝ) + 1 + 1)⁻¹ * (u ^ (n + 2 + 1) * Real.exp (-u) / ((n : ℝ) + 2 + 1) +
      ((n : ℝ) + 2 + 1)⁻¹ * (u ^ (n + 3 + 1) * Real.exp (-u) / ((n : ℝ) + 3 + 1) +
      ((n : ℝ) + 3 + 1)⁻¹ * (u ^ (n + 4 + 1) * Real.exp (-u) / ((n : ℝ) + 4 + 1) +
      ((n : ℝ) + 4 + 1)⁻¹ * (u ^ (n + 5 + 1) * Real.exp (-u) / ((n : ℝ) + 5 + 1) +
      ((n : ℝ) + 5 + 1)⁻¹ * ∫ t in (0 : ℝ)..u, t ^ (n + 5 + 1) * Real.exp (-t))))))) -
      u ^ (n + 1) * Real.exp (-u) *
        (1 / ((n : ℝ) + 1) +
         u / (((n : ℝ) + 1) * ((n : ℝ) + 2)) +
         u ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3)) +
         u ^ 3 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4)) +
         u ^ 4 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5)) +
         u ^ 5 / (((n : ℝ) + 1) * ((n : ℝ) + 2) * ((n : ℝ) + 3) * ((n : ℝ) + 4) * ((n : ℝ) + 5) * ((n : ℝ) + 6))) =
      ((n : ℝ) + 1)⁻¹ * (((n : ℝ) + 1 + 1)⁻¹ * (((n : ℝ) + 2 + 1)⁻¹ *
        (((n : ℝ) + 3 + 1)⁻¹ * (((n : ℝ) + 4 + 1)⁻¹ * (((n : ℝ) + 5 + 1)⁻¹ *
          ∫ t in (0 : ℝ)..u, t ^ (n + 6) * Real.exp (-t)))))) := by
    have p2 : u ^ (n + 1 + 1) = u ^ (n + 1) * u := by rw [pow_succ]
    have p3 : u ^ (n + 2 + 1) = u ^ (n + 1) * u ^ 2 := by rw [show n + 2 + 1 = (n + 1) + 2 by omega, pow_add]
    have p4 : u ^ (n + 3 + 1) = u ^ (n + 1) * u ^ 3 := by rw [show n + 3 + 1 = (n + 1) + 3 by omega, pow_add]
    have p5 : u ^ (n + 4 + 1) = u ^ (n + 1) * u ^ 4 := by rw [show n + 4 + 1 = (n + 1) + 4 by omega, pow_add]
    have p6 : u ^ (n + 5 + 1) = u ^ (n + 1) * u ^ 5 := by rw [show n + 5 + 1 = (n + 1) + 5 by omega, pow_add]
    have h6 : n + 5 + 1 = n + 6 := by omega
    rw [p2, p3, p4, p5, p6, h6]
    field_simp
    ring
  linarith

/-! ### Part 5: Elementary Stirling Bounds -/

/-- **Lemma 5a (Stirling Lower Bound)**: `2 √n (n/e)^n ≤ n!` for all `n ≥ 1`. -/
theorem factorial_stirling_lower {n : ℕ} (_hn : 1 ≤ n) :
    2 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n ≤ (Nat.factorial n : ℝ) := by
  have h := Stirling.le_factorial_stirling n
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hsqrt : 2 * Real.sqrt n ≤ Real.sqrt (2 * Real.pi * n) := by
    calc 2 * Real.sqrt n
        = Real.sqrt 4 * Real.sqrt n := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (4 * n) := (Real.sqrt_mul (by norm_num) _).symm
      _ ≤ Real.sqrt (2 * Real.pi * n) := Real.sqrt_le_sqrt (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  calc 2 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n
      ≤ Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n :=
        mul_le_mul_of_nonneg_right hsqrt (by positivity)
    _ ≤ (Nat.factorial n : ℝ) := h

/-- **Lemma 5b (Stirling Upper Bound)**: `n! ≤ 3 √n (n/e)^n` for all `n ≥ 1`. -/
theorem factorial_stirling_upper {n : ℕ} (hn : 1 ≤ n) :
    (Nat.factorial n : ℝ) ≤ 3 * Real.sqrt n * ((n : ℝ) / Real.exp 1) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hant : Stirling.stirlingSeq (m + 1) ≤ Stirling.stirlingSeq 1 :=
    Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  rw [Stirling.stirlingSeq_one] at hant
  unfold Stirling.stirlingSeq at hant
  have hden : 0 < Real.sqrt (2 * (m + 1 : ℕ)) * ((m + 1 : ℕ) / Real.exp 1) ^ (m + 1) := by
    positivity
  rw [div_le_iff₀ hden] at hant
  have he : Real.exp 1 < 3 := by
    have := Real.exp_one_lt_d9
    linarith
  have hsqrt2 : Real.sqrt (2 * ((m + 1 : ℕ) : ℝ)) = Real.sqrt 2 * Real.sqrt (m + 1 : ℕ) :=
    Real.sqrt_mul (by norm_num) _
  rw [hsqrt2] at hant
  have hsimp : Real.exp 1 / Real.sqrt 2 * (Real.sqrt 2 * Real.sqrt (m + 1 : ℕ) *
      (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) =
      Real.exp 1 * Real.sqrt (m + 1 : ℕ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
    have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp
  rw [hsimp] at hant
  calc ((m + 1).factorial : ℝ)
      ≤ Real.exp 1 * Real.sqrt (m + 1 : ℕ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := hant
    _ ≤ 3 * Real.sqrt (m + 1 : ℕ) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by
        gcongr

#print axioms angular_husimi_bessel_lb
#print axioms angular_husimi_psi_lb
#print axioms angular_wigner_triangle_ub
#print axioms ftc_gamma_tail_bound
#print axioms incomplete_gamma_series6_lb
#print axioms factorial_stirling_lower
#print axioms factorial_stirling_upper

end F19
