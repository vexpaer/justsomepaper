import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic
import MonoidStructure
import ReferenceModel
import PerturbationAndCoercivity
import TraceEstimatesAndPinching
import AnalyticBoundsAndRigidity
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import WordConvolutionBanachAlgebra
import ConcreteDeformationAndUHF

namespace NormalOrbitMonoids.ExplicitFixedPoint

open Matrix NormalOrbitMonoids.Reference NormalOrbitMonoids.Perturbation
  NormalOrbitMonoids.TraceEstimates NormalOrbitMonoids.AnalyticBounds
  NormalOrbitMonoids.FreeWordAlgebra NormalOrbitMonoids.BanachGlobal
  NormalOrbitMonoids.WordConvolution NormalOrbitMonoids.ConcreteDeformation

/-!
# SP-09 Phase 10: Explicit Fixed-Point Solvers in `ℓ¹_R`, Matrix Exponential Geodesics & UHF/GNS Bridge

This module closes three concrete end-to-end gaps in `papers/normal-orbit-amplification-monoids`:
1. **Explicit Unconditional Fixed Points in `ℓ¹_R`** (Sections 4 & 5.2): direct Picard contraction,
   two-sided Neumann series inverse `(1 - a)⁻¹`, quadratic Riccati deformation solver
   `x = h + c₂ * x * x`, cubic deformation solver `x = h + c₂ * x² + c₃ * x³`, and concrete matrix
   evaluation bounds directly in the weighted free-word convolution Banach algebra `ℓ¹_R`.
2. **Concrete Matrix Exponential Geodesics `matExp Z t`** (Sections 5.1 & 5.3): entrywise convergent
   matrix exponential, homomorphism `matExp Z (s + t) = matExp Z s * matExp Z t`, unitarity for
   skew-Hermitian `Z`, exact derivative `d/dt matExp Z t = Z * matExp Z t`, and instantiation of
   `conjugation_geodesic_taylor_bound` and `global_lower_bound_from_geodesic_taylor` on actual
   matrix geodesics `matExp Z t * U₀`.
3. **Inductive-Limit UHF `*-`Algebra, Faithful Tracial State & GNS Bridge** (Sections 6 & 7):
   concrete `UHFTower` and `UHFElement`, stage-invariant tracial state `uhfTrace`, strict
   faithfulness, GNS Cauchy–Schwarz, unitary invariance, and the inductive-limit attainment theorem.
-/

/-!
## Part 1: Explicit Unconditional Fixed-Point & Riccati Solvers in `ℓ¹_R`
-/

private lemma wordSeries_summable_zero (R : ℝ) : IsWordSeries R (0 : Word3 → ℂ) := by
  have h : wordTermWeight R (0 : Word3 → ℂ) = fun _ => (0 : ℝ) := by
    funext w; simp [wordTermWeight]
  rw [IsWordSeries, h]
  exact summable_zero

private lemma wordSeriesNorm_zero (R : ℝ) : wordSeriesNorm R (0 : Word3 → ℂ) = 0 := by
  simp [wordSeriesNorm, wordTermWeight]

private lemma wordSeries_summable_sub {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    IsWordSeries R (fun w => f w - g w) := by
  have hneg : IsWordSeries R (fun w => (-1 : ℂ) * g w) := wordSeries_summable_smul (-1 : ℂ) hg
  simpa [sub_eq_add_neg] using wordSeries_summable_add hR hf hneg

private lemma wordSeriesNorm_sub_comm (R : ℝ) (f g : Word3 → ℂ) :
    wordSeriesNorm R (fun w => f w - g w) = wordSeriesNorm R (fun w => g w - f w) := by
  unfold wordSeriesNorm wordTermWeight
  congr 1
  funext w
  rw [norm_sub_rev]

private lemma wordSeriesNorm_sub_triangle {R : ℝ} (hR : 0 ≤ R) {f g h : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) (hh : IsWordSeries R h) :
    wordSeriesNorm R (fun w => f w - h w) ≤
      wordSeriesNorm R (fun w => f w - g w) + wordSeriesNorm R (fun w => g w - h w) := by
  have h1 := wordSeries_summable_sub hR hf hg
  have h2 := wordSeries_summable_sub hR hg hh
  have heq : (fun w => f w - h w) = fun w => (f w - g w) + (g w - h w) := by
    funext w; ring
  rw [heq]
  exact wordSeriesNorm_add_le hR h1 h2

private lemma wordSeriesNorm_le_add_sub {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    wordSeriesNorm R f ≤ wordSeriesNorm R g + wordSeriesNorm R (fun w => f w - g w) := by
  have hsub := wordSeries_summable_sub hR hf hg
  have heq : f = fun w => g w + (f w - g w) := by
    funext w; ring
  conv_lhs => rw [heq]
  exact wordSeriesNorm_add_le hR hg hsub

/-- Direct unconditional Banach contraction fixed-point theorem in the concrete weighted
free-word convolution Banach algebra `ℓ¹_R` (`R > 0`, Section 4). -/
theorem wordSeries_contraction_exists_unique {R ρ q : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (F : (Word3 → ℂ) → (Word3 → ℂ))
    (hself : ∀ f, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R (F f) ∧ wordSeriesNorm R (F f) ≤ ρ)
    (hcontr : ∀ f g, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R g → wordSeriesNorm R g ≤ ρ →
      wordSeriesNorm R (fun w => F f w - F g w) ≤ q * wordSeriesNorm R (fun w => f w - g w)) :
    ∃ fstar : Word3 → ℂ, IsWordSeries R fstar ∧ wordSeriesNorm R fstar ≤ ρ ∧
      F fstar = fstar ∧
      wordSeriesNorm R fstar ≤ (1 - q)⁻¹ * wordSeriesNorm R (F 0) ∧
      ∀ g, IsWordSeries R g → wordSeriesNorm R g ≤ ρ → F g = g → g = fstar := by
  let u : ℕ → Word3 → ℂ := fun n => Nat.rec (0 : Word3 → ℂ) (fun _ acc => F acc) n
  have hu_ball : ∀ n, IsWordSeries R (u n) ∧ wordSeriesNorm R (u n) ≤ ρ := by
    intro n
    induction n with
    | zero =>
        exact ⟨wordSeries_summable_zero R, by
          change wordSeriesNorm R (0 : Word3 → ℂ) ≤ ρ
          rw [wordSeriesNorm_zero]
          exact hρ⟩
    | succ k ih =>
        exact hself (u k) ih.1 ih.2
  have hu_step : ∀ n, wordSeriesNorm R (fun w => u (n + 1) w - u n w) ≤
      q ^ n * wordSeriesNorm R (F 0) := by
    intro n
    induction n with
    | zero =>
        have h0 : (fun w => u (0 + 1) w - u 0 w) = F 0 := by
          funext w; simp [u]
        rw [h0, pow_zero, one_mul]
    | succ k ih =>
        have h1 := hcontr (u (k + 1)) (u k) (hu_ball (k + 1)).1 (hu_ball (k + 1)).2
          (hu_ball k).1 (hu_ball k).2
        have hpow : q ^ (k + 1) * wordSeriesNorm R (F 0) =
            q * (q ^ k * wordSeriesNorm R (F 0)) := by ring
        rw [hpow]
        exact le_trans h1 (mul_le_mul_of_nonneg_left ih hq0)
  have hu_dist_le : ∀ m k, wordSeriesNorm R (fun w => u (m + k) w - u m w) ≤
      (∑ i ∈ Finset.range k, q ^ (m + i)) * wordSeriesNorm R (F 0) := by
    intro m k
    induction k with
    | zero =>
        have hz : (fun w => u (m + 0) w - u m w) = 0 := by funext w; simp
        rw [hz, wordSeriesNorm_zero]
        simp
    | succ d ih =>
        have htri := wordSeriesNorm_sub_triangle hR.le (hu_ball (m + (d + 1))).1
          (hu_ball (m + d)).1 (hu_ball m).1
        have hst := hu_step (m + d)
        rw [Finset.sum_range_succ, add_mul]
        have hadd : m + (d + 1) = (m + d) + 1 := by omega
        rw [hadd] at htri ⊢
        linarith
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hF0_nn : 0 ≤ wordSeriesNorm R (F 0) := wordSeriesNorm_nonneg hR.le (F 0)
  have hgeom_le : ∀ m k, ∑ i ∈ Finset.range k, q ^ (m + i) ≤ q ^ m / (1 - q) := by
    intro m k
    have hsum : (∑ i ∈ Finset.range k, q ^ i) * (1 - q) = 1 - q ^ k := by
      induction k with
      | zero => simp
      | succ d ih =>
          rw [Finset.sum_range_succ, add_mul, ih]
          ring
    have hfac : ∑ i ∈ Finset.range k, q ^ (m + i) = q ^ m * ∑ i ∈ Finset.range k, q ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => pow_add q m i
    rw [hfac]
    have hle1 : ∑ i ∈ Finset.range k, q ^ i ≤ 1 / (1 - q) := by
      rw [le_div_iff₀ h1q_pos, hsum]
      linarith [pow_nonneg hq0 k]
    calc
      q ^ m * ∑ i ∈ Finset.range k, q ^ i ≤ q ^ m * (1 / (1 - q)) :=
        mul_le_mul_of_nonneg_left hle1 (pow_nonneg hq0 m)
      _ = q ^ m / (1 - q) := by ring
  have hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      wordSeriesNorm R (fun w => u m w - u n w) < ε := by
    intro ε hε
    have htend : Filter.Tendsto (fun m : ℕ => q ^ m * (wordSeriesNorm R (F 0) / (1 - q)))
        Filter.atTop (nhds (0 * (wordSeriesNorm R (F 0) / (1 - q)))) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const _
    rw [zero_mul] at htend
    have hev := (Metric.tendsto_atTop.mp htend) ε hε
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hbound : ∀ a b, N ≤ a → a ≤ b →
        wordSeriesNorm R (fun w => u b w - u a w) < ε := by
      intro a b ha hab
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
      have h1 := hu_dist_le a k
      have h2 := mul_le_mul_of_nonneg_right (hgeom_le a k) hF0_nn
      have h3 : q ^ a / (1 - q) * wordSeriesNorm R (F 0) =
          q ^ a * (wordSeriesNorm R (F 0) / (1 - q)) := by ring
      have h4 : |q ^ a * (wordSeriesNorm R (F 0) / (1 - q))| < ε := by
        have hN' := hN a ha
        rw [Real.dist_eq, sub_zero] at hN'
        exact hN'
      have h5 : q ^ a * (wordSeriesNorm R (F 0) / (1 - q)) < ε :=
        lt_of_le_of_lt (le_abs_self _) h4
      linarith
    rcases le_total m n with hmn | hnm
    · rw [wordSeriesNorm_sub_comm]
      exact hbound m n hm hmn
    · exact hbound n m hn hnm
  obtain ⟨fstar, hfstar_s, hfstar_lim⟩ := wordSeries_complete hR u (fun n => (hu_ball n).1) hcauchy
  have hfstar_rho : wordSeriesNorm R fstar ≤ ρ := by
    by_contra hlt
    push Not at hlt
    set δ := wordSeriesNorm R fstar - ρ
    have hδ : 0 < δ := sub_pos.mpr hlt
    rcases hfstar_lim (δ / 2) (half_pos hδ) with ⟨N, hN⟩
    have hle := wordSeriesNorm_le_add_sub hR.le hfstar_s (hu_ball N).1
    rw [wordSeriesNorm_sub_comm] at hle
    have hN1 := hN N le_rfl
    have hN2 := (hu_ball N).2
    linarith
  have hFf_s : IsWordSeries R (F fstar) := (hself fstar hfstar_s hfstar_rho).1
  have hfix_norm : wordSeriesNorm R (fun w => F fstar w - fstar w) = 0 := by
    have hnn := wordSeriesNorm_nonneg hR.le (fun w => F fstar w - fstar w)
    by_contra hne
    have hpos : 0 < wordSeriesNorm R (fun w => F fstar w - fstar w) :=
      lt_of_le_of_ne hnn (Ne.symm hne)
    set ε := wordSeriesNorm R (fun w => F fstar w - fstar w) / 4
    have hε : 0 < ε := by positivity
    rcases hfstar_lim ε hε with ⟨N, hN⟩
    have htri := wordSeriesNorm_sub_triangle hR.le hFf_s (hu_ball (N + 1)).1 hfstar_s
    have huN : u (N + 1) = F (u N) := rfl
    rw [huN] at htri
    have hc1 := hcontr fstar (u N) hfstar_s hfstar_rho (hu_ball N).1 (hu_ball N).2
    rw [wordSeriesNorm_sub_comm R fstar (u N)] at hc1
    have hN0 := hN N le_rfl
    have hN1 := hN (N + 1) (Nat.le_succ N)
    rw [huN] at hN1
    have hq_le : q * wordSeriesNorm R (fun w => u N w - fstar w) ≤ ε := by
      nlinarith
    dsimp only [ε] at hN1 hq_le
    linarith
  have hfix : F fstar = fstar := by
    have hsub := wordSeries_summable_sub hR.le hFf_s hfstar_s
    have hz := (wordSeriesNorm_eq_zero_iff hR hsub).mp hfix_norm
    funext w
    have hw := congrFun hz w
    exact sub_eq_zero.mp hw
  have hapriori : wordSeriesNorm R fstar ≤ (1 - q)⁻¹ * wordSeriesNorm R (F 0) := by
    have hF0_s : IsWordSeries R (F 0) := (hself 0 (wordSeries_summable_zero R)
      (by rw [wordSeriesNorm_zero]; exact hρ)).1
    have hle := wordSeriesNorm_le_add_sub hR.le hfstar_s hF0_s
    have hsub_eq : (fun w => fstar w - F 0 w) = fun w => F fstar w - F 0 w := by
      rw [hfix]
    rw [hsub_eq] at hle
    have hc := hcontr fstar 0 hfstar_s hfstar_rho (wordSeries_summable_zero R)
      (by rw [wordSeriesNorm_zero]; exact hρ)
    have hz_eq : (fun w => fstar w - (0 : Word3 → ℂ) w) = fstar := by funext w; simp
    rw [hz_eq] at hc
    have h1q : (1 - q) * wordSeriesNorm R fstar ≤ wordSeriesNorm R (F 0) := by linarith
    calc
      wordSeriesNorm R fstar = (1 - q)⁻¹ * ((1 - q) * wordSeriesNorm R fstar) := by
        rw [← mul_assoc, inv_mul_cancel₀ h1q_pos.ne', one_mul]
      _ ≤ (1 - q)⁻¹ * wordSeriesNorm R (F 0) :=
        mul_le_mul_of_nonneg_left h1q (inv_nonneg.mpr h1q_pos.le)
  refine ⟨fstar, hfstar_s, hfstar_rho, hfix, hapriori, ?_⟩
  intro g hg_s hg_rho hg_fix
  have hcontr_g := hcontr g fstar hg_s hg_rho hfstar_s hfstar_rho
  rw [hg_fix, hfix] at hcontr_g
  have hnn := wordSeriesNorm_nonneg hR.le (fun w => g w - fstar w)
  have h0 : wordSeriesNorm R (fun w => g w - fstar w) = 0 := by nlinarith
  have hsub := wordSeries_summable_sub hR.le hg_s hfstar_s
  have hz := (wordSeriesNorm_eq_zero_iff hR hsub).mp h0
  funext w
  exact sub_eq_zero.mp (congrFun hz w)

/-- Unconditional left-invertibility via the Neumann series in `ℓ¹_R`:
if `‖a‖_R < 1`, then `(1 - a) * b = 1` has a unique solution `b ∈ ℓ¹_R` with
`‖b‖_R ≤ (1 - ‖a‖_R)⁻¹` (Section 4). -/
theorem wordSeries_neumann_inverse_exists_unique {R : ℝ} (hR : 0 < R) {a : Word3 → ℂ}
    (ha : IsWordSeries R a) (ha_lt : wordSeriesNorm R a < 1) :
    ∃ b : Word3 → ℂ, IsWordSeries R b ∧
      wordConv (fun w => wordOne w - a w) b = wordOne ∧
      wordSeriesNorm R b ≤ (1 - wordSeriesNorm R a)⁻¹ := by
  set q := wordSeriesNorm R a
  have hq0 : 0 ≤ q := wordSeriesNorm_nonneg hR.le a
  have h1q : 0 < 1 - q := sub_pos.mpr ha_lt
  set ρ := (1 - q)⁻¹
  have hρ : 0 ≤ ρ := inv_nonneg.mpr h1q.le
  let F : (Word3 → ℂ) → (Word3 → ℂ) := fun x w => wordOne w + wordConv a x w
  have hself : ∀ f, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R (F f) ∧ wordSeriesNorm R (F f) ≤ ρ := by
    intro f hf hfn
    have hconv := wordConv_isWordSeries hR.le ha hf
    have hFs := wordSeries_summable_add hR.le (wordOne_isWordSeries R) hconv
    refine ⟨hFs, ?_⟩
    have hadd := wordSeriesNorm_add_le hR.le (wordOne_isWordSeries R) hconv
    have hmul := wordSeriesNorm_conv_le hR.le ha hf
    rw [wordSeriesNorm_one] at hadd
    have hqρ : 1 + q * ρ = ρ := by
      have hne : 1 - q ≠ 0 := h1q.ne'
      dsimp only [ρ]
      field_simp [hne]
      ring
    nlinarith
  have hcontr : ∀ f g, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R g → wordSeriesNorm R g ≤ ρ →
      wordSeriesNorm R (fun w => F f w - F g w) ≤ q * wordSeriesNorm R (fun w => f w - g w) := by
    intro f g hf _ hg _
    have hdiff : (fun w => F f w - F g w) = wordConv a (fun u => f u - g u) := by
      funext w
      simp only [F, wordConv]
      have hsub : (wordOne w + ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * f (w.drop i)) -
          (wordOne w + ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * g (w.drop i)) =
          ∑ i ∈ Finset.range (w.length + 1), a (w.take i) * (f (w.drop i) - g (w.drop i)) := by
        rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      exact hsub
    rw [hdiff]
    exact wordSeriesNorm_conv_le hR.le ha (wordSeries_summable_sub hR.le hf hg)
  obtain ⟨b, hb_s, hb_rho, hb_fix, _, _⟩ :=
    wordSeries_contraction_exists_unique hR hρ hq0 ha_lt F hself hcontr
  refine ⟨b, hb_s, ?_, hb_rho⟩
  funext w
  have hsplit : wordConv (fun u => wordOne u - a u) b w =
      wordConv wordOne b w - wordConv a b w := by
    unfold wordConv
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, wordConv_one_left]
  have hbw : b w = wordOne w + wordConv a b w := by
    have := congrFun hb_fix w
    simpa [F] using this.symm
  rw [hbw]
  ring

/-- Two-sided Neumann inverse in `ℓ¹_R`: any left inverse `b ∈ ℓ¹_R` of `1 - a` with `‖a‖_R < 1`
is automatically also a right inverse `b * (1 - a) = 1`. -/
theorem wordSeries_neumann_right_inverse {R : ℝ} (hR : 0 < R) {a b : Word3 → ℂ}
    (ha : IsWordSeries R a) (hb : IsWordSeries R b) (ha_lt : wordSeriesNorm R a < 1)
    (hleft : wordConv (fun w => wordOne w - a w) b = wordOne) :
    wordConv b (fun w => wordOne w - a w) = wordOne := by
  let c : Word3 → ℂ := fun w => wordConv b (fun u => wordOne u - a u) w - wordOne w
  have h1a : IsWordSeries R (fun u => wordOne u - a u) :=
    wordSeries_summable_sub hR.le (wordOne_isWordSeries R) ha
  have hc_s : IsWordSeries R c :=
    wordSeries_summable_sub hR.le (wordConv_isWordSeries hR.le hb h1a) (wordOne_isWordSeries R)
  have hzero : wordConv (fun u => wordOne u - a u) c = 0 := by
    funext w
    have hlin : wordConv (fun u => wordOne u - a u) c w =
        wordConv (fun u => wordOne u - a u) (wordConv b (fun u => wordOne u - a u)) w -
        wordConv (fun u => wordOne u - a u) wordOne w := by
      change ∑ i ∈ Finset.range (w.length + 1), (wordOne (w.take i) - a (w.take i)) *
            (wordConv b (fun u => wordOne u - a u) (w.drop i) - wordOne (w.drop i)) =
          ∑ i ∈ Finset.range (w.length + 1), (wordOne (w.take i) - a (w.take i)) *
            wordConv b (fun u => wordOne u - a u) (w.drop i) -
          ∑ i ∈ Finset.range (w.length + 1), (wordOne (w.take i) - a (w.take i)) *
            wordOne (w.drop i)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hlin, ← wordConv_assoc, hleft, wordConv_one_left, wordConv_one_right, sub_self]
    rfl
  have hceq : c = wordConv a c := by
    funext w
    have hw := congrFun hzero w
    have hsplit : wordConv (fun u => wordOne u - a u) c w =
        wordConv wordOne c w - wordConv a c w := by
      unfold wordConv
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsplit, wordConv_one_left] at hw
    exact sub_eq_zero.mp hw
  have hle : wordSeriesNorm R c ≤ wordSeriesNorm R a * wordSeriesNorm R c := by
    conv_lhs => rw [hceq]
    exact wordSeriesNorm_conv_le hR.le ha hc_s
  have hnn := wordSeriesNorm_nonneg hR.le c
  have hnorm0 : wordSeriesNorm R c = 0 := by nlinarith
  have hc0 := (wordSeriesNorm_eq_zero_iff hR hc_s).mp hnorm0
  funext w
  exact sub_eq_zero.mp (congrFun hc0 w)

/-- Unconditional quadratic Riccati deformation solver in `ℓ¹_R` (Section 4):
if `4 ‖h‖_R ‖c₂‖_R < 1`, then `x = h + c₂ * x * x` has a unique solution `x* ∈ ℓ¹_R` in the
closed ball `‖x‖_R ≤ 2 ‖h‖_R`. -/
theorem wordSeries_riccati_exists_unique {R : ℝ} (hR : 0 < R) {h c₂ : Word3 → ℂ}
    (hh : IsWordSeries R h) (hc₂ : IsWordSeries R c₂)
    (hsmall : 4 * wordSeriesNorm R h * wordSeriesNorm R c₂ < 1) :
    ∃ xstar : Word3 → ℂ, IsWordSeries R xstar ∧
      wordSeriesNorm R xstar ≤ 2 * wordSeriesNorm R h ∧
      (∀ w, xstar w = h w + wordConv c₂ (wordConv xstar xstar) w) ∧
      ∀ y, IsWordSeries R y → wordSeriesNorm R y ≤ 2 * wordSeriesNorm R h →
        (∀ w, y w = h w + wordConv c₂ (wordConv y y) w) → y = xstar := by
  set H := wordSeriesNorm R h
  set C := wordSeriesNorm R c₂
  have hH : 0 ≤ H := wordSeriesNorm_nonneg hR.le h
  have hC : 0 ≤ C := wordSeriesNorm_nonneg hR.le c₂
  set ρ := 2 * H
  have hρ : 0 ≤ ρ := by positivity
  set q := 4 * H * C
  have hq0 : 0 ≤ q := by positivity
  let F : (Word3 → ℂ) → (Word3 → ℂ) := fun x w => h w + wordConv c₂ (wordConv x x) w
  have hself : ∀ f, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R (F f) ∧ wordSeriesNorm R (F f) ≤ ρ := by
    intro f hf hfn
    have hff := wordConv_isWordSeries hR.le hf hf
    have hc_ff := wordConv_isWordSeries hR.le hc₂ hff
    have hFs := wordSeries_summable_add hR.le hh hc_ff
    refine ⟨hFs, ?_⟩
    have hadd := wordSeriesNorm_add_le hR.le hh hc_ff
    have hm1 := wordSeriesNorm_conv_le hR.le hc₂ hff
    have hm2 := wordSeriesNorm_conv_le hR.le hf hf
    have hfn_nn := wordSeriesNorm_nonneg hR.le f
    have hsq : wordSeriesNorm R f * wordSeriesNorm R f ≤ ρ * ρ :=
      mul_le_mul hfn hfn hfn_nn hρ
    have hquad : C * (ρ * ρ) ≤ H := by
      have : C * (ρ * ρ) = (4 * H * C) * H := by dsimp only [ρ]; ring
      rw [this]
      nlinarith
    have hCmul : C * wordSeriesNorm R (wordConv f f) ≤ C * (ρ * ρ) :=
      mul_le_mul_of_nonneg_left (le_trans hm2 hsq) hC
    dsimp only [ρ] at hquad hCmul ⊢
    linarith
  have hcontr : ∀ f g, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R g → wordSeriesNorm R g ≤ ρ →
      wordSeriesNorm R (fun w => F f w - F g w) ≤ q * wordSeriesNorm R (fun w => f w - g w) := by
    intro f g hf hfn hg hgn
    have hdiff_s := wordSeries_summable_sub hR.le (wordConv_isWordSeries hR.le hf hf)
      (wordConv_isWordSeries hR.le hg hg)
    have hdiff : (fun w => F f w - F g w) =
        wordConv c₂ (fun u => wordConv f f u - wordConv g g u) := by
      funext w
      simp only [F, wordConv]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    have h1 := wordSeriesNorm_conv_le hR.le hc₂ hdiff_s
    have h2 := wordConv_sub_norm_le hR.le hf hg hf hg
    have hd_nn := wordSeriesNorm_nonneg hR.le (fun w => f w - g w)
    have hsum_le : wordSeriesNorm R (fun w => wordConv f f w - wordConv g g w) ≤
        (2 * ρ) * wordSeriesNorm R (fun w => f w - g w) := by
      nlinarith
    have h3 : C * wordSeriesNorm R (fun w => wordConv f f w - wordConv g g w) ≤
        C * ((2 * ρ) * wordSeriesNorm R (fun w => f w - g w)) :=
      mul_le_mul_of_nonneg_left hsum_le hC
    have hq_eq : C * (2 * ρ) = q := by dsimp only [ρ, q]; ring
    nlinarith
  obtain ⟨xstar, hx_s, hx_rho, hx_fix, _, hx_uniq⟩ :=
    wordSeries_contraction_exists_unique hR hρ hq0 hsmall F hself hcontr
  refine ⟨xstar, hx_s, hx_rho, fun w => (congrFun hx_fix w).symm, ?_⟩
  intro y hy_s hy_rho hy_eq
  exact hx_uniq y hy_s hy_rho (funext fun w => (hy_eq w).symm)

/-- Quantitative Lipschitz stability of the Riccati deformation fixed point in `ℓ¹_R`:
`‖x₁ - x₂‖_R ≤ (1 - 2 ρ ‖c₂‖_R)⁻¹ ‖h₁ - h₂‖_R` on the ball of radius `ρ`. -/
theorem wordSeries_riccati_lipschitz {R ρ : ℝ} (hR : 0 < R) {h₁ h₂ c₂ x₁ x₂ : Word3 → ℂ}
    (hh₁ : IsWordSeries R h₁) (hh₂ : IsWordSeries R h₂) (hc₂ : IsWordSeries R c₂)
    (hx₁ : IsWordSeries R x₁) (hx₂ : IsWordSeries R x₂)
    (hx₁_le : wordSeriesNorm R x₁ ≤ ρ) (hx₂_le : wordSeriesNorm R x₂ ≤ ρ)
    (hcontr : 2 * ρ * wordSeriesNorm R c₂ < 1)
    (heq₁ : ∀ w, x₁ w = h₁ w + wordConv c₂ (wordConv x₁ x₁) w)
    (heq₂ : ∀ w, x₂ w = h₂ w + wordConv c₂ (wordConv x₂ x₂) w) :
    wordSeriesNorm R (fun w => x₁ w - x₂ w) ≤
      (1 - 2 * ρ * wordSeriesNorm R c₂)⁻¹ * wordSeriesNorm R (fun w => h₁ w - h₂ w) := by
  have h1q : 0 < 1 - 2 * ρ * wordSeriesNorm R c₂ := sub_pos.mpr hcontr
  have hC : 0 ≤ wordSeriesNorm R c₂ := wordSeriesNorm_nonneg hR.le c₂
  have hd_h := wordSeries_summable_sub hR.le hh₁ hh₂
  have hd_xx := wordSeries_summable_sub hR.le (wordConv_isWordSeries hR.le hx₁ hx₁)
    (wordConv_isWordSeries hR.le hx₂ hx₂)
  have hsplit : (fun w => x₁ w - x₂ w) =
      fun w => (h₁ w - h₂ w) + wordConv c₂ (fun u => wordConv x₁ x₁ u - wordConv x₂ x₂ u) w := by
    funext w
    rw [heq₁ w, heq₂ w]
    have hconv : wordConv c₂ (wordConv x₁ x₁) w - wordConv c₂ (wordConv x₂ x₂) w =
        wordConv c₂ (fun u => wordConv x₁ x₁ u - wordConv x₂ x₂ u) w := by
      change ∑ i ∈ Finset.range (w.length + 1), c₂ (w.take i) * wordConv x₁ x₁ (w.drop i) -
          ∑ i ∈ Finset.range (w.length + 1), c₂ (w.take i) * wordConv x₂ x₂ (w.drop i) =
        ∑ i ∈ Finset.range (w.length + 1),
          c₂ (w.take i) * (wordConv x₁ x₁ (w.drop i) - wordConv x₂ x₂ (w.drop i))
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    linear_combination hconv
  have hadd : wordSeriesNorm R (fun w => x₁ w - x₂ w) ≤
      wordSeriesNorm R (fun w => h₁ w - h₂ w) +
        wordSeriesNorm R (wordConv c₂ (fun u => wordConv x₁ x₁ u - wordConv x₂ x₂ u)) := by
    conv_lhs => rw [hsplit]
    exact wordSeriesNorm_add_le hR.le hd_h (wordConv_isWordSeries hR.le hc₂ hd_xx)
  have hm1 := wordSeriesNorm_conv_le hR.le hc₂ hd_xx
  have hm2 := wordConv_sub_norm_le hR.le hx₁ hx₂ hx₁ hx₂
  have hdx_nn := wordSeriesNorm_nonneg hR.le (fun w => x₁ w - x₂ w)
  have hquad : wordSeriesNorm R (fun w => wordConv x₁ x₁ w - wordConv x₂ x₂ w) ≤
      (2 * ρ) * wordSeriesNorm R (fun w => x₁ w - x₂ w) := by
    nlinarith
  have hbound : (1 - 2 * ρ * wordSeriesNorm R c₂) * wordSeriesNorm R (fun w => x₁ w - x₂ w) ≤
      wordSeriesNorm R (fun w => h₁ w - h₂ w) := by
    have := mul_le_mul_of_nonneg_left hquad hC
    linarith
  calc
    wordSeriesNorm R (fun w => x₁ w - x₂ w)
        = (1 - 2 * ρ * wordSeriesNorm R c₂)⁻¹ *
            ((1 - 2 * ρ * wordSeriesNorm R c₂) * wordSeriesNorm R (fun w => x₁ w - x₂ w)) := by
          rw [← mul_assoc, inv_mul_cancel₀ h1q.ne', one_mul]
    _ ≤ (1 - 2 * ρ * wordSeriesNorm R c₂)⁻¹ * wordSeriesNorm R (fun w => h₁ w - h₂ w) :=
          mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr h1q.le)

/-- Unconditional cubic deformation solver in `ℓ¹_R` (`x = h + c₂ * x² + c₃ * x³`, Section 4):
closes higher-order Schur-complement graph fixed points directly in `ℓ¹_R`. -/
theorem wordSeries_cubic_exists_unique {R : ℝ} (hR : 0 < R) {h c₂ c₃ : Word3 → ℂ}
    (hh : IsWordSeries R h) (hc₂ : IsWordSeries R c₂) (hc₃ : IsWordSeries R c₃)
    (hsmall : 4 * wordSeriesNorm R h * wordSeriesNorm R c₂ +
      12 * wordSeriesNorm R h ^ 2 * wordSeriesNorm R c₃ < 1) :
    ∃ xstar : Word3 → ℂ, IsWordSeries R xstar ∧
      wordSeriesNorm R xstar ≤ 2 * wordSeriesNorm R h ∧
      (∀ w, xstar w = h w + wordConv c₂ (wordConv xstar xstar) w +
        wordConv c₃ (wordConv xstar (wordConv xstar xstar)) w) := by
  set H := wordSeriesNorm R h
  set C₂ := wordSeriesNorm R c₂
  set C₃ := wordSeriesNorm R c₃
  have hH : 0 ≤ H := wordSeriesNorm_nonneg hR.le h
  have hC₂ : 0 ≤ C₂ := wordSeriesNorm_nonneg hR.le c₂
  have hC₃ : 0 ≤ C₃ := wordSeriesNorm_nonneg hR.le c₃
  set ρ := 2 * H
  have hρ : 0 ≤ ρ := by positivity
  set q := 4 * H * C₂ + 12 * H ^ 2 * C₃
  have hq0 : 0 ≤ q := by positivity
  let F : (Word3 → ℂ) → (Word3 → ℂ) := fun x w =>
    h w + wordConv c₂ (wordConv x x) w + wordConv c₃ (wordConv x (wordConv x x)) w
  have hself : ∀ f, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R (F f) ∧ wordSeriesNorm R (F f) ≤ ρ := by
    intro f hf hfn
    have hff := wordConv_isWordSeries hR.le hf hf
    have hfff := wordConv_isWordSeries hR.le hf hff
    have ht2 := wordConv_isWordSeries hR.le hc₂ hff
    have ht3 := wordConv_isWordSeries hR.le hc₃ hfff
    have h12 := wordSeries_summable_add hR.le hh ht2
    have hFs := wordSeries_summable_add hR.le h12 ht3
    refine ⟨hFs, ?_⟩
    have ha1 := wordSeriesNorm_add_le hR.le h12 ht3
    have ha2 := wordSeriesNorm_add_le hR.le hh ht2
    have hm2 := wordSeriesNorm_conv_le hR.le hc₂ hff
    have hmff := wordSeriesNorm_conv_le hR.le hf hf
    have hm3 := wordSeriesNorm_conv_le hR.le hc₃ hfff
    have hmfff := wordSeriesNorm_conv_le hR.le hf hff
    have hfn_nn := wordSeriesNorm_nonneg hR.le f
    have hsq : wordSeriesNorm R f * wordSeriesNorm R f ≤ ρ * ρ :=
      mul_le_mul hfn hfn hfn_nn hρ
    have hcub : wordSeriesNorm R f * (wordSeriesNorm R f * wordSeriesNorm R f) ≤ ρ * (ρ * ρ) :=
      mul_le_mul hfn hsq (mul_nonneg hfn_nn hfn_nn) hρ
    have h2b : C₂ * wordSeriesNorm R (wordConv f f) ≤ C₂ * (ρ * ρ) :=
      mul_le_mul_of_nonneg_left (le_trans hmff hsq) hC₂
    have h3b : C₃ * wordSeriesNorm R (wordConv f (wordConv f f)) ≤ C₃ * (ρ * (ρ * ρ)) :=
      mul_le_mul_of_nonneg_left (le_trans hmfff (le_trans (mul_le_mul_of_nonneg_left hmff hfn_nn) hcub)) hC₃
    have hsum_le : C₂ * (ρ * ρ) + C₃ * (ρ * (ρ * ρ)) ≤ H := by
      have h1 : C₂ * (ρ * ρ) + C₃ * (ρ * (ρ * ρ)) = (4 * H * C₂ + 8 * H ^ 2 * C₃) * H := by
        dsimp only [ρ]; ring
      have hcoeff : 4 * H * C₂ + 8 * H ^ 2 * C₃ ≤ 1 := by
        have hq_def : q = 4 * H * C₂ + 12 * H ^ 2 * C₃ := rfl
        nlinarith [sq_nonneg H]
      rw [h1]
      nlinarith
    dsimp only [ρ] at hsum_le ⊢
    linarith
  have hcontr : ∀ f g, IsWordSeries R f → wordSeriesNorm R f ≤ ρ →
      IsWordSeries R g → wordSeriesNorm R g ≤ ρ →
      wordSeriesNorm R (fun w => F f w - F g w) ≤ q * wordSeriesNorm R (fun w => f w - g w) := by
    intro f g hf hfn hg hgn
    have hff := wordConv_isWordSeries hR.le hf hf
    have hgg := wordConv_isWordSeries hR.le hg hg
    have hfff := wordConv_isWordSeries hR.le hf hff
    have hggg := wordConv_isWordSeries hR.le hg hgg
    have hd2 := wordSeries_summable_sub hR.le hff hgg
    have hd3 := wordSeries_summable_sub hR.le hfff hggg
    have hsplit : (fun w => F f w - F g w) =
        fun w => wordConv c₂ (fun u => wordConv f f u - wordConv g g u) w +
          wordConv c₃ (fun u => wordConv f (wordConv f f) u - wordConv g (wordConv g g) u) w := by
      funext w
      dsimp only [F]
      have h2 : wordConv c₂ (wordConv f f) w - wordConv c₂ (wordConv g g) w =
          wordConv c₂ (fun u => wordConv f f u - wordConv g g u) w := by
        change ∑ i ∈ Finset.range (w.length + 1), c₂ (w.take i) * wordConv f f (w.drop i) -
            ∑ i ∈ Finset.range (w.length + 1), c₂ (w.take i) * wordConv g g (w.drop i) =
          ∑ i ∈ Finset.range (w.length + 1),
            c₂ (w.take i) * (wordConv f f (w.drop i) - wordConv g g (w.drop i))
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      have h3 : wordConv c₃ (wordConv f (wordConv f f)) w - wordConv c₃ (wordConv g (wordConv g g)) w =
          wordConv c₃ (fun u => wordConv f (wordConv f f) u - wordConv g (wordConv g g) u) w := by
        change ∑ i ∈ Finset.range (w.length + 1), c₃ (w.take i) * wordConv f (wordConv f f) (w.drop i) -
            ∑ i ∈ Finset.range (w.length + 1), c₃ (w.take i) * wordConv g (wordConv g g) (w.drop i) =
          ∑ i ∈ Finset.range (w.length + 1),
            c₃ (w.take i) * (wordConv f (wordConv f f) (w.drop i) - wordConv g (wordConv g g) (w.drop i))
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      linear_combination h2 + h3
    have hadd : wordSeriesNorm R (fun w => F f w - F g w) ≤
        wordSeriesNorm R (wordConv c₂ (fun u => wordConv f f u - wordConv g g u)) +
        wordSeriesNorm R (wordConv c₃ (fun u => wordConv f (wordConv f f) u - wordConv g (wordConv g g) u)) := by
      conv_lhs => rw [hsplit]
      exact wordSeriesNorm_add_le hR.le (wordConv_isWordSeries hR.le hc₂ hd2)
        (wordConv_isWordSeries hR.le hc₃ hd3)
    have hdx_nn := wordSeriesNorm_nonneg hR.le (fun w => f w - g w)
    have hfn_nn := wordSeriesNorm_nonneg hR.le f
    have h2sub := wordConv_sub_norm_le hR.le hf hg hf hg
    have hd2_le : wordSeriesNorm R (fun w => wordConv f f w - wordConv g g w) ≤
        2 * ρ * wordSeriesNorm R (fun w => f w - g w) := by nlinarith
    have h3sub := wordConv_sub_norm_le hR.le hf hg hff hgg
    have hff_le : wordSeriesNorm R (wordConv f f) ≤ ρ ^ 2 := by
      have hm := wordSeriesNorm_conv_le hR.le hf hf
      nlinarith
    have hd3_le : wordSeriesNorm R (fun w => wordConv f (wordConv f f) w - wordConv g (wordConv g g) w) ≤
        3 * ρ ^ 2 * wordSeriesNorm R (fun w => f w - g w) := by
      have hterm1 : wordSeriesNorm R (fun w => f w - g w) * wordSeriesNorm R (wordConv f f) ≤
          wordSeriesNorm R (fun w => f w - g w) * ρ ^ 2 :=
        mul_le_mul_of_nonneg_left hff_le hdx_nn
      have hterm2 : wordSeriesNorm R g * wordSeriesNorm R (fun w => wordConv f f w - wordConv g g w) ≤
          ρ * (2 * ρ * wordSeriesNorm R (fun w => f w - g w)) :=
        mul_le_mul hgn hd2_le (wordSeriesNorm_nonneg hR.le _) hρ
      linarith
    have hc2_le := le_trans (wordSeriesNorm_conv_le hR.le hc₂ hd2)
      (mul_le_mul_of_nonneg_left hd2_le hC₂)
    have hc3_le := le_trans (wordSeriesNorm_conv_le hR.le hc₃ hd3)
      (mul_le_mul_of_nonneg_left hd3_le hC₃)
    have hq_eq : C₂ * (2 * ρ) + C₃ * (3 * ρ ^ 2) = q := by dsimp only [ρ, q]; ring
    nlinarith
  obtain ⟨xstar, hx_s, hx_rho, hx_fix, _, _⟩ :=
    wordSeries_contraction_exists_unique hR hρ hq0 hsmall F hself hcontr
  exact ⟨xstar, hx_s, hx_rho, fun w => (congrFun hx_fix w).symm⟩

/-- Concrete matrix evaluation of the unit word series `wordOne` equals the identity matrix `1`. -/
theorem wordSeries_eval_wordOne {n : Type*} [Fintype n] [DecidableEq n]
    (U : Fin 3 → Matrix n n ℂ) (i j : n) :
    (∑' w : Word3, (wordOne w • evalWord U w) i j) = (1 : Matrix n n ℂ) i j := by
  rw [tsum_eq_single ([] : Word3)]
  · simp [wordOne, evalWord]
  · intro w hw
    simp [wordOne, hw]

/-- Concrete matrix evaluation Frobenius-norm stability between two `ℓ¹_R` word series:
if `∀ i, frobNorm (U i) ≤ R`, then the evaluated series difference is bounded by
`wordSeriesNorm R (f - g)` times the unit norm `max 1 (frobNorm 1)` (Section 4). -/
theorem wordSeries_eval_diff_tsum_le {n : Type*} [Fintype n] [DecidableEq n]
    {R : ℝ} (hR : 0 ≤ R) (U : Fin 3 → Matrix n n ℂ)
    (hU : ∀ i : Fin 3, FreeWordAlgebra.frobNorm (U i) ≤ R)
    {f g : Word3 → ℂ} (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    (∑' w : Word3, FreeWordAlgebra.frobNorm ((f w - g w) • evalWord U w)) ≤
      max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ)) *
        wordSeriesNorm R (fun w => f w - g w) := by
  have hsub := wordSeries_summable_sub hR hf hg
  have hmul_le : ∀ (A B : Matrix n n ℂ),
      FreeWordAlgebra.frobNorm (A * B) ≤ FreeWordAlgebra.frobNorm A * FreeWordAlgebra.frobNorm B :=
    fun A B => WordConvolution.frobNorm_mul_le A B
  have heval_le : ∀ w : Word3,
      FreeWordAlgebra.frobNorm (evalWord U w) ≤
        max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ)) * R ^ w.length := by
    intro w
    induction w with
    | nil =>
        simp [evalWord]
    | cons a l ih =>
        have hstep : evalWord U (a :: l) = U a * evalWord U l := rfl
        rw [hstep, List.length_cons, pow_succ']
        have h1 := hmul_le (U a) (evalWord U l)
        have h2 := mul_le_mul (hU a) ih (FreeWordAlgebra.frobNorm_nonneg _) hR
        nlinarith
  have hterm : ∀ w : Word3,
      FreeWordAlgebra.frobNorm ((f w - g w) • evalWord U w) ≤
        max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ)) *
          wordTermWeight R (fun u => f u - g u) w := by
    intro w
    rw [FreeWordAlgebra.frobNorm_smul, ← Complex.norm_def]
    have hnn : 0 ≤ ‖f w - g w‖ := norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_left (heval_le w) hnn
    unfold wordTermWeight
    linarith
  have hs_rhs : Summable (fun w : Word3 =>
      max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ)) *
        wordTermWeight R (fun u => f u - g u) w) :=
    hsub.mul_left _
  have hs_lhs : Summable (fun w : Word3 =>
      FreeWordAlgebra.frobNorm ((f w - g w) • evalWord U w)) :=
    Summable.of_nonneg_of_le (fun _ => FreeWordAlgebra.frobNorm_nonneg _) hterm hs_rhs
  calc
    (∑' w : Word3, FreeWordAlgebra.frobNorm ((f w - g w) • evalWord U w))
        ≤ ∑' w : Word3, max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ)) *
            wordTermWeight R (fun u => f u - g u) w :=
          hs_lhs.tsum_le_tsum hterm hs_rhs
    _ = max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ)) *
          wordSeriesNorm R (fun w => f w - g w) := by
          rw [tsum_mul_left]
          rfl

/-!
## Part 2: Concrete Matrix Exponential Geodesics `matExp Z t` & Unconditional Taylor Coercivity
-/

/-- Concrete entrywise matrix exponential `exp(t Z) = ∑_{k=0}^∞ (t^k / k!) Z^k` in `M_n(ℂ)`. -/
noncomputable def matExp {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑' k : ℕ, ((t : ℂ) ^ k / (k.factorial : ℂ)) * (Z ^ k) i j

private lemma norm_entry_le_frobNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) (i j : n) :
    ‖A i j‖ ≤ FreeWordAlgebra.frobNorm A := by
  have hsq : ‖A i j‖ ^ 2 ≤ frobNormSq A := by
    rw [Complex.sq_norm]
    have h1 : Complex.normSq (A i j) ≤ ∑ b : n, Complex.normSq (A i b) :=
      Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (A i b)) (Finset.mem_univ j)
    have h2 : (∑ b : n, Complex.normSq (A i b)) ≤ ∑ a : n, ∑ b : n, Complex.normSq (A a b) :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg _)
        (Finset.mem_univ i)
    exact le_trans h1 h2
  have hfn : FreeWordAlgebra.frobNorm A ^ 2 = frobNormSq A := FreeWordAlgebra.frobNorm_sq A
  nlinarith [norm_nonneg (A i j), FreeWordAlgebra.frobNorm_nonneg A]

private lemma frobNorm_pow_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (k : ℕ) :
    FreeWordAlgebra.frobNorm (Z ^ k) ≤
      max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ)) *
        max 1 (FreeWordAlgebra.frobNorm Z) ^ k := by
  set C := max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ))
  set M := max 1 (FreeWordAlgebra.frobNorm Z)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  induction k with
  | zero =>
      simp [C]
  | succ d ih =>
      rw [pow_succ, pow_succ]
      have h1 : FreeWordAlgebra.frobNorm (Z ^ d * Z) ≤
          FreeWordAlgebra.frobNorm (Z ^ d) * FreeWordAlgebra.frobNorm Z :=
        WordConvolution.frobNorm_mul_le (Z ^ d) Z
      have hZ : FreeWordAlgebra.frobNorm Z ≤ M := le_max_right _ _
      have h2 := mul_le_mul ih hZ (FreeWordAlgebra.frobNorm_nonneg Z)
        (mul_nonneg hC (pow_nonneg hM d))
      linarith

/-- Absolute summability of the entrywise matrix exponential series for every `Z : M_n(ℂ)` and `t : ℝ`. -/
theorem matExp_term_summable {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (t : ℝ) (i j : n) :
    Summable (fun k : ℕ => ‖((t : ℂ) ^ k / (k.factorial : ℂ)) * (Z ^ k) i j‖) := by
  set C := max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ))
  set M := max 1 (FreeWordAlgebra.frobNorm Z)
  have hmaj : Summable (fun k : ℕ => C * ((|t| * M) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (|t| * M)).mul_left C
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj
  rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast]
  have he := le_trans (norm_entry_le_frobNorm (Z ^ k) i j) (frobNorm_pow_le Z k)
  have h1 := mul_le_mul_of_nonneg_left he
    (div_nonneg (pow_nonneg (abs_nonneg t) k) (Nat.cast_nonneg k.factorial))
  have h2 : |t| ^ k / (k.factorial : ℝ) * (C * M ^ k) =
      C * ((|t| * M) ^ k / (k.factorial : ℝ)) := by
    rw [mul_pow]; ring
  linarith

/-- At `t = 0`, the matrix exponential equals the identity matrix: `matExp Z 0 = 1`. -/
theorem matExp_zero {n : Type*} [Fintype n] [DecidableEq n] (Z : Matrix n n ℂ) :
    matExp Z 0 = 1 := by
  ext i j
  simp only [matExp, Matrix.of_apply]
  rw [tsum_eq_single 0]
  · simp
  · intro k hk
    simp [hk]

/-- Adjoint compatibility of the matrix exponential: `(matExp Z t)ᴴ = matExp (Zᴴ) t`. -/
theorem matExp_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (t : ℝ) :
    (matExp Z t)ᴴ = matExp (Zᴴ) t := by
  ext i j
  simp only [Matrix.conjTranspose_apply, matExp, Matrix.of_apply]
  rw [show star (∑' k : ℕ, ((t : ℂ) ^ k / (k.factorial : ℂ)) * (Z ^ k) j i) =
      Complex.conjCLE (∑' k : ℕ, ((t : ℂ) ^ k / (k.factorial : ℂ)) * (Z ^ k) j i) from rfl]
  rw [Complex.conjCLE.map_tsum]
  congr 1
  funext k
  have hpow : (Zᴴ ^ k) i j = star ((Z ^ k) j i) := by
    have h1 : Zᴴ ^ k = (Z ^ k)ᴴ := (Matrix.conjTranspose_pow Z k).symm
    rw [h1, Matrix.conjTranspose_apply]
  change star (((t : ℂ) ^ k / (k.factorial : ℂ)) * (Z ^ k) j i) =
    ((t : ℂ) ^ k / (k.factorial : ℂ)) * (Zᴴ ^ k) i j
  rw [star_mul', star_div₀, star_pow, Complex.star_def, Complex.conj_ofReal,
    Complex.conj_natCast, hpow]
  rfl

private lemma complex_exp_antidiagonal (s t : ℝ) (m : ℕ) :
    ∑ p ∈ Finset.antidiagonal m,
      ((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * ((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) =
      (((s + t : ℝ) : ℂ) ^ m / (m.factorial : ℂ)) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
    ((s : ℂ) ^ a / (a.factorial : ℂ)) * ((t : ℂ) ^ b / (b.factorial : ℂ)))]
  rw [Complex.ofReal_add, add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hchoose : (m.choose k : ℂ) * (k.factorial : ℂ) * ((m - k).factorial : ℂ) =
      (m.factorial : ℂ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkf : ((m - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
  have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hkf, hmkf, hmf]
  linear_combination -((s : ℂ) ^ k * (t : ℂ) ^ (m - k) * hchoose)

/-- One-parameter group homomorphism of the matrix exponential:
`matExp Z (s + t) = matExp Z s * matExp Z t`. -/
theorem matExp_add {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (s t : ℝ) :
    matExp Z (s + t) = matExp Z s * matExp Z t := by
  ext i j
  simp only [Matrix.mul_apply, matExp, Matrix.of_apply]
  have hprod : ∀ r : n,
      (∑' a : ℕ, ((s : ℂ) ^ a / (a.factorial : ℂ)) * (Z ^ a) i r) *
        (∑' b : ℕ, ((t : ℂ) ^ b / (b.factorial : ℂ)) * (Z ^ b) r j) =
      ∑' m : ℕ, ∑ p ∈ Finset.antidiagonal m,
        (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * (Z ^ p.1) i r) *
          (((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) * (Z ^ p.2) r j) := fun r =>
    tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (matExp_term_summable Z s i r) (matExp_term_summable Z t r j)
  simp_rw [hprod]
  have hsumm_r : ∀ r : n, Summable (fun m : ℕ => ∑ p ∈ Finset.antidiagonal m,
      (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * (Z ^ p.1) i r) *
        (((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) * (Z ^ p.2) r j)) := by
    intro r
    set C := max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ))
    set M := max 1 (FreeWordAlgebra.frobNorm Z)
    have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
    have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    have hmaj : Summable (fun m : ℕ => C ^ 2 * ((((|s| + |t|) * M) ^ m) / (m.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ((|s| + |t|) * M)).mul_left (C ^ 2)
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) hmaj)
    refine le_trans (norm_sum_le _ _) ?_
    have hanti : ∑ p ∈ Finset.antidiagonal m,
        ((|s| * M) ^ p.1 / (p.1.factorial : ℝ)) * ((|t| * M) ^ p.2 / (p.2.factorial : ℝ)) =
        ((|s| * M + |t| * M) ^ m / (m.factorial : ℝ)) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        ((|s| * M) ^ a / (a.factorial : ℝ)) * ((|t| * M) ^ b / (b.factorial : ℝ)))]
      rw [add_pow, Finset.sum_div]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hchoose : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
          (m.factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
      have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hmkf : ((m - k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      field_simp [hkf, hmkf, hmf]
      linear_combination -((|s| * M) ^ k * (|t| * M) ^ (m - k) * hchoose)
    have hterm_le : ∀ p ∈ Finset.antidiagonal m,
        ‖(((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * (Z ^ p.1) i r) *
          (((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) * (Z ^ p.2) r j)‖ ≤
        C ^ 2 * (((|s| * M) ^ p.1 / (p.1.factorial : ℝ)) * ((|t| * M) ^ p.2 / (p.2.factorial : ℝ))) := by
      intro p _
      rw [norm_mul, norm_mul, norm_mul, norm_div, norm_div, norm_pow, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        Complex.norm_natCast, Complex.norm_natCast]
      have h1 := le_trans (norm_entry_le_frobNorm (Z ^ p.1) i r) (frobNorm_pow_le Z p.1)
      have h2 := le_trans (norm_entry_le_frobNorm (Z ^ p.2) r j) (frobNorm_pow_le Z p.2)
      have h1m := mul_le_mul_of_nonneg_left h1
        (div_nonneg (pow_nonneg (abs_nonneg s) p.1) (Nat.cast_nonneg p.1.factorial))
      have h2m := mul_le_mul_of_nonneg_left h2
        (div_nonneg (pow_nonneg (abs_nonneg t) p.2) (Nat.cast_nonneg p.2.factorial))
      have hprod_le := mul_le_mul h1m h2m
        (mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg t) p.2) (Nat.cast_nonneg p.2.factorial)) (norm_nonneg _))
        (mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg s) p.1) (Nat.cast_nonneg p.1.factorial))
          (mul_nonneg hC (pow_nonneg hM p.1)))
      have halg : (|s| ^ p.1 / (p.1.factorial : ℝ) * (C * M ^ p.1)) *
          (|t| ^ p.2 / (p.2.factorial : ℝ) * (C * M ^ p.2)) =
          C ^ 2 * (((|s| * M) ^ p.1 / (p.1.factorial : ℝ)) * ((|t| * M) ^ p.2 / (p.2.factorial : ℝ))) := by
        rw [mul_pow, mul_pow]; ring
      linarith
    calc
      ∑ p ∈ Finset.antidiagonal m,
          ‖(((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * (Z ^ p.1) i r) *
            (((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) * (Z ^ p.2) r j)‖
          ≤ ∑ p ∈ Finset.antidiagonal m,
              C ^ 2 * (((|s| * M) ^ p.1 / (p.1.factorial : ℝ)) * ((|t| * M) ^ p.2 / (p.2.factorial : ℝ))) :=
            Finset.sum_le_sum hterm_le
      _ = C ^ 2 * (((|s| * M + |t| * M) ^ m) / (m.factorial : ℝ)) := by
            rw [← Finset.mul_sum, hanti]
      _ = C ^ 2 * ((((|s| + |t|) * M) ^ m) / (m.factorial : ℝ)) := by
            rw [add_mul]
  rw [← Summable.tsum_finsetSum (fun r _ => hsumm_r r)]
  congr 1
  funext m
  rw [Finset.sum_comm]
  have hterm : ∀ p ∈ Finset.antidiagonal m,
      ∑ r : n, (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * (Z ^ p.1) i r) *
        (((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) * (Z ^ p.2) r j) =
      (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * ((t : ℂ) ^ p.2 / (p.2.factorial : ℂ))) *
        (Z ^ m) i j := by
    intro p hp
    have hpm : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
    have hZmul : ∑ r : n, (Z ^ p.1) i r * (Z ^ p.2) r j = (Z ^ m) i j := by
      change (Z ^ p.1 * Z ^ p.2) i j = (Z ^ m) i j
      rw [← pow_add, hpm]
    calc
      ∑ r : n, (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * (Z ^ p.1) i r) *
          (((t : ℂ) ^ p.2 / (p.2.factorial : ℂ)) * (Z ^ p.2) r j)
          = ∑ r : n, (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) *
              ((t : ℂ) ^ p.2 / (p.2.factorial : ℂ))) * ((Z ^ p.1) i r * (Z ^ p.2) r j) := by
            refine Finset.sum_congr rfl fun r _ => by ring
      _ = (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * ((t : ℂ) ^ p.2 / (p.2.factorial : ℂ))) *
            ∑ r : n, (Z ^ p.1) i r * (Z ^ p.2) r j := by
            rw [← Finset.mul_sum]
      _ = (((s : ℂ) ^ p.1 / (p.1.factorial : ℂ)) * ((t : ℂ) ^ p.2 / (p.2.factorial : ℂ))) *
            (Z ^ m) i j := by rw [hZmul]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, complex_exp_antidiagonal]

/-- Unitarity of `matExp Z t` for every skew-Hermitian generator `Zᴴ = -Z` and `t : ℝ`. -/
theorem matExp_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {Z : Matrix n n ℂ} (hZ : Zᴴ = -Z) (t : ℝ) :
    (matExp Z t)ᴴ * matExp Z t = 1 ∧ matExp Z t * (matExp Z t)ᴴ = 1 := by
  have hneg : matExp (-Z) t = matExp Z (-t) := by
    ext i j
    simp only [matExp, Matrix.of_apply]
    congr 1
    funext k
    have hpow_neg : ((-Z) ^ k) i j = (-1 : ℂ) ^ k * (Z ^ k) i j := by
      have h1 : (-Z) ^ k = ((-1 : ℂ) ^ k) • (Z ^ k) := by
        rw [show -Z = (-1 : ℂ) • Z by simp, smul_pow]
      rw [h1, Matrix.smul_apply, smul_eq_mul]
    rw [hpow_neg, Complex.ofReal_neg, neg_pow]
    ring
  have hadj : (matExp Z t)ᴴ = matExp Z (-t) := by
    rw [matExp_conjTranspose, hZ, hneg]
  rw [hadj]
  constructor
  · rw [← matExp_add, neg_add_cancel, matExp_zero]
  · rw [← matExp_add, add_neg_cancel, matExp_zero]

private lemma matExp_hasDerivAt_zero {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (i j : n) :
    HasDerivAt (fun t : ℝ => matExp Z t i j) (Z i j) 0 := by
  set C := max 1 (FreeWordAlgebra.frobNorm (1 : Matrix n n ℂ))
  set M := max 1 (FreeWordAlgebra.frobNorm Z)
  have hC : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
  have hM : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
  set K₀ : ℝ := ∑' k : ℕ, M ^ k / (k.factorial : ℝ)
  have hK₀_nn : 0 ≤ K₀ := tsum_nonneg fun k => div_nonneg (pow_nonneg hM k) (Nat.cast_nonneg _)
  have hrem : ∀ h : ℝ, |h| ≤ 1 →
      ‖matExp Z h i j - (1 : Matrix n n ℂ) i j - (h : ℂ) * Z i j‖ ≤
        |h| ^ 2 * (C * M ^ 2 * K₀) := by
    intro h hh
    have hs : Summable (fun k : ℕ => ((h : ℂ) ^ k / (k.factorial : ℂ)) * (Z ^ k) i j) :=
      (matExp_term_summable Z h i j).of_norm
    have hsplit1 := hs.tsum_eq_zero_add
    have hs1 : Summable (fun k : ℕ => ((h : ℂ) ^ (k + 1) / ((k + 1).factorial : ℂ)) *
        (Z ^ (k + 1)) i j) := (summable_nat_add_iff 1).mpr hs
    have hsplit2 := hs1.tsum_eq_zero_add
    have htail_eq : matExp Z h i j - (1 : Matrix n n ℂ) i j - (h : ℂ) * Z i j =
        ∑' k : ℕ, ((h : ℂ) ^ (k + 2) / ((k + 2).factorial : ℂ)) * (Z ^ (k + 2)) i j := by
      have h0 : matExp Z h i j =
          (1 : Matrix n n ℂ) i j + (h : ℂ) * Z i j +
            ∑' k : ℕ, ((h : ℂ) ^ (k + 2) / ((k + 2).factorial : ℂ)) * (Z ^ (k + 2)) i j := by
        simp only [matExp, Matrix.of_apply]
        rw [hsplit1, hsplit2]
        simp [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, add_assoc]
      rw [h0]; ring
    rw [htail_eq]
    have hnorm_s : Summable (fun k : ℕ =>
        ‖((h : ℂ) ^ (k + 2) / ((k + 2).factorial : ℂ)) * (Z ^ (k + 2)) i j‖) :=
      (summable_nat_add_iff 2).mpr (matExp_term_summable Z h i j)
    have hle1 : ‖∑' k : ℕ, ((h : ℂ) ^ (k + 2) / ((k + 2).factorial : ℂ)) * (Z ^ (k + 2)) i j‖ ≤
        ∑' k : ℕ, ‖((h : ℂ) ^ (k + 2) / ((k + 2).factorial : ℂ)) * (Z ^ (k + 2)) i j‖ :=
      norm_tsum_le_tsum_norm hnorm_s
    have hterm_le : ∀ k : ℕ,
        ‖((h : ℂ) ^ (k + 2) / ((k + 2).factorial : ℂ)) * (Z ^ (k + 2)) i j‖ ≤
          (|h| ^ 2 * (C * M ^ 2)) * (M ^ k / (k.factorial : ℝ)) := by
      intro k
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      have he := le_trans (norm_entry_le_frobNorm (Z ^ (k + 2)) i j) (frobNorm_pow_le Z (k + 2))
      have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
      have hfk_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have hpow_h : |h| ^ (k + 2) ≤ |h| ^ 2 := by
        rw [pow_add]
        have hk1 : |h| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg h) hh
        nlinarith [sq_nonneg |h|]
      have hdiv : |h| ^ (k + 2) / ((k + 2).factorial : ℝ) ≤ |h| ^ 2 / (k.factorial : ℝ) := by
        calc
          |h| ^ (k + 2) / ((k + 2).factorial : ℝ)
              ≤ |h| ^ 2 / ((k + 2).factorial : ℝ) :=
                div_le_div_of_nonneg_right hpow_h (Nat.cast_nonneg _)
          _ ≤ |h| ^ 2 / (k.factorial : ℝ) :=
                div_le_div_of_nonneg_left (sq_nonneg |h|) hfk_pos hfac
      have hstep : |h| ^ (k + 2) / ((k + 2).factorial : ℝ) * ‖(Z ^ (k + 2)) i j‖ ≤
          |h| ^ 2 / (k.factorial : ℝ) * (C * M ^ (k + 2)) :=
        mul_le_mul hdiv he (norm_nonneg _) (div_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      have halg : |h| ^ 2 / (k.factorial : ℝ) * (C * M ^ (k + 2)) =
          (|h| ^ 2 * (C * M ^ 2)) * (M ^ k / (k.factorial : ℝ)) := by
        rw [pow_add]; ring
      linarith
    have hmaj : Summable (fun k : ℕ => (|h| ^ 2 * (C * M ^ 2)) * (M ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial M).mul_left _
    have hle2 := hnorm_s.tsum_le_tsum hterm_le hmaj
    rw [tsum_mul_left, mul_assoc] at hle2
    exact le_trans hle1 hle2
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hzero : matExp Z 0 i j = (1 : Matrix n n ℂ) i j := by rw [matExp_zero]
  simp_rw [hzero]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set B := C * M ^ 2 * K₀
  have hB : 0 ≤ B := by positivity
  set δ := min 1 (ε / (B + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ), self_mem_nhdsWithin] with h hh hne
  have hh_lt : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
  have hh_le1 : |h| ≤ 1 := le_trans hh_lt.le (min_le_left _ _)
  have hh_ne : h ≠ 0 := hne
  have hrem_h := hrem h hh_le1
  have hsmul : h⁻¹ • (matExp Z h i j - (1 : Matrix n n ℂ) i j) - Z i j =
      (h : ℂ)⁻¹ * (matExp Z h i j - (1 : Matrix n n ℂ) i j - (h : ℂ) * Z i j) := by
    rw [Complex.real_smul, Complex.ofReal_inv]
    have hc_ne : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh_ne
    field_simp [hc_ne]
  rw [dist_eq_norm, zero_add, hsmul, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  have h1 : |h|⁻¹ * ‖matExp Z h i j - (1 : Matrix n n ℂ) i j - (h : ℂ) * Z i j‖ ≤
      |h| * B := by
    have hmul := mul_le_mul_of_nonneg_left hrem_h (inv_nonneg.mpr (abs_nonneg h))
    have hsimp : |h|⁻¹ * (|h| ^ 2 * B) = |h| * B := by
      have habs : |h| ≠ 0 := abs_ne_zero.mpr hh_ne
      field_simp [habs]
    linarith
  have h2 : |h| < ε / (B + 1) := lt_of_lt_of_le hh_lt (min_le_right _ _)
  have h3 : |h| * (B + 1) < ε := (lt_div_iff₀ (by linarith)).mp h2
  nlinarith [abs_nonneg h]

/-- Exact entrywise derivative of the matrix exponential geodesic at every `s : ℝ`:
`d/dt (matExp Z t) = Z * matExp Z s`. -/
theorem matExp_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (s : ℝ) (i j : n) :
    HasDerivAt (fun t : ℝ => matExp Z t i j) ((Z * matExp Z s) i j) s := by
  have hshift : (fun t : ℝ => matExp Z t i j) =
      fun t : ℝ => ∑ r : n, matExp Z (t - s) i r * matExp Z s r j := by
    funext t
    have h1 : matExp Z t = matExp Z (t - s) * matExp Z s := by
      rw [← matExp_add, sub_add_cancel]
    rw [h1, Matrix.mul_apply]
  rw [hshift]
  have hterm : ∀ r : n,
      HasDerivAt (fun t : ℝ => matExp Z (t - s) i r * matExp Z s r j)
        (Z i r * matExp Z s r j) s := by
    intro r
    have hsub : HasDerivAt (fun t : ℝ => t - s) 1 s := (hasDerivAt_id s).sub_const s
    have h0' : HasDerivAt (fun t : ℝ => matExp Z t i r) (Z i r) (s - s) := by
      simpa [sub_self] using matExp_hasDerivAt_zero Z i r
    have h0 : HasDerivAt (fun t : ℝ => matExp Z (t - s) i r) (Z i r) s := by
      have hc : HasDerivAt ((fun t : ℝ => matExp Z t i r) ∘ (fun t : ℝ => t - s))
          ((1 : ℝ) • Z i r) s := h0'.scomp s hsub
      simpa [Function.comp] using hc
    exact h0.mul_const (matExp Z s r j)
  simpa [Matrix.mul_apply] using HasDerivAt.fun_sum fun r _ => hterm r

/-- Concrete matrix second-order Taylor bound along the actual matrix exponential geodesic
`K(t) = matExp Z t * U₀` (`Zᴴ = -Z`, `U₀` unitary): eliminates the abstract geodesic curve
hypothesis `K` from `conjugation_geodesic_taylor_bound` (Sections 5.1 & 5.3). -/
theorem concrete_matExp_geodesic_taylor {n : Type*} [Fintype n] [DecidableEq n]
    {A B Z U₀ : Matrix n n ℂ} (t : ℝ)
    (hZ : Zᴴ = -Z) (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1) :
    let K : ℝ → Matrix n n ℂ := fun s => matExp Z s * U₀
    |((A * (K t * B * (K t)ᴴ)).trace).re -
      ((A * (U₀ * B * U₀ᴴ)).trace).re -
      t * ((A * (Z * (U₀ * B * U₀ᴴ) - (U₀ * B * U₀ᴴ) * Z)).trace).re| ≤
      2 * FreeWordAlgebra.frobNorm A * FreeWordAlgebra.frobNorm B *
        FreeWordAlgebra.frobNorm Z ^ 2 * t ^ 2 := by
  intro K
  have hK0 : K 0 = U₀ := by simp [K, matExp_zero]
  have hU : ∀ s, (K s)ᴴ * K s = 1 ∧ K s * (K s)ᴴ = 1 := by
    intro s
    obtain ⟨h1, h2⟩ := matExp_unitary hZ s
    constructor
    · simp only [K, Matrix.conjTranspose_mul]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (matExp Z s)ᴴ, h1, Matrix.one_mul, hU₀1]
    · simp only [K, Matrix.conjTranspose_mul]
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc U₀, hU₀2, Matrix.one_mul, h2]
  have hKderiv : ∀ s i j, HasDerivAt (fun r => K r i j) ((Z * K s) i j) s := by
    intro s i j
    simp only [K, Matrix.mul_apply]
    have h1 : HasDerivAt (fun r => ∑ k : n, matExp Z r i k * U₀ k j)
        (∑ k : n, (Z * matExp Z s) i k * U₀ k j) s :=
      HasDerivAt.fun_sum fun k _ => (matExp_hasDerivAt Z s i k).mul_const (U₀ k j)
    have hval : ∑ k : n, (Z * matExp Z s) i k * U₀ k j = (Z * (matExp Z s * U₀)) i j := by
      change ((Z * matExp Z s) * U₀) i j = (Z * (matExp Z s * U₀)) i j
      rw [Matrix.mul_assoc]
    rwa [hval] at h1
  have hres := WordConvolution.conjugation_geodesic_taylor_bound
    (K := K) (A := A) (B := B) (Z := Z) t hZ hU hKderiv
  rw [hK0] at hres
  exact hres

/-- Concrete deformed global lower bound along the actual matrix exponential geodesic
`K(t) = matExp Z t * U₀`: instantiates `global_lower_bound_from_geodesic_taylor` with the
explicit Frobenius Hessian bound `M = 4 ‖A‖_F ‖B‖_F ‖Z‖_F²` (Section 5.3). -/
theorem concrete_deformed_geodesic_coercivity {n : Type*} [Fintype n] [DecidableEq n]
    {A B Z U₀ : Matrix n n ℂ} {t c₀ : ℝ}
    (hZ : Zᴴ = -Z) (hU₀1 : U₀ᴴ * U₀ = 1) (hU₀2 : U₀ * U₀ᴴ = 1)
    (h0 : c₀ ≤ ((A * (U₀ * B * U₀ᴴ)).trace).re)
    (hgrad : ((A * (Z * (U₀ * B * U₀ᴴ) - (U₀ * B * U₀ᴴ) * Z)).trace).re = 0) :
    let K : ℝ → Matrix n n ℂ := fun s => matExp Z s * U₀
    c₀ - 2 * FreeWordAlgebra.frobNorm A * FreeWordAlgebra.frobNorm B *
        FreeWordAlgebra.frobNorm Z ^ 2 * t ^ 2 ≤
      ((A * (K t * B * (K t)ᴴ)).trace).re := by
  intro K
  have htay := concrete_matExp_geodesic_taylor (A := A) (B := B) (Z := Z) (U₀ := U₀) t hZ hU₀1 hU₀2
  dsimp only at htay
  rw [hgrad, mul_zero, sub_zero] at htay
  have hlow := (abs_le.mp htay).1
  linarith

/-!
## Part 3: Concrete Inductive-Limit UHF `*-`Algebra, Faithful Tracial State & GNS Bridge
-/

/-- A concrete UHF matrix-algebra tower `M_{d_0}(ℂ) ↪ M_{d_1}(ℂ) ↪ ...` with `d_j ∣ d_{j+1}`
(Sections 6 & 7). -/
structure UHFTower where
  d : ℕ → ℕ
  d_pos : ∀ j, 0 < d j
  d_dvd : ∀ j, d j ∣ d (j + 1)

/-- The multiplicity factor `q_j = d_{j+1} / d_j` at step `j` of a `UHFTower`. -/
def UHFTower.stepFactor (T : UHFTower) (j : ℕ) : ℕ := T.d (j + 1) / T.d j

private lemma uhfTower_mul_stepFactor (T : UHFTower) (j : ℕ) :
    T.d j * T.stepFactor j = T.d (j + 1) :=
  Nat.mul_div_cancel' (T.d_dvd j)

private lemma uhfTower_stepFactor_pos (T : UHFTower) (j : ℕ) : 0 < T.stepFactor j := by
  have h := uhfTower_mul_stepFactor T j
  have hpos := T.d_pos (j + 1)
  by_contra h0
  push Not at h0
  have hz : T.stepFactor j = 0 := Nat.eq_zero_of_le_zero h0
  rw [hz, mul_zero] at h
  omega

/-- An element of the inductive-limit UHF `*-`algebra represented at a finite stage `stage`. -/
structure UHFElement (T : UHFTower) where
  stage : ℕ
  mat : Matrix (Fin (T.d stage)) (Fin (T.d stage)) ℂ

/-- The unit element of the UHF inductive limit at stage `k`. -/
def uhfOne (T : UHFTower) (k : ℕ) : UHFElement T :=
  ⟨k, (1 : Matrix (Fin (T.d k)) (Fin (T.d k)) ℂ)⟩

/-- One-step connecting `*-`embedding `M_{d_k}(ℂ) ↪ M_{d_{k+1}}(ℂ)` via `blockEmbed`. -/
def uhfEmbedOneStep {T : UHFTower} (x : UHFElement T) : UHFElement T :=
  let e : Fin (T.d x.stage) × Fin (T.stepFactor x.stage) ≃ Fin (T.d (x.stage + 1)) :=
    finProdFinEquiv.trans (finCongr (uhfTower_mul_stepFactor T x.stage))
  ⟨x.stage + 1, Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)⟩

/-- The canonical normalized tracial state `τ_UHF` on the inductive-limit UHF `*-`algebra. -/
noncomputable def uhfTrace {T : UHFTower} (x : UHFElement T) : ℂ :=
  normTrace x.mat

/-- Stage invariance of the UHF tracial state under the connecting `*-`embedding:
`τ_UHF(ι(x)) = τ_UHF(x)` (Section 6). -/
theorem uhfTrace_embedOneStep {T : UHFTower} (x : UHFElement T) :
    uhfTrace (uhfEmbedOneStep x) = uhfTrace x := by
  unfold uhfTrace uhfEmbedOneStep normTrace
  let e : Fin (T.d x.stage) × Fin (T.stepFactor x.stage) ≃ Fin (T.d (x.stage + 1)) :=
    finProdFinEquiv.trans (finCongr (uhfTower_mul_stepFactor T x.stage))
  have hcard : Fintype.card (Fin (T.d (x.stage + 1))) =
      Fintype.card (Fin (T.d x.stage) × Fin (T.stepFactor x.stage)) := by
    simp [Fintype.card_prod, uhfTower_mul_stepFactor T x.stage]
  have htr : Matrix.trace (Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)) =
      Matrix.trace (blockEmbed (T.stepFactor x.stage) x.mat) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
    exact Fintype.sum_equiv e.symm _ _ fun _ => rfl
  change ((Fintype.card (Fin (T.d (x.stage + 1))) : ℂ)⁻¹) *
      Matrix.trace (Matrix.reindex e e (blockEmbed (T.stepFactor x.stage) x.mat)) =
    ((Fintype.card (Fin (T.d x.stage)) : ℂ)⁻¹) * Matrix.trace x.mat
  rw [htr, hcard]
  exact blockEmbed_normTrace (uhfTower_stepFactor_pos T x.stage) x.mat

/-- Normalization of the UHF tracial state: `τ_UHF(1) = 1`. -/
theorem uhfTrace_one (T : UHFTower) (k : ℕ) :
    uhfTrace (uhfOne T k) = 1 := by
  unfold uhfTrace uhfOne normTrace
  rw [Matrix.trace_one, Fintype.card_fin]
  have hne : ((T.d k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (T.d_pos k).ne'
  exact inv_mul_cancel₀ hne

/-- Traciality of `normTrace` at every finite UHF stage: `τ(A B) = τ(B A)`. -/
theorem uhfTrace_mul_comm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    normTrace (A * B) = normTrace (B * A) := by
  unfold normTrace
  rw [Matrix.trace_mul_comm]

/-- Positivity of the UHF tracial state: `0 ≤ Re τ(Aᴴ A)`. -/
theorem uhfTrace_star_mul_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ (normTrace (Aᴴ * A)).re := by
  unfold normTrace
  rw [show (((Fintype.card n : ℂ)⁻¹) * (Aᴴ * A).trace).re =
      (Fintype.card n : ℝ)⁻¹ * ((Aᴴ * A).trace).re by
        rw [show ((Fintype.card n : ℂ)⁻¹) = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
          Complex.re_ofReal_mul]]
  rw [frobNormSq_eq_re_trace]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg A)

/-- Strict faithfulness of the UHF tracial state on every finite stage `M_m(ℂ)` (`m > 0`):
`Re τ(Aᴴ A) = 0 ↔ A = 0` (Section 6: faithful GNS representation). -/
theorem uhfTrace_faithful {m : ℕ} (hm : 0 < m) (A : Matrix (Fin m) (Fin m) ℂ) :
    (normTrace (Aᴴ * A)).re = 0 ↔ A = 0 := by
  unfold normTrace
  rw [Fintype.card_fin]
  have hre : (((m : ℂ)⁻¹) * (Aᴴ * A).trace).re = (m : ℝ)⁻¹ * frobNormSq A := by
    rw [show ((m : ℂ)⁻¹) = (((m : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul, frobNormSq_eq_re_trace]
  rw [hre]
  have hm_ne : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hm.ne')
  rw [mul_eq_zero, or_iff_right hm_ne]
  exact frobNormSq_eq_zero_iff A

/-- Normalized squared Frobenius (GNS `L²(τ)`) norm `‖A‖_{2,τ}² = (1 / |n|) ‖A‖_F²`. -/
noncomputable def normFrobNormSq {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  ((Fintype.card n : ℝ)⁻¹) * frobNormSq A

/-- GNS Hilbert-space Cauchy–Schwarz inequality for the normalized UHF trace:
`|Re τ(Aᴴ B)|² ≤ ‖A‖_{2,τ}² ‖B‖_{2,τ}²` (Section 6). -/
theorem uhfGNS_cauchy_schwarz {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    ((normTrace (Aᴴ * B)).re) ^ 2 ≤ normFrobNormSq A * normFrobNormSq B := by
  unfold normTrace normFrobNormSq
  have hre : (((Fintype.card n : ℂ)⁻¹) * (Aᴴ * B).trace).re =
      (Fintype.card n : ℝ)⁻¹ * ((Aᴴ * B).trace).re := by
    rw [show ((Fintype.card n : ℂ)⁻¹) = (((Fintype.card n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  rw [hre]
  have hcs := hilbert_schmidt_cauchy_schwarz A B
  have hre_le : ((Aᴴ * B).trace).re ^ 2 ≤ Complex.normSq (Aᴴ * B).trace := by
    rw [Complex.normSq_apply]
    nlinarith [sq_nonneg ((Aᴴ * B).trace).im]
  have hinv_sq : ((Fintype.card n : ℝ)⁻¹) ^ 2 * ((Aᴴ * B).trace).re ^ 2 ≤
      ((Fintype.card n : ℝ)⁻¹) ^ 2 * (frobNormSq A * frobNormSq B) :=
    mul_le_mul_of_nonneg_left (le_trans hre_le hcs) (sq_nonneg _)
  nlinarith

/-- Unitary invariance of the GNS `L²(τ)` norm at every UHF stage:
`‖U A Uᴴ‖_{2,τ}² = ‖A‖_{2,τ}²`. -/
theorem uhfGNS_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U A : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (_hU2 : U * Uᴴ = 1) :
    normFrobNormSq (U * A * Uᴴ) = normFrobNormSq A := by
  unfold normFrobNormSq
  congr 1
  rw [← frobNormSq_eq_re_trace, ← frobNormSq_eq_re_trace]
  congr 1
  have h1 : (U * A * Uᴴ)ᴴ * (U * A * Uᴴ) = U * (Aᴴ * A) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      U * (Aᴴ * Uᴴ) * (U * A * Uᴴ)
          = U * Aᴴ * (Uᴴ * U) * A * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * Aᴴ * 1 * A * Uᴴ := by rw [hU1]
      _ = U * (Aᴴ * A) * Uᴴ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU1, Matrix.one_mul]

/-- End-to-end inductive-limit UHF attainment theorem (Theorem 2):
for any unbounded UHF tower `T` divisible by `m₀ > 0` (`T.d j = m₀ * h j`), if rational cycle
edge weights `c_i` with `∑ k_i c_i = 1` are realized by idempotent UHF elements `p_i : UHFElement T`
with `uhfTrace (p_i) = c_i / m₀`, then there exists a finite stage `J` with `h J ∈ S` and
`gcd(k) ∣ h J`. -/
theorem uhf_inductive_limit_attainment_theorem {r m0 : ℕ} (hm0 : 0 < m0)
    (T : UHFTower) (h : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * h j)
    (hunb : ∀ M, ∃ j, M ≤ h j)
    (k : Fin r → ℕ) (hpos_k : ∃ i : Fin r, 0 < k i)
    (c : Fin r → ℚ) (hsum : ∑ i : Fin r, (k i : ℚ) * c i = 1)
    (hproj : ∀ i : Fin r, ∃ p : UHFElement T,
      p.mat * p.mat = p.mat ∧ (m0 : ℂ) * uhfTrace p = (c i : ℂ)) :
    let G : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (G : Set ℕ)
    (∃ J, h J ∈ S) ∧ (∃ J, G.gcd id ∣ h J) := by
  have hpos_h : ∀ j, 0 < h j := by
    intro j
    have hd := T.d_pos j
    rw [hd_eq j] at hd
    exact Nat.pos_of_mul_pos_left hd
  have htower_h : ∀ j, h j ∣ h (j + 1) := by
    intro j
    have hd := T.d_dvd j
    rw [hd_eq j, hd_eq (j + 1)] at hd
    exact (Nat.mul_dvd_mul_iff_left hm0).mp hd
  have hproj_mat : ∀ i : Fin r, ∃ (j : ℕ) (P : Matrix (Fin (m0 * h j)) (Fin (m0 * h j)) ℂ),
      P * P = P ∧ (m0 * h j : ℂ) * normTrace P = (h j : ℂ) * (c i : ℂ) := by
    intro i
    rcases hproj i with ⟨p, hp_idem, hp_tr⟩
    refine ⟨p.stage,
      Matrix.reindex (finCongr (hd_eq p.stage)) (finCongr (hd_eq p.stage)) p.mat, ?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      have hmul := Fintype.sum_equiv (finCongr (hd_eq p.stage)).symm
        (fun x => p.mat ((finCongr (hd_eq p.stage)).symm a) ((finCongr (hd_eq p.stage)).symm x) *
          p.mat ((finCongr (hd_eq p.stage)).symm x) ((finCongr (hd_eq p.stage)).symm b))
        (fun y => p.mat ((finCongr (hd_eq p.stage)).symm a) y *
          p.mat y ((finCongr (hd_eq p.stage)).symm b))
        (fun _ => rfl)
      rw [hmul]
      change (p.mat * p.mat) ((finCongr (hd_eq p.stage)).symm a) ((finCongr (hd_eq p.stage)).symm b) = _
      rw [hp_idem]
    · have hnt : normTrace (Matrix.reindex (finCongr (hd_eq p.stage))
          (finCongr (hd_eq p.stage)) p.mat) = uhfTrace p := by
        unfold uhfTrace normTrace
        have hcard : Fintype.card (Fin (m0 * h p.stage)) = Fintype.card (Fin (T.d p.stage)) := by
          simp [hd_eq p.stage]
        have htr : Matrix.trace (Matrix.reindex (finCongr (hd_eq p.stage))
            (finCongr (hd_eq p.stage)) p.mat) = Matrix.trace p.mat := by
          simp only [Matrix.trace, Matrix.diag, Matrix.reindex_apply, Matrix.submatrix_apply]
          exact Fintype.sum_equiv (finCongr (hd_eq p.stage)).symm _ _ fun _ => rfl
        rw [hcard, htr]
      rw [hnt]
      have hmul : (m0 * h p.stage : ℂ) * uhfTrace p = (h p.stage : ℂ) * ((m0 : ℂ) * uhfTrace p) := by
        ring
      rw [hmul, hp_tr]
  exact uhf_exact_attainment_from_quantized_projections hm0 h hpos_h htower_h hunb k hpos_k c hsum hproj_mat

end NormalOrbitMonoids.ExplicitFixedPoint
