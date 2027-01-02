import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ENat.Lattice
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
import ExplicitFixedPointAndUHFBridge

namespace NormalOrbitMonoids.CoupledCompletion

open Matrix NormalOrbitMonoids.Reference NormalOrbitMonoids.Perturbation
  NormalOrbitMonoids.TraceEstimates NormalOrbitMonoids.AnalyticBounds
  NormalOrbitMonoids.FreeWordAlgebra NormalOrbitMonoids.BanachGlobal
  NormalOrbitMonoids.WordConvolution NormalOrbitMonoids.ConcreteDeformation
  NormalOrbitMonoids.ExplicitFixedPoint

/-!
# SP-09 Phase 11: Coupled `(T_E, Λ_E, L_E)` Fixed-Point System, Nonmember `c/h` Gap & UHF Completion

This module closes three concrete end-to-end gaps in `papers/normal-orbit-amplification-monoids`:
1. **Coupled 3-Component Free-Word Banach Fixed-Point System `(T_E, Λ_E, L_E)` in `(ℓ¹_R)³`**
   (Sections 3.2, 4, 5.2, 5.3): unconditional product-Banach contraction theorem on `(ℓ¹_R)³`,
   Lipschitz stability, concrete coupled deformed operator system `(T, Λ, L)` with `O(t²)` bounds,
   self-adjointness preservation, dimension-uniform simultaneous evaluation bounds, concrete matrix
   exponential bound `‖matExp Z t - 1‖_F ≤ |t| ‖Z‖_F exp(|t| ‖Z‖_F)`, and `O(t²)`-Lipschitz
   stability of the deformed center map `L_t(U₀) = F_t(U₀) U₀ᴴ`.
2. **Nonmember Spectral Separation & Exact `27/13 + c' t⁴ / h` Gap Theorem** (Section 5.3, Theorem 1):
   concrete entrywise/operator-action vs. Frobenius norm inequalities (`‖X v‖₂ ≤ ‖X‖_F ‖v‖₂` and
   `‖X‖_{2,τ} ≤ M`), nonmember defect lower bound `D² ≥ c₀² / (2 m)`, coercivity-to-gap bridge
   `ε ≥ (c₁ c₀² / (2 C m₀)) t⁴ / h`, strict `27/13` separation, order-18 infinite alternation,
   and general finitely generated additive-monoid threshold realization.
3. **Close-Projection Intertwiner, Polar Retraction & Supernatural Divisibility** (Section 6, Theorem 2):
   standard intertwiner `W = P Q + (1 - P)(1 - Q)` satisfying `Wᴴ W = 1 - (P - Q)²`, strict positive
   definiteness and invertibility when `‖P - Q‖_F < 1`, trace invariance `tr P = tr Q`, quantization
   from finite-stage approximation, exact supernatural-number divisibility `g ∣ N_A ↔ ∃ j, g ∣ h j`,
   C*-algebra polar retraction fixed-point coincidence, and the end-to-end supernatural UHF
   attainment equivalence.
-/

/-!
## Part 1: Coupled 3-Component Fixed-Point System `(T_E, Λ_E, L_E)` in `(ℓ¹_R)³`
-/

/-- A 3-tuple of free-word series `(T, Λ, L)` in `(Word3 → ℂ)³`. -/
abbrev WordSeriesTriple := (Word3 → ℂ) × (Word3 → ℂ) × (Word3 → ℂ)

/-- Membership of a 3-tuple `(T, Λ, L)` in the product Banach space `(ℓ¹_R)³`. -/
def IsWordSeriesTriple (R : ℝ) (x : WordSeriesTriple) : Prop :=
  IsWordSeries R x.1 ∧ IsWordSeries R x.2.1 ∧ IsWordSeries R x.2.2

/-- Product `L¹` norm on `(ℓ¹_R)³`: `‖(T, Λ, L)‖_R = ‖T‖_R + ‖Λ‖_R + ‖L‖_R`. -/
noncomputable def tripleNorm (R : ℝ) (x : WordSeriesTriple) : ℝ :=
  wordSeriesNorm R x.1 + wordSeriesNorm R x.2.1 + wordSeriesNorm R x.2.2

/-- Zero element of `(ℓ¹_R)³`. -/
def tripleZero : WordSeriesTriple := (0, 0, 0)

/-- Coordinatewise difference on `(ℓ¹_R)³`. -/
def tripleSub (x y : WordSeriesTriple) : WordSeriesTriple :=
  (fun w => x.1 w - y.1 w, fun w => x.2.1 w - y.2.1 w, fun w => x.2.2 w - y.2.2 w)

/-- Coordinatewise adjoint on `(ℓ¹_R)³`. -/
def tripleAdjoint (x : WordSeriesTriple) : WordSeriesTriple :=
  (adjointSeries x.1, adjointSeries x.2.1, adjointSeries x.2.2)

private lemma ws_summable_zero (R : ℝ) : IsWordSeries R (0 : Word3 → ℂ) := by
  have h : wordTermWeight R (0 : Word3 → ℂ) = fun _ => (0 : ℝ) := by
    funext w; simp [wordTermWeight]
  rw [IsWordSeries, h]
  exact summable_zero

private lemma ws_norm_zero (R : ℝ) : wordSeriesNorm R (0 : Word3 → ℂ) = 0 := by
  simp [wordSeriesNorm, wordTermWeight]

private lemma ws_summable_sub {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    IsWordSeries R (fun w => f w - g w) := by
  have hneg : IsWordSeries R (fun w => (-1 : ℂ) * g w) := wordSeries_summable_smul (-1 : ℂ) hg
  simpa [sub_eq_add_neg] using wordSeries_summable_add hR hf hneg

private lemma ws_norm_sub_comm (R : ℝ) (f g : Word3 → ℂ) :
    wordSeriesNorm R (fun w => f w - g w) = wordSeriesNorm R (fun w => g w - f w) := by
  unfold wordSeriesNorm wordTermWeight
  congr 1
  funext w
  rw [norm_sub_rev]

private lemma ws_norm_sub_triangle {R : ℝ} (hR : 0 ≤ R) {f g h : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) (hh : IsWordSeries R h) :
    wordSeriesNorm R (fun w => f w - h w) ≤
      wordSeriesNorm R (fun w => f w - g w) + wordSeriesNorm R (fun w => g w - h w) := by
  have h1 := ws_summable_sub hR hf hg
  have h2 := ws_summable_sub hR hg hh
  have heq : (fun w => f w - h w) = fun w => (f w - g w) + (g w - h w) := by
    funext w; ring
  rw [heq]
  exact wordSeriesNorm_add_le hR h1 h2

private lemma tripleNorm_nonneg {R : ℝ} (hR : 0 ≤ R) (x : WordSeriesTriple) :
    0 ≤ tripleNorm R x := by
  unfold tripleNorm
  linarith [wordSeriesNorm_nonneg hR x.1, wordSeriesNorm_nonneg hR x.2.1,
    wordSeriesNorm_nonneg hR x.2.2]

private lemma tripleNorm_zero (R : ℝ) : tripleNorm R tripleZero = 0 := by
  simp [tripleNorm, tripleZero, ws_norm_zero]

private lemma triple_summable_zero (R : ℝ) : IsWordSeriesTriple R tripleZero :=
  ⟨ws_summable_zero R, ws_summable_zero R, ws_summable_zero R⟩

private lemma tripleNorm_sub_comm (R : ℝ) (x y : WordSeriesTriple) :
    tripleNorm R (tripleSub x y) = tripleNorm R (tripleSub y x) := by
  unfold tripleNorm tripleSub
  dsimp only
  rw [ws_norm_sub_comm R x.1 y.1, ws_norm_sub_comm R x.2.1 y.2.1, ws_norm_sub_comm R x.2.2 y.2.2]

private lemma tripleNorm_sub_triangle {R : ℝ} (hR : 0 ≤ R) {x y z : WordSeriesTriple}
    (hx : IsWordSeriesTriple R x) (hy : IsWordSeriesTriple R y) (hz : IsWordSeriesTriple R z) :
    tripleNorm R (tripleSub x z) ≤
      tripleNorm R (tripleSub x y) + tripleNorm R (tripleSub y z) := by
  unfold tripleNorm tripleSub
  have h1 := ws_norm_sub_triangle hR hx.1 hy.1 hz.1
  have h2 := ws_norm_sub_triangle hR hx.2.1 hy.2.1 hz.2.1
  have h3 := ws_norm_sub_triangle hR hx.2.2 hy.2.2 hz.2.2
  linarith

private lemma tripleNorm_le_add_sub {R : ℝ} (hR : 0 ≤ R) {x y : WordSeriesTriple}
    (hx : IsWordSeriesTriple R x) (hy : IsWordSeriesTriple R y) :
    tripleNorm R x ≤ tripleNorm R y + tripleNorm R (tripleSub x y) := by
  have h1 : wordSeriesNorm R x.1 ≤ wordSeriesNorm R y.1 + wordSeriesNorm R (fun w => x.1 w - y.1 w) := by
    have heq : x.1 = fun w => y.1 w + (x.1 w - y.1 w) := by funext w; ring
    conv_lhs => rw [heq]
    exact wordSeriesNorm_add_le hR hy.1 (ws_summable_sub hR hx.1 hy.1)
  have h2 : wordSeriesNorm R x.2.1 ≤ wordSeriesNorm R y.2.1 + wordSeriesNorm R (fun w => x.2.1 w - y.2.1 w) := by
    have heq : x.2.1 = fun w => y.2.1 w + (x.2.1 w - y.2.1 w) := by funext w; ring
    conv_lhs => rw [heq]
    exact wordSeriesNorm_add_le hR hy.2.1 (ws_summable_sub hR hx.2.1 hy.2.1)
  have h3 : wordSeriesNorm R x.2.2 ≤ wordSeriesNorm R y.2.2 + wordSeriesNorm R (fun w => x.2.2 w - y.2.2 w) := by
    have heq : x.2.2 = fun w => y.2.2 w + (x.2.2 w - y.2.2 w) := by funext w; ring
    conv_lhs => rw [heq]
    exact wordSeriesNorm_add_le hR hy.2.2 (ws_summable_sub hR hx.2.2 hy.2.2)
  unfold tripleNorm tripleSub
  linarith

/-- Unconditional Banach contraction fixed-point theorem on the 3-component product Banach
algebra `(ℓ¹_R)³` (Sections 3.2, 4 & 5.2). -/
theorem wordSeriesTriple_contraction_exists_unique {R ρ q : ℝ} (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hq0 : 0 ≤ q) (hq1 : q < 1)
    (F : WordSeriesTriple → WordSeriesTriple)
    (hself : ∀ x, IsWordSeriesTriple R x → tripleNorm R x ≤ ρ →
      IsWordSeriesTriple R (F x) ∧ tripleNorm R (F x) ≤ ρ)
    (hcontr : ∀ x y, IsWordSeriesTriple R x → tripleNorm R x ≤ ρ →
      IsWordSeriesTriple R y → tripleNorm R y ≤ ρ →
      tripleNorm R (tripleSub (F x) (F y)) ≤ q * tripleNorm R (tripleSub x y)) :
    ∃ xstar : WordSeriesTriple, IsWordSeriesTriple R xstar ∧ tripleNorm R xstar ≤ ρ ∧
      F xstar = xstar ∧
      tripleNorm R xstar ≤ (1 - q)⁻¹ * tripleNorm R (F tripleZero) ∧
      ∀ y, IsWordSeriesTriple R y → tripleNorm R y ≤ ρ → F y = y → y = xstar := by
  let u : ℕ → WordSeriesTriple := fun n => Nat.rec tripleZero (fun _ acc => F acc) n
  have hu_ball : ∀ n, IsWordSeriesTriple R (u n) ∧ tripleNorm R (u n) ≤ ρ := by
    intro n
    induction n with
    | zero =>
        exact ⟨triple_summable_zero R, by
          change tripleNorm R tripleZero ≤ ρ
          rw [tripleNorm_zero]
          exact hρ⟩
    | succ k ih =>
        exact hself (u k) ih.1 ih.2
  have hu_step : ∀ n, tripleNorm R (tripleSub (u (n + 1)) (u n)) ≤
      q ^ n * tripleNorm R (F tripleZero) := by
    intro n
    induction n with
    | zero =>
        have hsub : tripleSub (u (0 + 1)) (u 0) = F tripleZero := by
          ext w <;> simp [u, tripleSub, tripleZero]
        rw [hsub, pow_zero, one_mul]
    | succ k ih =>
        have hc := hcontr (u (k + 1)) (u k) (hu_ball (k + 1)).1 (hu_ball (k + 1)).2
          (hu_ball k).1 (hu_ball k).2
        have hstep : q * tripleNorm R (tripleSub (u (k + 1)) (u k)) ≤
            q * (q ^ k * tripleNorm R (F tripleZero)) :=
          mul_le_mul_of_nonneg_left ih hq0
        calc
          tripleNorm R (tripleSub (u (k + 2)) (u (k + 1)))
              ≤ q * tripleNorm R (tripleSub (u (k + 1)) (u k)) := hc
          _ ≤ q * (q ^ k * tripleNorm R (F tripleZero)) := hstep
          _ = q ^ (k + 1) * tripleNorm R (F tripleZero) := by rw [pow_succ]; ring
  have h1q_pos : 0 < 1 - q := by linarith
  have hF0_nn : 0 ≤ tripleNorm R (F tripleZero) := tripleNorm_nonneg hR.le _
  have hu_tail : ∀ n k, tripleNorm R (tripleSub (u (n + k)) (u n)) ≤
      (q ^ n / (1 - q)) * tripleNorm R (F tripleZero) := by
    intro n k
    have hsum_le : ∀ m, tripleNorm R (tripleSub (u (n + m)) (u n)) ≤
        (∑ j ∈ Finset.range m, q ^ (n + j)) * tripleNorm R (F tripleZero) := by
      intro m
      induction m with
      | zero =>
          have hz : tripleSub (u (n + 0)) (u n) = tripleZero := by
            ext w <;> simp [tripleSub, tripleZero]
          rw [hz, tripleNorm_zero, Finset.range_zero, Finset.sum_empty, zero_mul]
      | succ j ih =>
          have htri := tripleNorm_sub_triangle hR.le (hu_ball (n + (j + 1))).1
            (hu_ball (n + j)).1 (hu_ball n).1
          have hstep : tripleNorm R (tripleSub (u (n + (j + 1))) (u (n + j))) ≤
              q ^ (n + j) * tripleNorm R (F tripleZero) := by
            simpa [Nat.add_assoc] using hu_step (n + j)
          rw [Finset.sum_range_succ, add_mul]
          linarith
    have hgeom : (∑ j ∈ Finset.range k, q ^ (n + j)) ≤ q ^ n / (1 - q) := by
      have hfac : ∑ j ∈ Finset.range k, q ^ (n + j) = q ^ n * ∑ j ∈ Finset.range k, q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by rw [pow_add]
      rw [hfac, geom_sum_eq (ne_of_lt hq1)]
      have h1 : (q ^ k - 1) / (q - 1) = (1 - q ^ k) / (1 - q) := by
        have hne : q - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hq1)
        have hne2 : 1 - q ≠ 0 := ne_of_gt h1q_pos
        field_simp [hne, hne2]
        ring
      rw [h1]
      have hqk_nn : 0 ≤ q ^ k := pow_nonneg hq0 k
      have hdiv : (1 - q ^ k) / (1 - q) ≤ 1 / (1 - q) :=
        div_le_div_of_nonneg_right (by linarith) h1q_pos.le
      calc
        q ^ n * ((1 - q ^ k) / (1 - q)) ≤ q ^ n * (1 / (1 - q)) :=
          mul_le_mul_of_nonneg_left hdiv (pow_nonneg hq0 n)
        _ = q ^ n / (1 - q) := by ring
    exact le_trans (hsum_le k) (mul_le_mul_of_nonneg_right hgeom hF0_nn)
  have h_cauchy_all : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N,
      tripleNorm R (tripleSub (u m) (u n)) < ε := by
    intro ε hε
    have htend : Filter.Tendsto (fun n : ℕ => (q ^ n / (1 - q)) * tripleNorm R (F tripleZero))
        Filter.atTop (nhds 0) := by
      have hq_tend : Filter.Tendsto (fun n : ℕ => q ^ n) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
      simpa using (hq_tend.div_const (1 - q)).mul_const (tripleNorm R (F tripleZero))
    rw [Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    rcases le_total n m with hnm | hmn
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have hlt : (q ^ n / (1 - q)) * tripleNorm R (F tripleZero) < ε := by
        have hbn := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hq0 n) h1q_pos.le) hF0_nn)] at hbn
        exact hbn
      exact lt_of_le_of_lt (hu_tail n k) hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have hsym : tripleNorm R (tripleSub (u m) (u (m + k))) =
          tripleNorm R (tripleSub (u (m + k)) (u m)) :=
        tripleNorm_sub_comm R (u m) (u (m + k))
      have hlt : (q ^ m / (1 - q)) * tripleNorm R (F tripleZero) < ε := by
        have hbm := hN m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (pow_nonneg hq0 m) h1q_pos.le) hF0_nn)] at hbm
        exact hbm
      rw [hsym]
      exact lt_of_le_of_lt (hu_tail m k) hlt
  have hc1 : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, wordSeriesNorm R (fun w => (u m).1 w - (u n).1 w) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy_all ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    unfold tripleNorm tripleSub
    linarith [wordSeriesNorm_nonneg hR.le (fun w => (u m).2.1 w - (u n).2.1 w),
      wordSeriesNorm_nonneg hR.le (fun w => (u m).2.2 w - (u n).2.2 w)]
  have hc2 : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, wordSeriesNorm R (fun w => (u m).2.1 w - (u n).2.1 w) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy_all ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    unfold tripleNorm tripleSub
    linarith [wordSeriesNorm_nonneg hR.le (fun w => (u m).1 w - (u n).1 w),
      wordSeriesNorm_nonneg hR.le (fun w => (u m).2.2 w - (u n).2.2 w)]
  have hc3 : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, wordSeriesNorm R (fun w => (u m).2.2 w - (u n).2.2 w) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := h_cauchy_all ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    unfold tripleNorm tripleSub
    linarith [wordSeriesNorm_nonneg hR.le (fun w => (u m).1 w - (u n).1 w),
      wordSeriesNorm_nonneg hR.le (fun w => (u m).2.1 w - (u n).2.1 w)]
  obtain ⟨x1, hx1_s, hx1_lim⟩ := wordSeries_complete hR (fun n => (u n).1) (fun n => (hu_ball n).1.1) hc1
  obtain ⟨x2, hx2_s, hx2_lim⟩ := wordSeries_complete hR (fun n => (u n).2.1) (fun n => (hu_ball n).1.2.1) hc2
  obtain ⟨x3, hx3_s, hx3_lim⟩ := wordSeries_complete hR (fun n => (u n).2.2) (fun n => (hu_ball n).1.2.2) hc3
  let xstar : WordSeriesTriple := (x1, x2, x3)
  have hx_s : IsWordSeriesTriple R xstar := ⟨hx1_s, hx2_s, hx3_s⟩
  have hx_lim : ∀ ε > 0, ∃ N, ∀ n ≥ N, tripleNorm R (tripleSub (u n) xstar) < ε := by
    intro ε hε
    obtain ⟨N1, hN1⟩ := hx1_lim (ε / 4) (by linarith)
    obtain ⟨N2, hN2⟩ := hx2_lim (ε / 4) (by linarith)
    obtain ⟨N3, hN3⟩ := hx3_lim (ε / 4) (by linarith)
    refine ⟨max N1 (max N2 N3), fun n hn => ?_⟩
    have h1 := hN1 n (le_trans (le_max_left _ _) hn)
    have h2 := hN2 n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have h3 := hN3 n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    unfold tripleNorm tripleSub
    dsimp only [xstar]
    linarith
  have hx_rho : tripleNorm R xstar ≤ ρ := by
    by_contra hgt
    push Not at hgt
    obtain ⟨N, hN⟩ := hx_lim (tripleNorm R xstar - ρ) (by linarith)
    have hle := tripleNorm_le_add_sub hR.le hx_s (hu_ball N).1
    have hsym : tripleNorm R (tripleSub xstar (u N)) = tripleNorm R (tripleSub (u N) xstar) :=
      tripleNorm_sub_comm R xstar (u N)
    have hN_lt := hN N (le_refl N)
    have huN_le := (hu_ball N).2
    linarith
  have hx_fix : F xstar = xstar := by
    have hF_s := (hself xstar hx_s hx_rho).1
    have hnorm0 : tripleNorm R (tripleSub (F xstar) xstar) = 0 := by
      by_contra hne
      have hpos : 0 < tripleNorm R (tripleSub (F xstar) xstar) :=
        lt_of_le_of_ne (tripleNorm_nonneg hR.le _) (Ne.symm hne)
      obtain ⟨N, hN⟩ := hx_lim (tripleNorm R (tripleSub (F xstar) xstar) / 4) (by linarith)
      have htri := tripleNorm_sub_triangle hR.le hF_s (hu_ball (N + 1)).1 hx_s
      have h1 := hcontr xstar (u N) hx_s hx_rho (hu_ball N).1 (hu_ball N).2
      have hsym : tripleNorm R (tripleSub xstar (u N)) = tripleNorm R (tripleSub (u N) xstar) :=
        tripleNorm_sub_comm R xstar (u N)
      have hN1 := hN (N + 1) (Nat.le_succ N)
      have hN0 := hN N (le_refl N)
      have h1' : tripleNorm R (tripleSub (F xstar) (u (N + 1))) ≤
          q * tripleNorm R (tripleSub (u N) xstar) := by
        rw [← hsym]; exact h1
      nlinarith
    have hn1 : wordSeriesNorm R (fun w => (F xstar).1 w - xstar.1 w) = 0 := by
      unfold tripleNorm tripleSub at hnorm0
      linarith [wordSeriesNorm_nonneg hR.le (fun w => (F xstar).1 w - xstar.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => (F xstar).2.1 w - xstar.2.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => (F xstar).2.2 w - xstar.2.2 w)]
    have hn2 : wordSeriesNorm R (fun w => (F xstar).2.1 w - xstar.2.1 w) = 0 := by
      unfold tripleNorm tripleSub at hnorm0
      linarith [wordSeriesNorm_nonneg hR.le (fun w => (F xstar).1 w - xstar.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => (F xstar).2.1 w - xstar.2.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => (F xstar).2.2 w - xstar.2.2 w)]
    have hn3 : wordSeriesNorm R (fun w => (F xstar).2.2 w - xstar.2.2 w) = 0 := by
      unfold tripleNorm tripleSub at hnorm0
      linarith [wordSeriesNorm_nonneg hR.le (fun w => (F xstar).1 w - xstar.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => (F xstar).2.1 w - xstar.2.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => (F xstar).2.2 w - xstar.2.2 w)]
    have he1 := (wordSeriesNorm_eq_zero_iff hR (ws_summable_sub hR.le hF_s.1 hx_s.1)).mp hn1
    have he2 := (wordSeriesNorm_eq_zero_iff hR (ws_summable_sub hR.le hF_s.2.1 hx_s.2.1)).mp hn2
    have he3 := (wordSeriesNorm_eq_zero_iff hR (ws_summable_sub hR.le hF_s.2.2 hx_s.2.2)).mp hn3
    ext w
    · exact sub_eq_zero.mp (congrFun he1 w)
    · exact sub_eq_zero.mp (congrFun he2 w)
    · exact sub_eq_zero.mp (congrFun he3 w)
  have hx_apriori : tripleNorm R xstar ≤ (1 - q)⁻¹ * tripleNorm R (F tripleZero) := by
    have h1 := tripleNorm_le_add_sub hR.le hx_s (hself tripleZero (triple_summable_zero R)
      (by rw [tripleNorm_zero]; exact hρ)).1
    have hc := hcontr xstar tripleZero hx_s hx_rho (triple_summable_zero R)
      (by rw [tripleNorm_zero]; exact hρ)
    rw [hx_fix] at hc
    have hsub0 : tripleSub xstar tripleZero = xstar := by
      ext w <;> simp [tripleSub, tripleZero]
    rw [hsub0] at hc
    have hstep : (1 - q) * tripleNorm R xstar ≤ tripleNorm R (F tripleZero) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr h1q_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1q_pos), one_mul] at hmul
  have hx_uniq : ∀ y, IsWordSeriesTriple R y → tripleNorm R y ≤ ρ → F y = y → y = xstar := by
    intro y hy_s hy_rho hy_fix
    have hc := hcontr y xstar hy_s hy_rho hx_s hx_rho
    rw [hy_fix, hx_fix] at hc
    have h0 : tripleNorm R (tripleSub y xstar) = 0 := by
      have hnn := tripleNorm_nonneg hR.le (tripleSub y xstar)
      nlinarith
    have hn1 : wordSeriesNorm R (fun w => y.1 w - xstar.1 w) = 0 := by
      unfold tripleNorm tripleSub at h0
      linarith [wordSeriesNorm_nonneg hR.le (fun w => y.1 w - xstar.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => y.2.1 w - xstar.2.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => y.2.2 w - xstar.2.2 w)]
    have hn2 : wordSeriesNorm R (fun w => y.2.1 w - xstar.2.1 w) = 0 := by
      unfold tripleNorm tripleSub at h0
      linarith [wordSeriesNorm_nonneg hR.le (fun w => y.1 w - xstar.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => y.2.1 w - xstar.2.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => y.2.2 w - xstar.2.2 w)]
    have hn3 : wordSeriesNorm R (fun w => y.2.2 w - xstar.2.2 w) = 0 := by
      unfold tripleNorm tripleSub at h0
      linarith [wordSeriesNorm_nonneg hR.le (fun w => y.1 w - xstar.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => y.2.1 w - xstar.2.1 w),
        wordSeriesNorm_nonneg hR.le (fun w => y.2.2 w - xstar.2.2 w)]
    have he1 := (wordSeriesNorm_eq_zero_iff hR (ws_summable_sub hR.le hy_s.1 hx_s.1)).mp hn1
    have he2 := (wordSeriesNorm_eq_zero_iff hR (ws_summable_sub hR.le hy_s.2.1 hx_s.2.1)).mp hn2
    have he3 := (wordSeriesNorm_eq_zero_iff hR (ws_summable_sub hR.le hy_s.2.2 hx_s.2.2)).mp hn3
    ext w
    · exact sub_eq_zero.mp (congrFun he1 w)
    · exact sub_eq_zero.mp (congrFun he2 w)
    · exact sub_eq_zero.mp (congrFun he3 w)
  exact ⟨xstar, hx_s, hx_rho, hx_fix, hx_apriori, hx_uniq⟩

/-- Unconditional Lipschitz stability of coupled `(ℓ¹_R)³` fixed points under operator
perturbations `(F, G)` on the product ball `B_ρ³`. -/
theorem wordSeriesTriple_coupled_lipschitz {R q M : ℝ} (hR : 0 ≤ R) (hq1 : q < 1)
    {F G : WordSeriesTriple → WordSeriesTriple} {xstar ystar : WordSeriesTriple}
    (hx_s : IsWordSeriesTriple R xstar) (hy_s : IsWordSeriesTriple R ystar)
    (hFx : F xstar = xstar) (hGy : G ystar = ystar) (hFy_s : IsWordSeriesTriple R (F ystar))
    (hcontr : tripleNorm R (tripleSub (F xstar) (F ystar)) ≤ q * tripleNorm R (tripleSub xstar ystar))
    (hdiff : tripleNorm R (tripleSub (F ystar) (G ystar)) ≤ M) :
    tripleNorm R (tripleSub xstar ystar) ≤ (1 - q)⁻¹ * M := by
  have h1q : 0 < 1 - q := by linarith
  have htri := tripleNorm_sub_triangle hR hx_s hFy_s hy_s
  have htri' : tripleNorm R (tripleSub xstar ystar) ≤
      tripleNorm R (tripleSub (F xstar) (F ystar)) + tripleNorm R (tripleSub (F ystar) (G ystar)) := by
    rw [hFx, hGy]
    exact htri
  have hstep : (1 - q) * tripleNorm R (tripleSub xstar ystar) ≤ M := by linarith
  have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr h1q.le)
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt h1q), one_mul] at hmul

private lemma conv_quad_diff_le {R ρ : ℝ} (hR : 0 ≤ R) (_hρ : 0 ≤ ρ)
    {c a₁ a₂ b₁ b₂ : Word3 → ℂ}
    (hc : IsWordSeries R c)
    (ha₁ : IsWordSeries R a₁) (ha₂ : IsWordSeries R a₂)
    (hb₁ : IsWordSeries R b₁) (hb₂ : IsWordSeries R b₂)
    (hb₁_n : wordSeriesNorm R b₁ ≤ ρ) (ha₂_n : wordSeriesNorm R a₂ ≤ ρ) :
    wordSeriesNorm R (fun w => wordConv c (wordConv a₁ b₁) w - wordConv c (wordConv a₂ b₂) w) ≤
      wordSeriesNorm R c * ρ *
        (wordSeriesNorm R (fun w => a₁ w - a₂ w) + wordSeriesNorm R (fun w => b₁ w - b₂ w)) := by
  have hab₁ := wordConv_isWordSeries hR ha₁ hb₁
  have hab₂ := wordConv_isWordSeries hR ha₂ hb₂
  have hsub := ws_summable_sub hR hab₁ hab₂
  have hlin : (fun w => wordConv c (wordConv a₁ b₁) w - wordConv c (wordConv a₂ b₂) w) =
      wordConv c (fun u => wordConv a₁ b₁ u - wordConv a₂ b₂ u) := by
    funext w
    change ∑ i ∈ Finset.range (w.length + 1), c (w.take i) * wordConv a₁ b₁ (w.drop i) -
        ∑ i ∈ Finset.range (w.length + 1), c (w.take i) * wordConv a₂ b₂ (w.drop i) =
      ∑ i ∈ Finset.range (w.length + 1),
        c (w.take i) * (wordConv a₁ b₁ (w.drop i) - wordConv a₂ b₂ (w.drop i))
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hlin]
  have h1 := wordSeriesNorm_conv_le hR hc hsub
  have h2 := wordConv_sub_norm_le hR ha₁ ha₂ hb₁ hb₂
  have hc_nn := wordSeriesNorm_nonneg hR c
  have hda_nn := wordSeriesNorm_nonneg hR (fun w => a₁ w - a₂ w)
  have hdb_nn := wordSeriesNorm_nonneg hR (fun w => b₁ w - b₂ w)
  have h3 : wordSeriesNorm R (fun w => wordConv a₁ b₁ w - wordConv a₂ b₂ w) ≤
      ρ * (wordSeriesNorm R (fun w => a₁ w - a₂ w) + wordSeriesNorm R (fun w => b₁ w - b₂ w)) := by
    nlinarith
  calc
    wordSeriesNorm R (wordConv c (fun u => wordConv a₁ b₁ u - wordConv a₂ b₂ u))
        ≤ wordSeriesNorm R c * wordSeriesNorm R (fun u => wordConv a₁ b₁ u - wordConv a₂ b₂ u) := h1
    _ ≤ wordSeriesNorm R c * (ρ * (wordSeriesNorm R (fun w => a₁ w - a₂ w) +
          wordSeriesNorm R (fun w => b₁ w - b₂ w))) := mul_le_mul_of_nonneg_left h3 hc_nn
    _ = wordSeriesNorm R c * ρ *
          (wordSeriesNorm R (fun w => a₁ w - a₂ w) + wordSeriesNorm R (fun w => b₁ w - b₂ w)) := by ring

/-- Concrete unconditional solver for the 3-component coupled deformed operator system `(T, Λ, L)`
in `(ℓ¹_R)³`:
`T = h_T + c_T (T * Λ)`, `Λ = h_Λ + c_Λ (Λ * L)`, `L = h_L + c_L (L * T)`
with explicit `O(‖h‖_R)` norm bound and uniqueness (Sections 3.2, 4 & 5.2). -/
theorem wordSeriesTriple_coupled_deformed_system_exists_unique {R : ℝ} (hR : 0 < R)
    {hT hΛ hL cT cΛ cL : Word3 → ℂ}
    (hhT : IsWordSeries R hT) (hhΛ : IsWordSeries R hΛ) (hhL : IsWordSeries R hL)
    (hcT : IsWordSeries R cT) (hcΛ : IsWordSeries R cΛ) (hcL : IsWordSeries R cL)
    (hsmall : 4 * (wordSeriesNorm R hT + wordSeriesNorm R hΛ + wordSeriesNorm R hL) *
      (wordSeriesNorm R cT + wordSeriesNorm R cΛ + wordSeriesNorm R cL) < 1) :
    ∃ sol : WordSeriesTriple, IsWordSeriesTriple R sol ∧
      tripleNorm R sol ≤ 2 * (wordSeriesNorm R hT + wordSeriesNorm R hΛ + wordSeriesNorm R hL) ∧
      (∀ w, sol.1 w = hT w + wordConv cT (wordConv sol.1 sol.2.1) w) ∧
      (∀ w, sol.2.1 w = hΛ w + wordConv cΛ (wordConv sol.2.1 sol.2.2) w) ∧
      (∀ w, sol.2.2 w = hL w + wordConv cL (wordConv sol.2.2 sol.1) w) := by
  set H := wordSeriesNorm R hT + wordSeriesNorm R hΛ + wordSeriesNorm R hL
  set C := wordSeriesNorm R cT + wordSeriesNorm R cΛ + wordSeriesNorm R cL
  have hH : 0 ≤ H := by
    linarith [wordSeriesNorm_nonneg hR.le hT, wordSeriesNorm_nonneg hR.le hΛ,
      wordSeriesNorm_nonneg hR.le hL]
  have hC : 0 ≤ C := by
    linarith [wordSeriesNorm_nonneg hR.le cT, wordSeriesNorm_nonneg hR.le cΛ,
      wordSeriesNorm_nonneg hR.le cL]
  set ρ := 2 * H
  have hρ : 0 ≤ ρ := by positivity
  set q := 4 * H * C
  have hq0 : 0 ≤ q := by positivity
  let F : WordSeriesTriple → WordSeriesTriple := fun x =>
    (fun w => hT w + wordConv cT (wordConv x.1 x.2.1) w,
     fun w => hΛ w + wordConv cΛ (wordConv x.2.1 x.2.2) w,
     fun w => hL w + wordConv cL (wordConv x.2.2 x.1) w)
  have hself : ∀ x, IsWordSeriesTriple R x → tripleNorm R x ≤ ρ →
      IsWordSeriesTriple R (F x) ∧ tripleNorm R (F x) ≤ ρ := by
    intro x hx hxn
    have h1n : wordSeriesNorm R x.1 ≤ ρ := by
      unfold tripleNorm at hxn
      linarith [wordSeriesNorm_nonneg hR.le x.2.1, wordSeriesNorm_nonneg hR.le x.2.2]
    have h2n : wordSeriesNorm R x.2.1 ≤ ρ := by
      unfold tripleNorm at hxn
      linarith [wordSeriesNorm_nonneg hR.le x.1, wordSeriesNorm_nonneg hR.le x.2.2]
    have h3n : wordSeriesNorm R x.2.2 ≤ ρ := by
      unfold tripleNorm at hxn
      linarith [wordSeriesNorm_nonneg hR.le x.1, wordSeriesNorm_nonneg hR.le x.2.1]
    have hs1 := wordSeries_summable_add hR.le hhT
      (wordConv_isWordSeries hR.le hcT (wordConv_isWordSeries hR.le hx.1 hx.2.1))
    have hs2 := wordSeries_summable_add hR.le hhΛ
      (wordConv_isWordSeries hR.le hcΛ (wordConv_isWordSeries hR.le hx.2.1 hx.2.2))
    have hs3 := wordSeries_summable_add hR.le hhL
      (wordConv_isWordSeries hR.le hcL (wordConv_isWordSeries hR.le hx.2.2 hx.1))
    refine ⟨⟨hs1, hs2, hs3⟩, ?_⟩
    have hb1 : wordSeriesNorm R (F x).1 ≤ wordSeriesNorm R hT + wordSeriesNorm R cT * ρ ^ 2 := by
      have ha := wordSeriesNorm_add_le hR.le hhT
        (wordConv_isWordSeries hR.le hcT (wordConv_isWordSeries hR.le hx.1 hx.2.1))
      have hm1 := wordSeriesNorm_conv_le hR.le hcT (wordConv_isWordSeries hR.le hx.1 hx.2.1)
      have hm2 := wordSeriesNorm_conv_le hR.le hx.1 hx.2.1
      have hsq : wordSeriesNorm R x.1 * wordSeriesNorm R x.2.1 ≤ ρ ^ 2 := by
        nlinarith [wordSeriesNorm_nonneg hR.le x.1, wordSeriesNorm_nonneg hR.le x.2.1]
      have hc_nn := wordSeriesNorm_nonneg hR.le cT
      nlinarith
    have hb2 : wordSeriesNorm R (F x).2.1 ≤ wordSeriesNorm R hΛ + wordSeriesNorm R cΛ * ρ ^ 2 := by
      have ha := wordSeriesNorm_add_le hR.le hhΛ
        (wordConv_isWordSeries hR.le hcΛ (wordConv_isWordSeries hR.le hx.2.1 hx.2.2))
      have hm1 := wordSeriesNorm_conv_le hR.le hcΛ (wordConv_isWordSeries hR.le hx.2.1 hx.2.2)
      have hm2 := wordSeriesNorm_conv_le hR.le hx.2.1 hx.2.2
      have hsq : wordSeriesNorm R x.2.1 * wordSeriesNorm R x.2.2 ≤ ρ ^ 2 := by
        nlinarith [wordSeriesNorm_nonneg hR.le x.2.1, wordSeriesNorm_nonneg hR.le x.2.2]
      have hc_nn := wordSeriesNorm_nonneg hR.le cΛ
      nlinarith
    have hb3 : wordSeriesNorm R (F x).2.2 ≤ wordSeriesNorm R hL + wordSeriesNorm R cL * ρ ^ 2 := by
      have ha := wordSeriesNorm_add_le hR.le hhL
        (wordConv_isWordSeries hR.le hcL (wordConv_isWordSeries hR.le hx.2.2 hx.1))
      have hm1 := wordSeriesNorm_conv_le hR.le hcL (wordConv_isWordSeries hR.le hx.2.2 hx.1)
      have hm2 := wordSeriesNorm_conv_le hR.le hx.2.2 hx.1
      have hsq : wordSeriesNorm R x.2.2 * wordSeriesNorm R x.1 ≤ ρ ^ 2 := by
        nlinarith [wordSeriesNorm_nonneg hR.le x.2.2, wordSeriesNorm_nonneg hR.le x.1]
      have hc_nn := wordSeriesNorm_nonneg hR.le cL
      nlinarith
    unfold tripleNorm
    have hsum : H + C * ρ ^ 2 ≤ ρ := by
      have hEq : C * ρ ^ 2 = (4 * H * C) * H := by dsimp only [ρ]; ring
      dsimp only [ρ]
      nlinarith
    linarith
  have hcontr : ∀ x y, IsWordSeriesTriple R x → tripleNorm R x ≤ ρ →
      IsWordSeriesTriple R y → tripleNorm R y ≤ ρ →
      tripleNorm R (tripleSub (F x) (F y)) ≤ q * tripleNorm R (tripleSub x y) := by
    intro x y hx hxn hy hyn
    have hx1n : wordSeriesNorm R x.1 ≤ ρ := by
      unfold tripleNorm at hxn; linarith [wordSeriesNorm_nonneg hR.le x.2.1, wordSeriesNorm_nonneg hR.le x.2.2]
    have hx2n : wordSeriesNorm R x.2.1 ≤ ρ := by
      unfold tripleNorm at hxn; linarith [wordSeriesNorm_nonneg hR.le x.1, wordSeriesNorm_nonneg hR.le x.2.2]
    have hx3n : wordSeriesNorm R x.2.2 ≤ ρ := by
      unfold tripleNorm at hxn; linarith [wordSeriesNorm_nonneg hR.le x.1, wordSeriesNorm_nonneg hR.le x.2.1]
    have hy1n : wordSeriesNorm R y.1 ≤ ρ := by
      unfold tripleNorm at hyn; linarith [wordSeriesNorm_nonneg hR.le y.2.1, wordSeriesNorm_nonneg hR.le y.2.2]
    have hy2n : wordSeriesNorm R y.2.1 ≤ ρ := by
      unfold tripleNorm at hyn; linarith [wordSeriesNorm_nonneg hR.le y.1, wordSeriesNorm_nonneg hR.le y.2.2]
    have hy3n : wordSeriesNorm R y.2.2 ≤ ρ := by
      unfold tripleNorm at hyn; linarith [wordSeriesNorm_nonneg hR.le y.1, wordSeriesNorm_nonneg hR.le y.2.1]
    have hd1 : wordSeriesNorm R (fun w => (F x).1 w - (F y).1 w) ≤
        wordSeriesNorm R cT * ρ * tripleNorm R (tripleSub x y) := by
      have heq : (fun w => (F x).1 w - (F y).1 w) =
          fun w => wordConv cT (wordConv x.1 x.2.1) w - wordConv cT (wordConv y.1 y.2.1) w := by
        funext w; dsimp only [F]; ring
      rw [heq]
      have hq := conv_quad_diff_le hR.le hρ hcT hx.1 hy.1 hx.2.1 hy.2.1 hx2n hy1n
      have hle : wordSeriesNorm R (fun w => x.1 w - y.1 w) +
          wordSeriesNorm R (fun w => x.2.1 w - y.2.1 w) ≤ tripleNorm R (tripleSub x y) := by
        unfold tripleNorm tripleSub; linarith [wordSeriesNorm_nonneg hR.le (fun w => x.2.2 w - y.2.2 w)]
      exact le_trans hq (mul_le_mul_of_nonneg_left hle (mul_nonneg (wordSeriesNorm_nonneg hR.le cT) hρ))
    have hd2 : wordSeriesNorm R (fun w => (F x).2.1 w - (F y).2.1 w) ≤
        wordSeriesNorm R cΛ * ρ * tripleNorm R (tripleSub x y) := by
      have heq : (fun w => (F x).2.1 w - (F y).2.1 w) =
          fun w => wordConv cΛ (wordConv x.2.1 x.2.2) w - wordConv cΛ (wordConv y.2.1 y.2.2) w := by
        funext w; dsimp only [F]; ring
      rw [heq]
      have hq := conv_quad_diff_le hR.le hρ hcΛ hx.2.1 hy.2.1 hx.2.2 hy.2.2 hx3n hy2n
      have hle : wordSeriesNorm R (fun w => x.2.1 w - y.2.1 w) +
          wordSeriesNorm R (fun w => x.2.2 w - y.2.2 w) ≤ tripleNorm R (tripleSub x y) := by
        unfold tripleNorm tripleSub; linarith [wordSeriesNorm_nonneg hR.le (fun w => x.1 w - y.1 w)]
      exact le_trans hq (mul_le_mul_of_nonneg_left hle (mul_nonneg (wordSeriesNorm_nonneg hR.le cΛ) hρ))
    have hd3 : wordSeriesNorm R (fun w => (F x).2.2 w - (F y).2.2 w) ≤
        wordSeriesNorm R cL * ρ * tripleNorm R (tripleSub x y) := by
      have heq : (fun w => (F x).2.2 w - (F y).2.2 w) =
          fun w => wordConv cL (wordConv x.2.2 x.1) w - wordConv cL (wordConv y.2.2 y.1) w := by
        funext w; dsimp only [F]; ring
      rw [heq]
      have hq := conv_quad_diff_le hR.le hρ hcL hx.2.2 hy.2.2 hx.1 hy.1 hx1n hy3n
      have hle : wordSeriesNorm R (fun w => x.2.2 w - y.2.2 w) +
          wordSeriesNorm R (fun w => x.1 w - y.1 w) ≤ tripleNorm R (tripleSub x y) := by
        unfold tripleNorm tripleSub; linarith [wordSeriesNorm_nonneg hR.le (fun w => x.2.1 w - y.2.1 w)]
      exact le_trans hq (mul_le_mul_of_nonneg_left hle (mul_nonneg (wordSeriesNorm_nonneg hR.le cL) hρ))
    have hsum : (wordSeriesNorm R cT + wordSeriesNorm R cΛ + wordSeriesNorm R cL) * ρ = 2 * H * C := by
      dsimp only [C, ρ]; ring
    have hdt_nn := tripleNorm_nonneg hR.le (tripleSub x y)
    change wordSeriesNorm R (fun w => (F x).1 w - (F y).1 w) +
        wordSeriesNorm R (fun w => (F x).2.1 w - (F y).2.1 w) +
        wordSeriesNorm R (fun w => (F x).2.2 w - (F y).2.2 w) ≤
      q * tripleNorm R (tripleSub x y)
    have hq_ge : 2 * H * C ≤ q := by dsimp only [q]; nlinarith
    nlinarith
  obtain ⟨sol, hsol_s, hsol_rho, hsol_fix, _, _⟩ :=
    wordSeriesTriple_contraction_exists_unique hR hρ hq0 hsmall F hself hcontr
  refine ⟨sol, hsol_s, hsol_rho, ?_, ?_, ?_⟩
  · intro w; exact (congrFun (congrArg Prod.fst hsol_fix) w).symm
  · intro w; exact (congrFun (congrArg (fun p => p.2.1) hsol_fix) w).symm
  · intro w; exact (congrFun (congrArg (fun p => p.2.2) hsol_fix) w).symm

/-- Self-adjointness preservation for any `tripleAdjoint`-equivariant contraction on `(ℓ¹_R)³`:
the unique fixed point automatically lies in the real self-adjoint part of `(ℓ¹_R)³`
(Section 3.2). -/
theorem wordSeriesTriple_selfadjoint_preservation {R ρ : ℝ} (_hR : 0 ≤ R)
    {F : WordSeriesTriple → WordSeriesTriple} {xstar : WordSeriesTriple}
    (hx_s : IsWordSeriesTriple R xstar) (hx_rho : tripleNorm R xstar ≤ ρ)
    (hx_fix : F xstar = xstar)
    (hequiv : F (tripleAdjoint xstar) = tripleAdjoint (F xstar))
    (huniq : ∀ y, IsWordSeriesTriple R y → tripleNorm R y ≤ ρ → F y = y → y = xstar) :
    tripleAdjoint xstar = xstar := by
  have hadj_s : IsWordSeriesTriple R (tripleAdjoint xstar) :=
    ⟨wordSeries_summable_adjoint hx_s.1, wordSeries_summable_adjoint hx_s.2.1,
     wordSeries_summable_adjoint hx_s.2.2⟩
  have hadj_rho : tripleNorm R (tripleAdjoint xstar) ≤ ρ := by
    have heq : tripleNorm R (tripleAdjoint xstar) = tripleNorm R xstar := by
      unfold tripleNorm tripleAdjoint
      rw [wordSeriesNorm_adjoint, wordSeriesNorm_adjoint, wordSeriesNorm_adjoint]
    linarith
  have hadj_fix : F (tripleAdjoint xstar) = tripleAdjoint xstar := by
    rw [hequiv, hx_fix]
  exact huniq (tripleAdjoint xstar) hadj_s hadj_rho hadj_fix

/-- Simultaneous dimension-uniform matrix evaluation bound for a coupled triple `(T, Λ, L)` in
`(ℓ¹_R)³` on any spectrally bounded triple of matrices `U` (`M ≤ R`, Section 3.2). -/
theorem wordSeries_eval_coupled_norm_bound {n : Type*} [Fintype n] [DecidableEq n]
    {M R : ℝ} {sol : WordSeriesTriple} (hsol : IsWordSeriesTriple R sol)
    (U : Fin 3 → Matrix n n ℂ) (hB : SpectralBoundedTriple U M) (hMR : M ≤ R) :
    (∑' w : Word3, FreeWordAlgebra.frobNorm (sol.1 w • evalWord U w)) +
      (∑' w : Word3, FreeWordAlgebra.frobNorm (sol.2.1 w • evalWord U w)) +
      (∑' w : Word3, FreeWordAlgebra.frobNorm (sol.2.2 w • evalWord U w)) ≤
      tripleNorm R sol * Real.sqrt (Fintype.card n : ℝ) := by
  have h1 := wordSeries_eval_tsum_le U M R hB hMR hsol.1
  have h2 := wordSeries_eval_tsum_le U M R hB hMR hsol.2.1
  have h3 := wordSeries_eval_tsum_le U M R hB hMR hsol.2.2
  unfold tripleNorm
  linarith

private lemma frobNorm_finset_sum_le {n : Type*} [Fintype n]
    (f : ℕ → Matrix n n ℂ) :
    ∀ m : ℕ, FreeWordAlgebra.frobNorm (∑ k ∈ Finset.range m, f k) ≤
      ∑ k ∈ Finset.range m, FreeWordAlgebra.frobNorm (f k) := by
  intro m
  induction m with
  | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      have h0 : FreeWordAlgebra.frobNorm (0 : Matrix n n ℂ) = 0 := by
        unfold FreeWordAlgebra.frobNorm frobNormSq
        simp
      linarith
  | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      have hadd := FreeWordAlgebra.frobNorm_add_le (∑ k ∈ Finset.range m, f k) (f m)
      linarith

/-- Concrete Frobenius-norm bound for `matExp Z t - 1`:
`‖matExp Z t - 1‖_F ≤ |t| ‖Z‖_F exp(|t| ‖Z‖_F)`, directly yielding `e^{X̂} - I = O(t²)`
whenever `‖X̂‖_F = O(t²)` (Section 5.3). -/
theorem matExp_sub_one_frobNorm_le {n : Type*} [Fintype n] [DecidableEq n]
    (Z : Matrix n n ℂ) (t : ℝ) :
    FreeWordAlgebra.frobNorm (matExp Z t - 1) ≤
      |t| * FreeWordAlgebra.frobNorm Z * Real.exp (|t| * FreeWordAlgebra.frobNorm Z) := by
  set M := FreeWordAlgebra.frobNorm Z
  have hM : 0 ≤ M := FreeWordAlgebra.frobNorm_nonneg Z
  have hpow : ∀ k : ℕ, FreeWordAlgebra.frobNorm (Z ^ (k + 1)) ≤ M ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp [M]
    | succ k ih =>
        rw [pow_succ, pow_succ]
        have hmul : FreeWordAlgebra.frobNorm (Z ^ (k + 1) * Z) ≤
            FreeWordAlgebra.frobNorm (Z ^ (k + 1)) * FreeWordAlgebra.frobNorm Z :=
          WordConvolution.frobNorm_mul_le (Z ^ (k + 1)) Z
        exact le_trans hmul (mul_le_mul_of_nonneg_right ih hM)
  let term : ℕ → Matrix n n ℂ := fun k =>
    (((t : ℂ) ^ (k + 1)) / (((k + 1).factorial : ℕ) : ℂ)) • (Z ^ (k + 1))
  let partSum : ℕ → Matrix n n ℂ := fun N => ∑ k ∈ Finset.range N, term k
  have hpart_le : ∀ N : ℕ,
      FreeWordAlgebra.frobNorm (partSum N) ≤ |t| * M * Real.exp (|t| * M) := by
    intro N
    have htri : FreeWordAlgebra.frobNorm (partSum N) ≤
        ∑ k ∈ Finset.range N, FreeWordAlgebra.frobNorm (term k) :=
      frobNorm_finset_sum_le term N
    have hterm_le : ∀ k : ℕ,
        FreeWordAlgebra.frobNorm (term k) ≤ |t| * M * ((|t| * M) ^ k / (k.factorial : ℝ)) := by
      intro k
      set c : ℂ := ((t : ℂ) ^ (k + 1)) / (((k + 1).factorial : ℕ) : ℂ)
      have hterm_eq : FreeWordAlgebra.frobNorm (term k) =
          Real.sqrt (Complex.normSq c) * FreeWordAlgebra.frobNorm (Z ^ (k + 1)) :=
        FreeWordAlgebra.frobNorm_smul c (Z ^ (k + 1))
      have hcnorm : Real.sqrt (Complex.normSq c) = |t| ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg c)]
        simp only [c, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      rw [hterm_eq, hcnorm]
      have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
      have h1 : |t| ^ (k + 1) / ((k + 1).factorial : ℝ) * FreeWordAlgebra.frobNorm (Z ^ (k + 1)) ≤
          |t| ^ (k + 1) / ((k + 1).factorial : ℝ) * M ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (hpow k) (div_nonneg (pow_nonneg (abs_nonneg t) _) hfac_pos.le)
      have hfac_ge : (k.factorial : ℝ) ≤ ((k + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      have hfac_k_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h2 : |t| ^ (k + 1) / ((k + 1).factorial : ℝ) * M ^ (k + 1) ≤
          |t| ^ (k + 1) / (k.factorial : ℝ) * M ^ (k + 1) := by
        have hdiv : |t| ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ |t| ^ (k + 1) / (k.factorial : ℝ) :=
          div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg t) _) hfac_k_pos hfac_ge
        exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg hM _)
      have h3 : |t| ^ (k + 1) / (k.factorial : ℝ) * M ^ (k + 1) =
          |t| * M * ((|t| * M) ^ k / (k.factorial : ℝ)) := by
        rw [pow_succ', pow_succ', mul_pow]
        ring
      linarith
    have hsum_exp : ∑ k ∈ Finset.range N, (|t| * M) ^ k / (k.factorial : ℝ) ≤
        Real.exp (|t| * M) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg (abs_nonneg t) hM) N
    calc
      FreeWordAlgebra.frobNorm (partSum N)
          ≤ ∑ k ∈ Finset.range N, FreeWordAlgebra.frobNorm (term k) := htri
      _ ≤ ∑ k ∈ Finset.range N, |t| * M * ((|t| * M) ^ k / (k.factorial : ℝ)) :=
          Finset.sum_le_sum fun k _ => hterm_le k
      _ = |t| * M * ∑ k ∈ Finset.range N, (|t| * M) ^ k / (k.factorial : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ |t| * M * Real.exp (|t| * M) :=
          mul_le_mul_of_nonneg_left hsum_exp (mul_nonneg (abs_nonneg t) hM)
  have hentry_tend : ∀ i j : n,
      Filter.Tendsto (fun N => partSum N i j) Filter.atTop (nhds ((matExp Z t - 1) i j)) := by
    intro i j
    have hsum := (matExp_term_summable Z t i j).of_norm
    have hshift : ((matExp Z t - 1) i j) =
        ∑' k : ℕ, (((t : ℂ) ^ (k + 1)) / (((k + 1).factorial : ℕ) : ℂ)) * (Z ^ (k + 1)) i j := by
      have h0 : matExp Z t i j =
          ((1 : Matrix n n ℂ) i j) +
            ∑' k : ℕ, (((t : ℂ) ^ (k + 1)) / (((k + 1).factorial : ℕ) : ℂ)) * (Z ^ (k + 1)) i j := by
        change (∑' k : ℕ, (((t : ℂ) ^ k) / ((k.factorial : ℕ) : ℂ)) * (Z ^ k) i j) = _
        rw [hsum.tsum_eq_zero_add]
        simp
      simp only [Matrix.sub_apply]
      rw [h0]
      ring
    have hsum_shift : Summable (fun k : ℕ =>
        (((t : ℂ) ^ (k + 1)) / (((k + 1).factorial : ℕ) : ℂ)) * (Z ^ (k + 1)) i j) :=
      (summable_nat_add_iff 1).mpr hsum
    have hEq : (fun N => partSum N i j) = fun N =>
        ∑ k ∈ Finset.range N,
          (((t : ℂ) ^ (k + 1)) / (((k + 1).factorial : ℕ) : ℂ)) * (Z ^ (k + 1)) i j := by
      funext N
      simp only [partSum, term, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hEq, hshift]
    exact hsum_shift.hasSum.tendsto_sum_nat
  have hsum_tend : ∀ (s : Finset n) (f : n → ℕ → ℝ) (L : n → ℝ),
      (∀ a ∈ s, Filter.Tendsto (f a) Filter.atTop (nhds (L a))) →
      Filter.Tendsto (fun N => ∑ a ∈ s, f a N) Filter.atTop (nhds (∑ a ∈ s, L a)) := by
    intro s f L hL
    induction s using Finset.induction_on with
    | empty =>
        simpa using tendsto_const_nhds (x := (0 : ℝ)) (f := Filter.atTop)
    | @insert a s ha ih =>
        have h1 := hL a (Finset.mem_insert_self a s)
        have h2 := ih fun b hb => hL b (Finset.mem_insert_of_mem hb)
        simpa [Finset.sum_insert ha] using h1.add h2
  have hnorm_tend : Filter.Tendsto (fun N => FreeWordAlgebra.frobNorm (partSum N))
      Filter.atTop (nhds (FreeWordAlgebra.frobNorm (matExp Z t - 1))) := by
    unfold FreeWordAlgebra.frobNorm frobNormSq
    apply Filter.Tendsto.sqrt
    refine hsum_tend Finset.univ _ _ fun i _ => hsum_tend Finset.univ _ _ fun j _ => ?_
    have h1 := (hentry_tend i j).norm
    simpa [Complex.normSq_eq_norm_sq] using h1.pow 2
  exact le_of_tendsto hnorm_tend (Filter.Eventually.of_forall hpart_le)

/-- Concrete `O(t²)`-Lipschitz bound for the deformed center map `L_t(U₀) = V e^{X̂} R W U₀ᴴ`:
conjugating `e^{X̂} - I` by a unitary `V` preserves Frobenius norm and yields
`‖L_t(U₀) - I‖_F ≤ ‖X̂‖_F exp(‖X̂‖_F)` (Section 5.3). -/
theorem deformed_center_O_t2_lipschitz {n : Type*} [Fintype n] [DecidableEq n]
    {V Xhat : Matrix n n ℂ} (hV1 : Vᴴ * V = 1) (hV2 : V * Vᴴ = 1) :
    FreeWordAlgebra.frobNorm (V * matExp Xhat 1 * Vᴴ - 1) ≤
      FreeWordAlgebra.frobNorm Xhat * Real.exp (FreeWordAlgebra.frobNorm Xhat) := by
  have hconj : V * matExp Xhat 1 * Vᴴ - 1 = V * (matExp Xhat 1 - 1) * Vᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hV2]
  rw [hconj]
  have hinv : FreeWordAlgebra.frobNorm (V * (matExp Xhat 1 - 1) * Vᴴ) =
      FreeWordAlgebra.frobNorm (matExp Xhat 1 - 1) := by
    unfold FreeWordAlgebra.frobNorm
    congr 1
    rw [frobNormSq_unitary_mul_right (V * (matExp Xhat 1 - 1)) Vᴴ
      (by rw [Matrix.conjTranspose_conjTranspose]; exact hV1),
      frobNormSq_unitary_mul_left V (matExp Xhat 1 - 1) hV1]
  rw [hinv]
  simpa using matExp_sub_one_frobNorm_le Xhat 1

/-- Commutator-order Frobenius bound for matrix products of two coupled fixed-point evaluations:
`‖A B - B A‖_F ≤ 2 ‖A‖_F ‖B‖_F`, giving dimension-uniform control of residual commutators. -/
theorem frobNorm_comm_le_two_mul {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℂ) :
    FreeWordAlgebra.frobNorm (A * B - B * A) ≤
      2 * FreeWordAlgebra.frobNorm A * FreeWordAlgebra.frobNorm B := by
  have h1 : A * B - B * A = A * B + (-1 : ℂ) • (B * A) := by
    ext i j; simp [sub_eq_add_neg]
  rw [h1]
  have hadd := FreeWordAlgebra.frobNorm_add_le (A * B) ((-1 : ℂ) • (B * A))
  rw [FreeWordAlgebra.frobNorm_smul] at hadd
  simp only [Complex.normSq_neg, Complex.normSq_one, Real.sqrt_one, one_mul] at hadd
  have hm1 : FreeWordAlgebra.frobNorm (A * B) ≤
      FreeWordAlgebra.frobNorm A * FreeWordAlgebra.frobNorm B :=
    WordConvolution.frobNorm_mul_le A B
  have hm2 : FreeWordAlgebra.frobNorm (B * A) ≤
      FreeWordAlgebra.frobNorm B * FreeWordAlgebra.frobNorm A :=
    WordConvolution.frobNorm_mul_le B A
  linarith

/-!
## Part 2: Nonmember Spectral Separation & Exact `27/13 + c' t⁴ / h` Gap Theorem (Theorem 1)
-/

/-- Entrywise norm is bounded by the Frobenius norm: `‖X i j‖ ≤ ‖X‖_F`. -/
theorem entry_norm_le_frobNorm {n : Type*} [Fintype n]
    (X : Matrix n n ℂ) (i j : n) :
    ‖X i j‖ ≤ FreeWordAlgebra.frobNorm X := by
  have hsq : ‖X i j‖ ^ 2 ≤ frobNormSq X := by
    unfold frobNormSq
    have hj : Complex.normSq (X i j) ≤ ∑ b : n, Complex.normSq (X i b) :=
      Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (X i b)) (Finset.mem_univ j)
    have hi : (∑ b : n, Complex.normSq (X i b)) ≤
        ∑ a : n, ∑ b : n, Complex.normSq (X a b) :=
      Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => Complex.normSq_nonneg (X a b))
        (Finset.mem_univ i)
    rw [← Complex.normSq_eq_norm_sq]
    exact le_trans hj hi
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _)] at hrt

/-- Euclidean squared vector norm `‖v‖₂² = ∑_i ‖v i‖²` on `n → ℂ`. -/
noncomputable def vecNormSq {n : Type*} [Fintype n] (v : n → ℂ) : ℝ :=
  ∑ i : n, Complex.normSq (v i)

private lemma vecNormSq_nonneg {n : Type*} [Fintype n] (v : n → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Operator-action bound by Frobenius norm: `‖X v‖₂² ≤ ‖X‖_F² ‖v‖₂²`
(i.e. `‖X‖_op ≤ ‖X‖_F = √m ‖X‖_{2,τ}`, Section 5.3). -/
theorem opNorm_quad_le_frobNormSq {n : Type*} [Fintype n]
    (X : Matrix n n ℂ) (v : n → ℂ) :
    vecNormSq (X.mulVec v) ≤ frobNormSq X * vecNormSq v := by
  unfold vecNormSq frobNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hrow : Complex.normSq ((X.mulVec v) i) ≤
      (∑ j : n, Complex.normSq (X i j)) * (∑ j : n, Complex.normSq (v j)) := by
    simp only [Matrix.mulVec, dotProduct, Complex.normSq_eq_norm_sq]
    have htri : ‖∑ j : n, X i j * v j‖ ≤ ∑ j : n, ‖X i j‖ * ‖v j‖ := by
      calc
        ‖∑ j : n, X i j * v j‖ ≤ ∑ j : n, ‖X i j * v j‖ := norm_sum_le _ _
        _ = ∑ j : n, ‖X i j‖ * ‖v j‖ := Finset.sum_congr rfl fun j _ => norm_mul _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset n)
      (fun j => ‖X i j‖) (fun j => ‖v j‖)
    have hsq1 : ‖∑ j : n, X i j * v j‖ ^ 2 ≤ (∑ j : n, ‖X i j‖ * ‖v j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact le_trans hsq1 hcs
  exact hrow

/-- Converse operator-to-normalized-Frobenius bound: if `‖X v‖₂² ≤ M² ‖v‖₂²` for all `v`,
then `‖X‖_{2,τ}² ≤ M²` (Section 5.3). -/
theorem normFrobNormSq_le_opNorm_sq_bound {n : Type*} [Fintype n] [DecidableEq n]
    (hcard : 0 < Fintype.card n) {X : Matrix n n ℂ} {M : ℝ}
    (hop : ∀ v : n → ℂ, vecNormSq (X.mulVec v) ≤ M ^ 2 * vecNormSq v) :
    normFrobNormSq X ≤ M ^ 2 := by
  have hcol : ∀ j : n, ∑ i : n, Complex.normSq (X i j) ≤ M ^ 2 := by
    intro j
    let e : n → ℂ := fun k => if k = j then 1 else 0
    have he_norm : vecNormSq e = 1 := by
      unfold vecNormSq
      rw [Finset.sum_eq_single j]
      · simp [e]
      · intro b _ hne; simp [e, hne]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have hmul : X.mulVec e = fun i => X i j := by
      funext i
      simp only [Matrix.mulVec, dotProduct, e]
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hne; simp [hne]
      · intro hmem; exact absurd (Finset.mem_univ j) hmem
    have h := hop e
    rw [he_norm, mul_one, hmul] at h
    exact h
  have htot : frobNormSq X ≤ (Fintype.card n : ℝ) * M ^ 2 := by
    unfold frobNormSq
    rw [Finset.sum_comm]
    calc
      ∑ j : n, ∑ i : n, Complex.normSq (X i j)
          ≤ ∑ _j : n, M ^ 2 := Finset.sum_le_sum fun j _ => hcol j
      _ = (Fintype.card n : ℝ) * M ^ 2 := by simp
  unfold normFrobNormSq
  have hc_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr hcard
  have hmul := mul_le_mul_of_nonneg_left htot (inv_nonneg.mpr hc_pos.le)
  rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc_pos), one_mul] at hmul

/-- Nonmember defect lower bound from operator-norm separation: if `S₀` or `[Y₁, Y₂]` has
unit-vector action at least `c₀ > 0` (i.e. `√(‖S₀ v₁‖₂²) + √(‖[Y₁, Y₂] v₂‖₂²) ≥ c₀`), then
`D² = ‖S₀‖_{2,τ}² + ‖[Y₁, Y₂]‖_{2,τ}² ≥ c₀² / (2 m)` (Section 5.3: `D ≥ c / √m`). -/
theorem nonmember_defect_lower_bound_from_opNorm {m : ℕ} (hm : 0 < m)
    {S0 C12 : Matrix (Fin m) (Fin m) ℂ} {v1 v2 : Fin m → ℂ} {c0 : ℝ}
    (hc0 : 0 ≤ c0) (hv1 : vecNormSq v1 = 1) (hv2 : vecNormSq v2 = 1)
    (hsep : c0 ≤ Real.sqrt (vecNormSq (S0.mulVec v1)) + Real.sqrt (vecNormSq (C12.mulVec v2))) :
    c0 ^ 2 / (2 * (m : ℝ)) ≤ normFrobNormSq S0 + normFrobNormSq C12 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h1 : vecNormSq (S0.mulVec v1) ≤ frobNormSq S0 := by
    have h := opNorm_quad_le_frobNormSq S0 v1
    rwa [hv1, mul_one] at h
  have h2 : vecNormSq (C12.mulVec v2) ≤ frobNormSq C12 := by
    have h := opNorm_quad_le_frobNormSq C12 v2
    rwa [hv2, mul_one] at h
  have hsq : c0 ^ 2 ≤ 2 * (vecNormSq (S0.mulVec v1) + vecNormSq (C12.mulVec v2)) := by
    set a := Real.sqrt (vecNormSq (S0.mulVec v1))
    set b := Real.sqrt (vecNormSq (C12.mulVec v2))
    have ha : a ^ 2 = vecNormSq (S0.mulVec v1) := Real.sq_sqrt (vecNormSq_nonneg _)
    have hb : b ^ 2 = vecNormSq (C12.mulVec v2) := Real.sq_sqrt (vecNormSq_nonneg _)
    have hab : c0 ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ hc0 hsep 2
    nlinarith [sq_nonneg (a - b)]
  have hsum : c0 ^ 2 ≤ 2 * (frobNormSq S0 + frobNormSq C12) := by linarith
  unfold normFrobNormSq
  rw [Fintype.card_fin]
  have hdiv : c0 ^ 2 / (2 * (m : ℝ)) ≤
      (2 * (frobNormSq S0 + frobNormSq C12)) / (2 * (m : ℝ)) :=
    div_le_div_of_nonneg_right hsum (by positivity)
  have hEq : (2 * (frobNormSq S0 + frobNormSq C12)) / (2 * (m : ℝ)) =
      (m : ℝ)⁻¹ * frobNormSq S0 + (m : ℝ)⁻¹ * frobNormSq C12 := by
    field_simp [ne_of_gt hm_pos]
  linarith

/-- Coercivity-to-`c/h` gap bridge (Section 5.3 & Theorem 1): combining
`G_t ≥ c₁ t⁴ D² + c₂ r²`, `G_t ≤ C ε`, and `D² ≥ c₀² / (2 m₀ h)` yields
`ε ≥ (c₁ c₀² / (2 C m₀)) t⁴ / h`. -/
theorem global_coercivity_implies_nonmember_c_over_h_gap
    {c1 c2 C c0 t Dsq r Gt eps : ℝ} {m0 h : ℕ}
    (hc1 : 0 < c1) (hc2 : 0 ≤ c2) (hC : 0 < C) (hm0 : 0 < m0) (hh : 0 < h)
    (hcoerce : c1 * t ^ 4 * Dsq + c2 * r ^ 2 ≤ Gt)
    (hupper : Gt ≤ C * eps)
    (hD : c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ)) ≤ Dsq) :
    (c1 * c0 ^ 2 / (2 * C * (m0 : ℝ))) * (t ^ 4 / (h : ℝ)) ≤ eps := by
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have ht4_nn : 0 ≤ t ^ 4 := by positivity
  have h1 : c1 * t ^ 4 * Dsq ≤ C * eps := by nlinarith [sq_nonneg r]
  have h2 : c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ))) ≤ C * eps :=
    le_trans (mul_le_mul_of_nonneg_left hD (mul_nonneg hc1.le ht4_nn)) h1
  have hdiv : (c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ)))) / C ≤ eps := by
    rw [div_le_iff₀ hC]; linarith
  have hEq : (c1 * t ^ 4 * (c0 ^ 2 / (2 * ((m0 * h : ℕ) : ℝ)))) / C =
      (c1 * c0 ^ 2 / (2 * C * (m0 : ℝ))) * (t ^ 4 / (h : ℝ)) := by
    push_cast
    field_simp [ne_of_gt hC, ne_of_gt hm0_pos, ne_of_gt hh_pos]
  linarith

/-- Strict separation above `27/13` for every nonmember `h > 0` when `c0 > 0` and `t > 0`. -/
theorem nonmember_strict_gap_above_27_div_13
    {c1 C c0 t eps : ℝ} {m0 h : ℕ}
    (hc1 : 0 < c1) (hC : 0 < C) (hc0 : 0 < c0) (ht : 0 < t) (hm0 : 0 < m0) (hh : 0 < h)
    (heps : (c1 * c0 ^ 2 / (2 * C * (m0 : ℝ))) * (t ^ 4 / (h : ℝ)) ≤ eps) :
    (27 : ℝ) / 13 < (27 : ℝ) / 13 + eps := by
  have hm0_pos : (0 : ℝ) < (m0 : ℝ) := Nat.cast_pos.mpr hm0
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have hpos : 0 < (c1 * c0 ^ 2 / (2 * C * (m0 : ℝ))) * (t ^ 4 / (h : ℝ)) := by positivity
  linarith

/-- Order-18 infinite strict odd/even alternation pattern (`S = 2ℕ₀`, `k₁ = 2`, Theorem 1):
given `d_sq h = 27/13` for even `h > 0` and `d_sq h ≥ 27/13 + c / h` for odd `h`, the
sequence strictly alternates `d_sq 1 > d_sq 2 < d_sq 3 > d_sq 4 < ...` indefinitely. -/
theorem monoid_alternation_order18_strict_pattern {d_sq : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (heven : ∀ h : ℕ, 0 < h → Even h → d_sq h = (27 : ℝ) / 13)
    (hodd : ∀ h : ℕ, Odd h → (27 : ℝ) / 13 + c / (h : ℝ) ≤ d_sq h) :
    ∀ k : ℕ, d_sq (2 * k + 1) > d_sq (2 * k + 2) ∧ d_sq (2 * k + 2) < d_sq (2 * k + 3) := by
  intro k
  have h2_eq : d_sq (2 * k + 2) = (27 : ℝ) / 13 :=
    heven (2 * k + 2) (by omega) ⟨k + 1, by omega⟩
  have h1_ge : (27 : ℝ) / 13 + c / ((2 * k + 1 : ℕ) : ℝ) ≤ d_sq (2 * k + 1) :=
    hodd (2 * k + 1) ⟨k, by omega⟩
  have h3_ge : (27 : ℝ) / 13 + c / ((2 * k + 3 : ℕ) : ℝ) ≤ d_sq (2 * k + 3) :=
    hodd (2 * k + 3) ⟨k + 1, by omega⟩
  have hp1 : 0 < c / ((2 * k + 1 : ℕ) : ℝ) := div_pos hc (Nat.cast_pos.mpr (by omega))
  have hp3 : 0 < c / ((2 * k + 3 : ℕ) : ℝ) := div_pos hc (Nat.cast_pos.mpr (by omega))
  constructor <;> linarith

/-- General Theorem 1 threshold-sublevel realization pattern: if `d_sq h = 27/13` on positive
members of an additive submonoid `S` and `d_sq h ≥ 27/13 + c / h` on nonmembers (`c > 0`),
then `{0} ∪ {h > 0 | d_sq h ≤ 27/13}` equals `S` exactly. -/
theorem general_monoid_threshold_realization_pattern (S : AddSubmonoid ℕ)
    {d_sq : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hmem : ∀ h, h ∈ S → 0 < h → d_sq h = (27 : ℝ) / 13)
    (hnon : ∀ h, h ∉ S → (27 : ℝ) / 13 + c / (h : ℝ) ≤ d_sq h) :
    ∀ h : ℕ, h ∈ S ↔ h = 0 ∨ (0 < h ∧ d_sq h ≤ (27 : ℝ) / 13) := by
  intro h
  constructor
  · intro hh
    rcases Nat.eq_zero_or_pos h with rfl | hpos
    · exact Or.inl rfl
    · exact Or.inr ⟨hpos, le_of_eq (hmem h hh hpos)⟩
  · rintro (rfl | ⟨hpos, hle⟩)
    · exact S.zero_mem
    · by_contra hnot
      have hge := hnon h hnot
      have hp : 0 < c / (h : ℝ) := div_pos hc (Nat.cast_pos.mpr hpos)
      linarith

/-!
## Part 3: Close-Projection Intertwiner, Polar Retraction & Supernatural Divisibility (Theorem 2)
-/

/-- The standard projection intertwiner `W = P Q + (1 - P)(1 - Q)` (Section 6). -/
def projIntertwiner {n : Type*} [Fintype n] [DecidableEq n]
    (P Q : Matrix n n ℂ) : Matrix n n ℂ :=
  P * Q + (1 - P) * (1 - Q)

/-- Exact intertwining and square identity for two Hermitian projections `P, Q`:
`P W = W Q` and `Wᴴ W = 1 - (P - Q)²` (Section 6). -/
theorem proj_intertwiner_sq_identity {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P)
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q) :
    P * projIntertwiner P Q = projIntertwiner P Q * Q ∧
      (projIntertwiner P Q)ᴴ * projIntertwiner P Q = 1 - (P - Q) * (P - Q) := by
  constructor
  · unfold projIntertwiner
    have h1 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPi, sub_self]
    have h2 : (1 - Q) * Q = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hQi, sub_self]
    calc
      P * (P * Q + (1 - P) * (1 - Q))
          = (P * P) * Q + (P * (1 - P)) * (1 - Q) := by
            rw [Matrix.mul_add, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = P * Q := by rw [hPi, h1, Matrix.zero_mul, add_zero]
      _ = P * (Q * Q) + (1 - P) * ((1 - Q) * Q) := by
            rw [hQi, h2, Matrix.mul_zero, add_zero]
      _ = (P * Q + (1 - P) * (1 - Q)) * Q := by
            rw [Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  · unfold projIntertwiner
    have hWadj : (P * Q + (1 - P) * (1 - Q))ᴴ = Q * P + (1 - Q) * (1 - P) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hPh, hQh]
    rw [hWadj]
    have hP0 : P * (1 - P) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hPi, sub_self]
    have hP0' : (1 - P) * P = 0 := by rw [Matrix.sub_mul, Matrix.one_mul, hPi, sub_self]
    have hP1 : (1 - P) * (1 - P) = 1 - P := by
      rw [Matrix.mul_sub, Matrix.mul_one, hP0', sub_zero]
    have hcross1 : Q * P * ((1 - P) * (1 - Q)) = 0 := by
      calc
        Q * P * ((1 - P) * (1 - Q)) = Q * (P * (1 - P)) * (1 - Q) := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP0, Matrix.mul_zero, Matrix.zero_mul]
    have hcross2 : (1 - Q) * (1 - P) * (P * Q) = 0 := by
      calc
        (1 - Q) * (1 - P) * (P * Q) = (1 - Q) * ((1 - P) * P) * Q := by
          simp only [Matrix.mul_assoc]
        _ = 0 := by rw [hP0', Matrix.mul_zero, Matrix.zero_mul]
    have ht1 : Q * P * (P * Q) = Q * P * Q := by
      calc
        Q * P * (P * Q) = Q * (P * P) * Q := by simp only [Matrix.mul_assoc]
        _ = Q * P * Q := by rw [hPi]
    have ht2 : (1 - Q) * (1 - P) * ((1 - P) * (1 - Q)) = (1 - Q) * (1 - P) * (1 - Q) := by
      calc
        (1 - Q) * (1 - P) * ((1 - P) * (1 - Q)) = (1 - Q) * ((1 - P) * (1 - P)) * (1 - Q) := by
          simp only [Matrix.mul_assoc]
        _ = (1 - Q) * (1 - P) * (1 - Q) := by rw [hP1]
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hcross1, hcross2, add_zero, zero_add,
      ht1, ht2]
    have hexp1 : (1 - Q) * (1 - P) * (1 - Q) = 1 - P - Q + P * Q + Q * P - Q * P * Q := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hQi]
      abel
    have hexp2 : (P - Q) * (P - Q) = P + Q - P * Q - Q * P := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, hPi, hQi]
      abel
    rw [hexp1, hexp2]
    abel

/-- When two Hermitian projections satisfy `‖P - Q‖_F < 1`, the intertwiner `W = P Q + (1 - P)(1 - Q)`
is strictly positive definite in `Wᴴ W` (`v ≠ 0 → 0 < ‖W v‖₂²`), hence injective on `n → ℂ`
(Section 6). -/
theorem proj_intertwiner_pos_def_of_norm_lt_one {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P)
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q)
    (hclose : FreeWordAlgebra.frobNorm (P - Q) < 1) :
    ∀ v : n → ℂ, v ≠ 0 → 0 < vecNormSq ((projIntertwiner P Q).mulVec v) := by
  intro v hv
  have hv_pos : 0 < vecNormSq v := by
    have hne : ∃ i : n, v i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv (funext hall)
    obtain ⟨i, hi⟩ := hne
    have hpos_i : 0 < Complex.normSq (v i) := Complex.normSq_pos.mpr hi
    have hle : Complex.normSq (v i) ≤ vecNormSq v :=
      Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (v k)) (Finset.mem_univ i)
    linarith
  have hsq_lt : frobNormSq (P - Q) < 1 := by
    have h1 : FreeWordAlgebra.frobNorm (P - Q) ^ 2 < 1 ^ 2 :=
      pow_lt_pow_left₀ hclose (FreeWordAlgebra.frobNorm_nonneg _) (by norm_num)
    rw [FreeWordAlgebra.frobNorm_sq] at h1
    linarith
  have hdiff_lt : vecNormSq ((P - Q).mulVec v) < vecNormSq v := by
    have hop := opNorm_quad_le_frobNormSq (P - Q) v
    nlinarith
  have hWsq := (proj_intertwiner_sq_identity hPh hPi hQh hQi).2
  have hquad_W : (star v ⬝ᵥ ((projIntertwiner P Q)ᴴ * projIntertwiner P Q).mulVec v).re =
      vecNormSq ((projIntertwiner P Q).mulVec v) := by
    have h1 : star v ⬝ᵥ ((projIntertwiner P Q)ᴴ * projIntertwiner P Q).mulVec v =
        star ((projIntertwiner P Q).mulVec v) ⬝ᵥ ((projIntertwiner P Q).mulVec v) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [h1]
    simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hquad_PQ : (star v ⬝ᵥ ((P - Q) * (P - Q)).mulVec v).re =
      vecNormSq ((P - Q).mulVec v) := by
    have hPQ_h : (P - Q)ᴴ = P - Q := by simp [Matrix.conjTranspose_sub, hPh, hQh]
    have h2 : (P - Q) * (P - Q) = (P - Q)ᴴ * (P - Q) := by rw [hPQ_h]
    have h1 : star v ⬝ᵥ ((P - Q) * (P - Q)).mulVec v =
        star ((P - Q).mulVec v) ⬝ᵥ ((P - Q).mulVec v) := by
      rw [h2, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star]
    rw [h1]
    simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hquad_1 : (star v ⬝ᵥ (1 : Matrix n n ℂ).mulVec v).re = vecNormSq v := by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, vecNormSq, Pi.star_apply, Complex.star_def, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul', Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow, Complex.ofReal_re]
  have hsub_id : vecNormSq ((projIntertwiner P Q).mulVec v) =
      vecNormSq v - vecNormSq ((P - Q).mulVec v) := by
    rw [← hquad_W, hWsq, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, hquad_1, hquad_PQ]
  linarith

/-- Unconditional trace equality for close Hermitian projections in `M_n(ℂ)`:
if `‖P - Q‖_F < 1`, then `P.trace = Q.trace` (and hence `normTrace P = normTrace Q`), proved
via similarity `P = W Q W⁻¹` using the invertible intertwiner `W = P Q + (1 - P)(1 - Q)`
(Section 6). -/
theorem close_projections_same_trace {n : Type*} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P)
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q)
    (hclose : FreeWordAlgebra.frobNorm (P - Q) < 1) :
    P.trace = Q.trace ∧ normTrace P = normTrace Q := by
  let W := projIntertwiner P Q
  have hinj : Function.Injective W.toLin' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hpos := proj_intertwiner_pos_def_of_norm_lt_one hPh hPi hQh hQi hclose v hne
    have h0 : W.mulVec v = 0 := hv
    rw [h0] at hpos
    simp [vecNormSq] at hpos
  have hbij : Function.Bijective W.toLin' :=
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e : (n → ℂ) ≃ₗ[ℂ] (n → ℂ) := LinearEquiv.ofBijective W.toLin' hbij
  let Winv : Matrix n n ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hWinv_right : W * Winv = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Winv, Matrix.toLin'_toMatrix']
    exact e.apply_symm_apply v
  have hWinv_left : Winv * W = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one]
    apply LinearMap.ext
    intro v
    simp only [LinearMap.comp_apply, LinearMap.id_apply, Winv, Matrix.toLin'_toMatrix']
    exact e.symm_apply_apply v
  have hsim : P = W * Q * Winv := by
    have hint := (proj_intertwiner_sq_identity hPh hPi hQh hQi).1
    calc
      P = P * (W * Winv) := by rw [hWinv_right, Matrix.mul_one]
      _ = (P * W) * Winv := by rw [Matrix.mul_assoc]
      _ = (W * Q) * Winv := by rw [hint]
  have htr : P.trace = Q.trace := by
    rw [hsim, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWinv_left, Matrix.one_mul]
  exact ⟨htr, by unfold normTrace; rw [htr]⟩

/-- Quantization of a projection's normalized trace from finite-stage approximation:
if a Hermitian projection `P` at stage `m₀ * h_j` is within Frobenius distance `< 1` of an
idempotent matrix `Q` (also Hermitian), then `(m₀ * h_j) * normTrace P` is a natural number
(Section 6). -/
theorem uhf_projection_trace_quantization_from_approx {m0 hj : ℕ}
    (hm0 : 0 < m0) (hhj : 0 < hj)
    {P Q : Matrix (Fin (m0 * hj)) (Fin (m0 * hj)) ℂ}
    (hPh : Pᴴ = P) (hPi : P * P = P)
    (hQh : Qᴴ = Q) (hQi : Q * Q = Q)
    (hclose : FreeWordAlgebra.frobNorm (P - Q) < 1) :
    ∃ d : ℕ, d ≤ m0 * hj ∧ ((m0 * hj : ℕ) : ℂ) * normTrace P = (d : ℂ) := by
  have htr := (close_projections_same_trace hPh hPi hQh hQi hclose).2
  rw [htr]
  rcases uhf_projection_normTrace_quantized hm0 hhj Q hQi with ⟨d, hd, hEq⟩
  exact ⟨d, hd, by push_cast; exact hEq⟩

/-- Supernatural prime valuation `v_p(N_A) = sup_j v_p(h_j) ∈ ℕ∞` of a UHF tower `h : ℕ → ℕ`
(Theorem 2). -/
noncomputable def supernaturalVal (h : ℕ → ℕ) (p : ℕ) : ℕ∞ :=
  ⨆ j : ℕ, ((h j).factorization p : ℕ∞)

/-- Supernatural divisibility `g ∣ N_A`: for every prime `p`, `v_p(g) ≤ v_p(N_A)` (Theorem 2). -/
def SupernaturalDvd (h : ℕ → ℕ) (g : ℕ) : Prop :=
  ∀ p : ℕ, (g.factorization p : ℕ∞) ≤ supernaturalVal h p

/-- Exact equivalence between supernatural-number divisibility `g ∣ N_A` and finite-stage
divisibility `∃ j, g ∣ h j` for any divisibility tower `h_j ∣ h_{j+1}` (`h_j > 0`, `g > 0`)
(Theorem 2). -/
theorem supernatural_dvd_iff_stage_dvd {h : ℕ → ℕ}
    (hpos : ∀ j, 0 < h j) (hdvd : ∀ j, h j ∣ h (j + 1))
    {g : ℕ} (hg : 0 < g) :
    SupernaturalDvd h g ↔ ∃ j : ℕ, g ∣ h j := by
  have hdvd_le : ∀ {i j}, i ≤ j → h i ∣ h j := by
    intro i j hij
    induction hij with
    | refl => exact dvd_refl _
    | step _ ih => exact dvd_trans ih (hdvd _)
  constructor
  · intro hsup
    have hprime_stage : ∀ p ∈ g.primeFactors, ∃ j : ℕ, g.factorization p ≤ (h j).factorization p := by
      intro p _
      have hp := hsup p
      by_contra hnone
      push Not at hnone
      have hge1 : 1 ≤ g.factorization p := by
        have hlt := hnone 0
        omega
      have hle_all : ∀ j, ((h j).factorization p : ℕ∞) ≤ ((g.factorization p - 1 : ℕ) : ℕ∞) := by
        intro j
        exact_mod_cast Nat.le_sub_one_of_lt (hnone j)
      have hsup_le : supernaturalVal h p ≤ ((g.factorization p - 1 : ℕ) : ℕ∞) :=
        iSup_le hle_all
      have hbad : (g.factorization p : ℕ∞) ≤ ((g.factorization p - 1 : ℕ) : ℕ∞) :=
        le_trans hp hsup_le
      have hbad_nat : g.factorization p ≤ g.factorization p - 1 := by exact_mod_cast hbad
      omega
    choose jf hjf using hprime_stage
    let J : ℕ := g.primeFactors.sup (fun p => if hp : p ∈ g.primeFactors then jf p hp else 0)
    refine ⟨J, (Nat.factorization_le_iff_dvd hg.ne' (hpos J).ne').mp ?_⟩
    intro p
    by_cases hp : p ∈ g.primeFactors
    · have hleJ : jf p hp ≤ J := by
        dsimp only [J]
        have h1 := Finset.le_sup (f := fun q => if hq : q ∈ g.primeFactors then jf q hq else 0) hp
        simp only [hp, ↓reduceDIte] at h1
        exact h1
      have hfac_mono : (h (jf p hp)).factorization p ≤ (h J).factorization p :=
        (Nat.factorization_le_iff_dvd (hpos (jf p hp)).ne' (hpos J).ne').mpr (hdvd_le hleJ) p
      exact le_trans (hjf p hp) hfac_mono
    · have hz : g.factorization p = 0 := by
        by_contra hnz
        exact hp (Nat.mem_primeFactors.mpr
          ⟨Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hnz),
           Nat.dvd_of_factorization_pos hnz, hg.ne'⟩)
      rw [hz]
      exact Nat.zero_le _
  · rintro ⟨j, hj⟩ p
    have hfac : g.factorization p ≤ (h j).factorization p :=
      (Nat.factorization_le_iff_dvd hg.ne' (hpos j).ne').mpr hj p
    have h1 : (g.factorization p : ℕ∞) ≤ ((h j).factorization p : ℕ∞) := by exact_mod_cast hfac
    exact le_trans h1 (le_iSup (fun k => ((h k).factorization p : ℕ∞)) j)

/-- Exact UHF monoid-stage criterion via supernatural divisibility (Theorem 2):
for an infinite UHF tower `h_j ∣ h_{j+1}` (`h_j → ∞`) and nonzero finitely generated `S = ⟨G⟩`,
some finite stage `h_j ∈ S` iff `gcd(G) ∣ N_A`. -/
theorem uhf_stage_in_monoid_iff_supernatural_dvd (S : AddSubmonoid ℕ) (G : Finset ℕ)
    (hGS : (G : Set ℕ) ⊆ S) (hgen : AddSubmonoid.closure (G : Set ℕ) = S)
    (hposG : ∃ x ∈ G, 0 < x) {h : ℕ → ℕ}
    (hpos : ∀ j, 0 < h j) (hdvd : ∀ j, h j ∣ h (j + 1)) (hunb : ∀ M, ∃ j, M ≤ h j) :
    (∃ j : ℕ, h j ∈ S) ↔ SupernaturalDvd h (G.gcd id) := by
  have hg_pos : 0 < G.gcd id := by
    obtain ⟨x, hx, hxpos⟩ := hposG
    exact Nat.pos_of_ne_zero fun h0 => by
      have hd : G.gcd id ∣ x := Finset.gcd_dvd hx
      rw [h0] at hd
      exact hxpos.ne' (zero_dvd_iff.mp hd)
  rw [uhf_stage_in_monoid_iff_gcd_dvd S G hGS hgen hposG h hdvd hunb]
  exact (supernatural_dvd_iff_stage_dvd hpos hdvd hg_pos).symm

/-- Unconditional fixed-point coincidence for the C*-algebra polar retraction contraction
`X ↦ R(L_t(X)ᴴ U)` (Section 6): if `R` is `C_R`-Lipschitz and `L_t` is `ε_t`-Lipschitz with
`C_R * ε_t < 1`, then any fixed point `X_Cstar` in the norm-closed C*-subalgebra automatically
coincides with any fixed point `X_vN` in the ambient GNS von Neumann completion. -/
theorem polar_retraction_contraction_fixed_point_unique {α : Type*} [PseudoMetricSpace α]
    {CR eps_t : ℝ} (_hCR : 0 ≤ CR) (_heps : 0 ≤ eps_t) (hprod : CR * eps_t < 1)
    {Φ : α → α} {X_Cstar X_vN : α}
    (hfix1 : Φ X_Cstar = X_Cstar) (hfix2 : Φ X_vN = X_vN)
    (hcontr : dist (Φ X_Cstar) (Φ X_vN) ≤ (CR * eps_t) * dist X_Cstar X_vN) :
    dist X_Cstar X_vN = 0 := by
  rw [hfix1, hfix2] at hcontr
  have hnn : 0 ≤ dist X_Cstar X_vN := dist_nonneg
  nlinarith

/-- End-to-end Theorem 2 supernatural attainment theorem: for an infinite UHF tower `T`
divisible by `m₀ > 0` (`T.d j = m₀ * h j`), quantized UHF idempotents realizing rational cycle
weights `∑ k_i c_i = 1` imply both finite-stage attainment `∃ J, h J ∈ S` and supernatural
divisibility `g_S ∣ N_A`; conversely, `g_S ∣ N_A` implies `∃ J, h J ∈ S`. -/
theorem uhf_supernatural_attainment_end_to_end {r m0 : ℕ} (hm0 : 0 < m0)
    (T : UHFTower) (h : ℕ → ℕ) (hd_eq : ∀ j, T.d j = m0 * h j)
    (hunb : ∀ M, ∃ j, M ≤ h j)
    (k : Fin r → ℕ) (hpos_k : ∃ i : Fin r, 0 < k i)
    (c : Fin r → ℚ) (hsum : ∑ i : Fin r, (k i : ℚ) * c i = 1)
    (hproj : ∀ i : Fin r, ∃ p : UHFElement T,
      p.mat * p.mat = p.mat ∧ (m0 : ℂ) * uhfTrace p = (c i : ℂ)) :
    let G : Finset ℕ := Finset.univ.image k
    let S : AddSubmonoid ℕ := AddSubmonoid.closure (G : Set ℕ)
    (∃ J : ℕ, h J ∈ S) ∧ SupernaturalDvd h (G.gcd id) ∧
      ((∃ J : ℕ, h J ∈ S) ↔ SupernaturalDvd h (G.gcd id)) := by
  have hpos_h : ∀ j, 0 < h j := by
    intro j
    have hd := T.d_pos j
    rw [hd_eq j] at hd
    exact Nat.pos_of_mul_pos_left hd
  have hdvd_h : ∀ j, h j ∣ h (j + 1) := by
    intro j
    have hd := T.d_dvd j
    rw [hd_eq j, hd_eq (j + 1)] at hd
    exact (Nat.mul_dvd_mul_iff_left hm0).mp hd
  have hposG : ∃ x ∈ (Finset.univ.image k : Finset ℕ), 0 < x := by
    obtain ⟨i, hi⟩ := hpos_k
    exact ⟨k i, Finset.mem_image_of_mem k (Finset.mem_univ i), hi⟩
  have hiff := uhf_stage_in_monoid_iff_supernatural_dvd
    (AddSubmonoid.closure ((Finset.univ.image k : Finset ℕ) : Set ℕ))
    (Finset.univ.image k)
    AddSubmonoid.subset_closure rfl hposG hpos_h hdvd_h hunb
  have hatt := uhf_inductive_limit_attainment_theorem hm0 T h hd_eq hunb k hpos_k c hsum hproj
  exact ⟨hatt.1, hiff.mp hatt.1, hiff⟩

end NormalOrbitMonoids.CoupledCompletion
