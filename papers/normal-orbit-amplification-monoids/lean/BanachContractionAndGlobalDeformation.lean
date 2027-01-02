import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import TraceEstimatesAndPinching
import AnalyticBoundsAndRigidity
import FreeWordBanachAlgebra

namespace NormalOrbitMonoids.BanachGlobal

open Matrix NormalOrbitMonoids.TraceEstimates NormalOrbitMonoids.AnalyticBounds
  NormalOrbitMonoids.FreeWordAlgebra

private lemma sqrt_normSq_eq_norm (c : ℂ) : Real.sqrt (Complex.normSq c) = ‖c‖ := by
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg c)]

/-!
## Part 1: Completed Weighted Free-Word Series Space (`ℓ¹_R`, Sections 2 & 3.2)
-/

/-- Weighted term magnitude `‖f w‖ · R^{|w|}` for a free-word series `f : Word3 → ℂ`. -/
noncomputable def wordTermWeight (R : ℝ) (f : Word3 → ℂ) (w : Word3) : ℝ :=
  ‖f w‖ * R ^ w.length

/-- Membership in the completed weighted free-word Banach space `ℓ¹_R`:
`∑_w ‖f w‖ R^{|w|} < ∞`. -/
def IsWordSeries (R : ℝ) (f : Word3 → ℂ) : Prop :=
  Summable (wordTermWeight R f)

/-- The weighted `ℓ¹_R` norm on free-word series: `‖f‖_R = ∑' w, ‖f w‖ · R^{|w|}`. -/
noncomputable def wordSeriesNorm (R : ℝ) (f : Word3 → ℂ) : ℝ :=
  ∑' w : Word3, wordTermWeight R f w

/-- Adjoint involution on free-word series: `(f*)_w = star (f_{w.reverse})`. -/
def adjointSeries (f : Word3 → ℂ) : Word3 → ℂ :=
  fun w => star (f w.reverse)

/-- Reversal equivalence on `Word3`. -/
private def reverseWordEquiv : Word3 ≃ Word3 where
  toFun := List.reverse
  invFun := List.reverse
  left_inv := List.reverse_reverse
  right_inv := List.reverse_reverse

/-- Closure of the completed weighted free-word space `ℓ¹_R` under addition. -/
theorem wordSeries_summable_add {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    IsWordSeries R (fun w => f w + g w) := by
  refine Summable.of_nonneg_of_le (fun w => mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    (fun w => ?_) (hf.add hg)
  unfold wordTermWeight
  have htri : ‖f w + g w‖ ≤ ‖f w‖ + ‖g w‖ := norm_add_le (f w) (g w)
  have hpow : 0 ≤ R ^ w.length := pow_nonneg hR _
  have hmul := mul_le_mul_of_nonneg_right htri hpow
  linarith

/-- Closure of the completed weighted free-word space `ℓ¹_R` under scalar multiplication. -/
theorem wordSeries_summable_smul {R : ℝ} (c : ℂ) {f : Word3 → ℂ}
    (hf : IsWordSeries R f) :
    IsWordSeries R (fun w => c * f w) := by
  have heq : wordTermWeight R (fun w => c * f w) = fun w => ‖c‖ * wordTermWeight R f w := by
    ext w
    simp only [wordTermWeight, norm_mul, mul_assoc]
  unfold IsWordSeries
  rw [heq]
  exact hf.mul_left ‖c‖

/-- Closure of the completed weighted free-word space `ℓ¹_R` under word-reversing adjoint. -/
theorem wordSeries_summable_adjoint {R : ℝ} {f : Word3 → ℂ}
    (hf : IsWordSeries R f) :
    IsWordSeries R (adjointSeries f) := by
  have heq : wordTermWeight R (adjointSeries f) = fun w => wordTermWeight R f (reverseWordEquiv w) := by
    ext w
    simp only [wordTermWeight, adjointSeries, reverseWordEquiv, Equiv.coe_fn_mk,
      norm_star, List.length_reverse]
  unfold IsWordSeries
  rw [heq]
  exact reverseWordEquiv.summable_iff.mpr hf

/-- Nonnegativity of the completed weighted free-word norm `‖f‖_R ≥ 0`. -/
theorem wordSeriesNorm_nonneg {R : ℝ} (hR : 0 ≤ R) (f : Word3 → ℂ) :
    0 ≤ wordSeriesNorm R f :=
  tsum_nonneg fun w => mul_nonneg (norm_nonneg (f w)) (pow_nonneg hR w.length)

/-- Triangle inequality in the completed weighted free-word space `ℓ¹_R`:
`‖f + g‖_R ≤ ‖f‖_R + ‖g‖_R`. -/
theorem wordSeriesNorm_add_le {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    wordSeriesNorm R (fun w => f w + g w) ≤ wordSeriesNorm R f + wordSeriesNorm R g := by
  have hsum_add : IsWordSeries R (fun w => f w + g w) := wordSeries_summable_add hR hf hg
  have hle : ∑' w : Word3, wordTermWeight R (fun w => f w + g w) w ≤
      ∑' w : Word3, (wordTermWeight R f w + wordTermWeight R g w) := by
    refine Summable.tsum_le_tsum (fun w => ?_) hsum_add (hf.add hg)
    unfold wordTermWeight
    have hmul := mul_le_mul_of_nonneg_right (norm_add_le (f w) (g w)) (pow_nonneg hR w.length)
    linarith
  rw [Summable.tsum_add hf hg] at hle
  exact hle

/-- Scalar homogeneity of the completed weighted free-word norm: `‖c · f‖_R = ‖c‖ · ‖f‖_R`. -/
theorem wordSeriesNorm_smul {R : ℝ} (c : ℂ) (f : Word3 → ℂ) :
    wordSeriesNorm R (fun w => c * f w) = ‖c‖ * wordSeriesNorm R f := by
  unfold wordSeriesNorm
  have heq : (fun w => wordTermWeight R (fun w => c * f w) w) =
      fun w => ‖c‖ * wordTermWeight R f w := by
    ext w
    simp only [wordTermWeight, norm_mul, mul_assoc]
  rw [heq, tsum_mul_left]

/-- Exact adjoint isometry in the completed weighted free-word space `ℓ¹_R`:
`‖f*‖_R = ‖f‖_R`. -/
theorem wordSeriesNorm_adjoint {R : ℝ} (f : Word3 → ℂ) :
    wordSeriesNorm R (adjointSeries f) = wordSeriesNorm R f := by
  unfold wordSeriesNorm
  have heq : (fun w => wordTermWeight R (adjointSeries f) w) =
      fun w => wordTermWeight R f (reverseWordEquiv w) := by
    ext w
    simp only [wordTermWeight, adjointSeries, reverseWordEquiv, Equiv.coe_fn_mk,
      norm_star, List.length_reverse]
  rw [heq]
  exact reverseWordEquiv.tsum_eq (wordTermWeight R f)

private lemma frobNorm_evalWord_le_card {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M : ℝ) (hB : SpectralBoundedTriple Y M) (w : Word3) :
    frobNorm (evalWord Y w) ≤ M ^ w.length * Real.sqrt (Fintype.card n : ℝ) := by
  have h := frobNorm_evalWord_mul_le Y M hB w (1 : Matrix n n ℂ)
  rw [Matrix.mul_one] at h
  have hone : frobNorm (1 : Matrix n n ℂ) = Real.sqrt (Fintype.card n : ℝ) := by
    unfold frobNorm frobNormSq
    have hrow : ∀ i : n, ∑ j : n, Complex.normSq ((1 : Matrix n n ℂ) i j) = 1 := by
      intro i
      have hterm : ∀ j : n, Complex.normSq ((1 : Matrix n n ℂ) i j) = if i = j then 1 else 0 := by
        intro j
        by_cases hij : i = j
        · subst hij; simp
        · simp [Matrix.one_apply_ne hij, hij]
      rw [Finset.sum_congr rfl fun j _ => hterm j]
      simp
    rw [Finset.sum_congr rfl fun i _ => hrow i]
    simp
  rwa [hone] at h

/-- Absolute Frobenius summability of matrix evaluation for every completed weighted
free-word series `f ∈ ℓ¹_R` at any triple `Y` with spectral bound `M ≤ R` (Section 2). -/
theorem wordSeries_eval_summable {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M R : ℝ) (hB : SpectralBoundedTriple Y M) (hMR : M ≤ R)
    {f : Word3 → ℂ} (hf : IsWordSeries R f) :
    Summable (fun w : Word3 => frobNorm (f w • evalWord Y w)) := by
  refine Summable.of_nonneg_of_le (fun w => frobNorm_nonneg _) (fun w => ?_)
    (hf.mul_right (Real.sqrt (Fintype.card n : ℝ)))
  rw [frobNorm_smul, sqrt_normSq_eq_norm]
  have hw := frobNorm_evalWord_le_card Y M hB w
  have hpow : M ^ w.length ≤ R ^ w.length := pow_le_pow_left₀ hB.M_nonneg hMR w.length
  have h1 : ‖f w‖ * frobNorm (evalWord Y w) ≤
      ‖f w‖ * (M ^ w.length * Real.sqrt (Fintype.card n : ℝ)) :=
    mul_le_mul_of_nonneg_left hw (norm_nonneg (f w))
  have h2 : M ^ w.length * Real.sqrt (Fintype.card n : ℝ) ≤
      R ^ w.length * Real.sqrt (Fintype.card n : ℝ) :=
    mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
  have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (f w))
  unfold wordTermWeight
  linarith

/-- Dimension-uniform Frobenius evaluation bound for infinite weighted free-word series:
`∑' w, ‖f w • evalWord Y w‖_F ≤ ‖f‖_R · √(card n)` (Section 2). -/
theorem wordSeries_eval_tsum_le {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M R : ℝ) (hB : SpectralBoundedTriple Y M) (hMR : M ≤ R)
    {f : Word3 → ℂ} (hf : IsWordSeries R f) :
    (∑' w : Word3, frobNorm (f w • evalWord Y w)) ≤
      wordSeriesNorm R f * Real.sqrt (Fintype.card n : ℝ) := by
  have hsum := wordSeries_eval_summable Y M R hB hMR hf
  have hle : (∑' w : Word3, frobNorm (f w • evalWord Y w)) ≤
      ∑' w : Word3, (wordTermWeight R f w * Real.sqrt (Fintype.card n : ℝ)) := by
    refine Summable.tsum_le_tsum (fun w => ?_) hsum (hf.mul_right _)
    rw [frobNorm_smul, sqrt_normSq_eq_norm]
    have hw := frobNorm_evalWord_le_card Y M hB w
    have hpow : M ^ w.length ≤ R ^ w.length := pow_le_pow_left₀ hB.M_nonneg hMR w.length
    have h1 : ‖f w‖ * frobNorm (evalWord Y w) ≤
        ‖f w‖ * (M ^ w.length * Real.sqrt (Fintype.card n : ℝ)) :=
      mul_le_mul_of_nonneg_left hw (norm_nonneg (f w))
    have h2 : M ^ w.length * Real.sqrt (Fintype.card n : ℝ) ≤
        R ^ w.length * Real.sqrt (Fintype.card n : ℝ) :=
      mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (f w))
    unfold wordTermWeight
    linarith
  rw [tsum_mul_right] at hle
  exact hle

/-!
## Part 2: Banach Fixed-Point Existence, Neumann Inverse & IFT Slice (Sections 3.2, 5.2, 6)
-/

private lemma geom_sum_mul_one_sub (q : ℝ) (k : ℕ) :
    (1 - q) * (∑ j ∈ Finset.range k, q ^ j) = 1 - q ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring

/-- Unconditional Banach contraction fixed-point existence and uniqueness on a closed ball
in any complete metric space (Sections 3.2, 4 & 6). -/
theorem banach_contraction_ball_exists_unique {α : Type*} [MetricSpace α] [CompleteSpace α]
    (f : α → α) (x₀ : α) (r q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r)
    (hball : dist (f x₀) x₀ ≤ (1 - q) * r)
    (hlip : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (f x) (f y) ≤ q * dist x y) :
    ∃! x, x ∈ Metric.closedBall x₀ r ∧ f x = x := by
  let u : ℕ → α := fun k => f^[k] x₀
  have hiter : ∀ k : ℕ,
      u k ∈ Metric.closedBall x₀ r ∧
      dist (u k) x₀ ≤ (∑ j ∈ Finset.range k, q ^ j) * dist (f x₀) x₀ ∧
      dist (u k) (u (k + 1)) ≤ q ^ k * dist (f x₀) x₀ := by
    intro k
    induction k with
    | zero =>
        refine ⟨Metric.mem_closedBall_self hr, ?_, ?_⟩
        · simp [u]
        · simp [u, dist_comm]
    | succ k ih =>
        rcases ih with ⟨hk_mem, hk_x0, hk_step⟩
        have hstep_tri : dist (u (k + 1)) x₀ ≤
            (∑ j ∈ Finset.range (k + 1), q ^ j) * dist (f x₀) x₀ := by
          have htri := dist_triangle (u (k + 1)) (u k) x₀
          rw [dist_comm (u (k + 1)) (u k)] at htri
          rw [Finset.sum_range_succ, add_mul]
          linarith
        have hsum_le : (∑ j ∈ Finset.range (k + 1), q ^ j) * dist (f x₀) x₀ ≤ r := by
          have hpos : 0 < 1 - q := by linarith
          have hgeom := geom_sum_mul_one_sub q (k + 1)
          have hsum_nn : 0 ≤ ∑ j ∈ Finset.range (k + 1), q ^ j :=
            Finset.sum_nonneg fun j _ => pow_nonneg hq0 j
          have hmul := mul_le_mul_of_nonneg_left hball hsum_nn
          have hrew : (∑ j ∈ Finset.range (k + 1), q ^ j) * ((1 - q) * r) =
              (1 - q ^ (k + 1)) * r := by
            nlinarith
          have hpow_nn : 0 ≤ q ^ (k + 1) := pow_nonneg hq0 (k + 1)
          nlinarith
        have hmem_succ : u (k + 1) ∈ Metric.closedBall x₀ r := by
          rw [Metric.mem_closedBall]
          exact le_trans hstep_tri hsum_le
        have hstep_succ : dist (u (k + 1)) (u (k + 2)) ≤ q ^ (k + 1) * dist (f x₀) x₀ := by
          have hfu : u (k + 1) = f (u k) := Function.iterate_succ_apply' f k x₀
          have hfu2 : u (k + 2) = f (u (k + 1)) := Function.iterate_succ_apply' f (k + 1) x₀
          rw [hfu, hfu2]
          have hl := hlip (u k) hk_mem (u (k + 1)) hmem_succ
          have hqstep := mul_le_mul_of_nonneg_left hk_step hq0
          rw [pow_succ']
          nlinarith
        exact ⟨hmem_succ, hstep_tri, hstep_succ⟩
  have hcauchy : CauchySeq u := by
    refine cauchySeq_of_le_geometric q (dist (f x₀) x₀) hq1 (fun k => ?_)
    have h := (hiter k).2.2
    linarith
  rcases CompleteSpace.complete hcauchy with ⟨x, hx⟩
  have hx_mem : x ∈ Metric.closedBall x₀ r :=
    Metric.isClosed_closedBall.mem_of_tendsto hx (Filter.Eventually.of_forall fun k => (hiter k).1)
  have hfx_lim : Filter.Tendsto (fun k => f (u k)) Filter.atTop (nhds (f x)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hdist_lim : Filter.Tendsto (fun k => dist (u k) x) Filter.atTop (nhds 0) :=
      tendsto_iff_dist_tendsto_zero.mp hx
    have hq_lim : Filter.Tendsto (fun k => q * dist (u k) x) Filter.atTop (nhds 0) := by
      simpa using hdist_lim.const_mul q
    have hev := (Metric.tendsto_nhds.mp hq_lim) ε hε
    filter_upwards [hev] with k hk
    have hl := hlip (u k) (hiter k).1 x hx_mem
    have hnn : 0 ≤ q * dist (u k) x := mul_nonneg hq0 dist_nonneg
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hk
    linarith
  have hshift_lim : Filter.Tendsto (fun k => f (u k)) Filter.atTop (nhds x) := by
    have h1 : (fun k => f (u k)) = fun k => u (k + 1) := by
      ext k
      exact (Function.iterate_succ_apply' f k x₀).symm
    rw [h1]
    exact Filter.Tendsto.comp hx (Filter.tendsto_add_atTop_nat 1)
  have hfx : f x = x := tendsto_nhds_unique hfx_lim hshift_lim
  refine ⟨x, ⟨hx_mem, hfx⟩, ?_⟩
  intro y ⟨hy_mem, hfy⟩
  have hl := hlip y hy_mem x hx_mem
  rw [hfy, hfx] at hl
  have hnn : 0 ≤ dist y x := dist_nonneg
  have hzero : dist y x = 0 := by nlinarith
  exact dist_eq_zero.mp hzero

/-- Geometric convergence rate of Picard iterates toward a contraction fixed point on a closed ball. -/
theorem banach_contraction_iter_bound {α : Type*} [MetricSpace α]
    (f : α → α) (x₀ x : α) (r q : ℝ) (hq0 : 0 ≤ q)
    (hx_mem : x ∈ Metric.closedBall x₀ r) (hfx : f x = x)
    (hlip : ∀ u ∈ Metric.closedBall x₀ r, ∀ v ∈ Metric.closedBall x₀ r,
      dist (f u) (f v) ≤ q * dist u v)
    (hstay : ∀ k : ℕ, f^[k] x₀ ∈ Metric.closedBall x₀ r) (k : ℕ) :
    dist (f^[k] x₀) x ≤ q ^ k * dist x₀ x := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply']
      conv_lhs => rw [← hfx]
      have hl := hlip (f^[k] x₀) (hstay k) x hx_mem
      have hmul := mul_le_mul_of_nonneg_left ih hq0
      rw [pow_succ']
      nlinarith

/-- Summability of the Neumann series `∑' k, A^k` in any complete normed ring with `‖A‖ < 1`
(Sections 3.2 & 5.2). -/
theorem neumann_series_summable {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (A : R) (hA : ‖A‖ < 1) :
    Summable (fun k : ℕ => A ^ k) := by
  refine Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg A) hA) (fun k => ?_)
  cases k with
  | zero => simp
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

/-- Left inverse identity for the convergent Neumann series: `(1 - A) * (∑' k, A^k) = 1`. -/
theorem neumann_series_mul_left {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (A : R) (hA : ‖A‖ < 1) :
    (1 - A) * (∑' k : ℕ, A ^ k) = 1 := by
  have hsum := neumann_series_summable A hA
  have htend : Filter.Tendsto (fun m => ∑ k ∈ Finset.range m, A ^ k)
      Filter.atTop (nhds (∑' k : ℕ, A ^ k)) := hsum.hasSum.tendsto_sum_nat
  have hmul : Filter.Tendsto (fun m => (1 - A) * ∑ k ∈ Finset.range m, A ^ k)
      Filter.atTop (nhds ((1 - A) * ∑' k : ℕ, A ^ k)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp htend
  have hpow_zero : Filter.Tendsto (fun m : ℕ => A ^ m) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg (A ^ m)) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA)
    cases m with
    | zero => simp
    | succ m => exact norm_pow_le' A (Nat.succ_pos m)
  have hsub : Filter.Tendsto (fun m : ℕ => (1 : R) - A ^ m) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow_zero
  have heq : (fun m => (1 - A) * ∑ k ∈ Finset.range m, A ^ k) = fun m => (1 : R) - A ^ m := by
    ext m
    exact neumann_series_mul_sub A m
  rw [heq] at hmul
  exact tendsto_nhds_unique hmul hsub

private lemma neumann_series_sub_mul {R : Type*} [Ring R] (A : R) (m : ℕ) :
    (∑ k ∈ Finset.range m, A ^ k) * (1 - A) = 1 - A ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel

/-- Right inverse identity for the convergent Neumann series: `(∑' k, A^k) * (1 - A) = 1`. -/
theorem neumann_series_mul_right {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (A : R) (hA : ‖A‖ < 1) :
    (∑' k : ℕ, A ^ k) * (1 - A) = 1 := by
  have hsum := neumann_series_summable A hA
  have htend : Filter.Tendsto (fun m => ∑ k ∈ Finset.range m, A ^ k)
      Filter.atTop (nhds (∑' k : ℕ, A ^ k)) := hsum.hasSum.tendsto_sum_nat
  have hmul : Filter.Tendsto (fun m => (∑ k ∈ Finset.range m, A ^ k) * (1 - A))
      Filter.atTop (nhds ((∑' k : ℕ, A ^ k) * (1 - A))) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.comp htend
  have hpow_zero : Filter.Tendsto (fun m : ℕ => A ^ m) Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun m => norm_nonneg (A ^ m)) (fun m => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg A) hA)
    cases m with
    | zero => simp
    | succ m => exact norm_pow_le' A (Nat.succ_pos m)
  have hsub : Filter.Tendsto (fun m : ℕ => (1 : R) - A ^ m) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hpow_zero
  have heq : (fun m => (∑ k ∈ Finset.range m, A ^ k) * (1 - A)) = fun m => (1 : R) - A ^ m := by
    ext m
    exact neumann_series_sub_mul A m
  rw [heq] at hmul
  exact tendsto_nhds_unique hmul hsub

/-- Operator-norm bound for the convergent Neumann inverse:
`‖∑' k, A^k‖ ≤ (1 - ‖A‖)⁻¹` (Section 5.2). -/
theorem neumann_series_norm_le {R : Type*} [NormedRing R] [NormOneClass R] [CompleteSpace R]
    (A : R) (hA : ‖A‖ < 1) :
    ‖∑' k : ℕ, A ^ k‖ ≤ (1 - ‖A‖)⁻¹ := by
  have hgeom := summable_geometric_of_lt_one (norm_nonneg A) hA
  have hnorm_sum : Summable (fun k : ℕ => ‖A ^ k‖) := by
    refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_) hgeom
    cases k with
    | zero => simp
    | succ k => exact norm_pow_le' A (Nat.succ_pos k)
  have h1 : ‖∑' k : ℕ, A ^ k‖ ≤ ∑' k : ℕ, ‖A ^ k‖ := norm_tsum_le_tsum_norm hnorm_sum
  have h2 : ∑' k : ℕ, ‖A ^ k‖ ≤ ∑' k : ℕ, ‖A‖ ^ k := by
    refine Summable.tsum_le_tsum (fun k => ?_) hnorm_sum hgeom
    cases k with
    | zero => simp
    | succ k => exact norm_pow_le' A (Nat.succ_pos k)
  rw [tsum_geometric_of_lt_one (norm_nonneg A) hA] at h2
  exact le_trans h1 h2

/-- Parameterized Banach Implicit Function Theorem slice (Sections 3.2 & 4):
a family of uniform contractions `Φ p` on `closedBall x₀ r` admits a unique implicit
solution branch `p ↦ x(p) ∈ closedBall x₀ r` with `Φ p (x p) = x p`. -/
theorem ift_contraction_slice_exists {P α : Type*} [MetricSpace α] [CompleteSpace α]
    (Φ : P → α → α) (x₀ : α) (r q : ℝ)
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 ≤ r)
    (hball : ∀ p : P, dist (Φ p x₀) x₀ ≤ (1 - q) * r)
    (hlip : ∀ p : P, ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (Φ p x) (Φ p y) ≤ q * dist x y) :
    ∀ p : P, ∃! x, x ∈ Metric.closedBall x₀ r ∧ Φ p x = x :=
  fun p => banach_contraction_ball_exists_unique (Φ p) x₀ r q hq0 hq1 hr (hball p) (hlip p)

/-- Parameter Lipschitz stability of the implicit solution branch:
`(1 - q) * dist x₁ x₂ ≤ dist (Φ p₁ x₂) (Φ p₂ x₂)` (Sections 3.2 & 5.3). -/
theorem ift_contraction_slice_lipschitz {P α : Type*} [MetricSpace α]
    (Φ : P → α → α) (x₀ : α) (r q : ℝ)
    (hlip : ∀ p : P, ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (Φ p x) (Φ p y) ≤ q * dist x y)
    {p₁ p₂ : P} {x₁ x₂ : α}
    (hx₁_mem : x₁ ∈ Metric.closedBall x₀ r) (hx₂_mem : x₂ ∈ Metric.closedBall x₀ r)
    (hx₁ : Φ p₁ x₁ = x₁) (hx₂ : Φ p₂ x₂ = x₂) :
    (1 - q) * dist x₁ x₂ ≤ dist (Φ p₁ x₂) (Φ p₂ x₂) := by
  have htri : dist x₁ x₂ ≤ dist (Φ p₁ x₁) (Φ p₁ x₂) + dist (Φ p₁ x₂) (Φ p₂ x₂) := by
    rw [hx₁, hx₂]
    exact dist_triangle x₁ (Φ p₁ x₂) x₂
  have hl := hlip p₁ x₁ hx₁_mem x₂ hx₂_mem
  linarith

/-!
## Part 3: Second-Order Taylor Remainder & Global Objective Lower Bound (Section 5.2, eq. `eq:global`)
-/

private lemma le_zero_of_hasDerivAt_nonpos {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0)
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' s) s)
    (hle : ∀ s ∈ Set.Icc (0 : ℝ) 1, f' s ≤ 0) :
    ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≤ 0 := by
  intro s hs
  suffices hε : ∀ ε : ℝ, 0 < ε → f s ≤ ε * s by
    by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · linarith
    · have h1 := hε (f s / (2 * s)) (by positivity)
      have h2 : f s / (2 * s) * s = f s / 2 := by field_simp
      linarith
  intro ε hε
  let g : ℝ → ℝ := fun t => f t - ε * t
  have hg0 : g 0 = 0 := by simp [g, hf0]
  have hgd : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (f' t - ε) t := by
    intro t ht
    have d1 := hd t ht
    have d2 : HasDerivAt (fun x : ℝ => ε * x) (ε * 1) t := (hasDerivAt_id t).const_mul ε
    convert d1.sub d2 using 1
    ring
  let A : Set ℝ := {t ∈ Set.Icc (0 : ℝ) s | ∀ u ∈ Set.Icc (0 : ℝ) t, g u ≤ 0}
  have h0A : (0 : ℝ) ∈ A := by
    refine ⟨⟨le_refl 0, hs.1⟩, fun u hu => ?_⟩
    have : u = 0 := le_antisymm hu.2 hu.1
    rw [this, hg0]
  have hAbdd : BddAbove A := ⟨s, fun t ht => ht.1.2⟩
  let c : ℝ := sSup A
  have hc0 : 0 ≤ c := le_csSup hAbdd h0A
  have hcs : c ≤ s := csSup_le ⟨0, h0A⟩ (fun t ht => ht.1.2)
  have hc1 : c ∈ Set.Icc (0 : ℝ) 1 := ⟨hc0, le_trans hcs hs.2⟩
  have hlt_c : ∀ u ∈ Set.Ico (0 : ℝ) c, g u ≤ 0 := by
    intro u hu
    rcases exists_lt_of_lt_csSup ⟨0, h0A⟩ hu.2 with ⟨a, haA, hua⟩
    exact haA.2 u ⟨hu.1, le_of_lt hua⟩
  have hgc : g c ≤ 0 := by
    by_contra hpos
    push Not at hpos
    rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
    · rw [← hc_eq, hg0] at hpos; linarith
    · have hcont : ContinuousAt g c := (hgd c hc1).continuousAt
      have hnhds := (Metric.tendsto_nhds.mp hcont.tendsto) (g c) hpos
      rw [Metric.eventually_nhds_iff] at hnhds
      rcases hnhds with ⟨δ, hδ, hball⟩
      let u := max 0 (c - δ / 2)
      have hu_lt : u < c := max_lt hc_pos (by linarith)
      have hu_ge : 0 ≤ u := le_max_left _ _
      have hu_dist : dist u c < δ := by
        rw [Real.dist_eq, abs_lt]
        have : c - δ / 2 ≤ u := le_max_right _ _
        constructor <;> linarith
      have hgu_pos : 0 < g u := by
        have hb := hball hu_dist
        rw [Real.dist_eq, abs_lt] at hb
        linarith
      have hgu_le : g u ≤ 0 := hlt_c u ⟨hu_ge, hu_lt⟩
      linarith
  rcases eq_or_lt_of_le hcs with hc_eq | hcs_lt
  · rw [hc_eq] at hgc; simp only [g] at hgc; linarith
  · have hderiv_neg : f' c - ε < 0 := by linarith [hle c hc1]
    have htend := hasDerivAt_iff_tendsto.mp (hgd c hc1)
    have hev := (Metric.tendsto_nhds.mp htend) (-(f' c - ε) / 2) (by linarith)
    rw [Metric.eventually_nhds_iff] at hev
    rcases hev with ⟨δ, hδ, hball⟩
    let c' := min s (c + δ / 2)
    have hc_lt_c' : c < c' := lt_min hcs_lt (by linarith)
    have hc'_le_s : c' ≤ s := min_le_left _ _
    have hc'_mem : c' ∈ A := by
      refine ⟨⟨le_trans hc0 (le_of_lt hc_lt_c'), hc'_le_s⟩, fun u hu => ?_⟩
      rcases lt_trichotomy u c with huc | rfl | hcu
      · exact hlt_c u ⟨hu.1, huc⟩
      · exact hgc
      · have hu_dist : dist u c < δ := by
          rw [Real.dist_eq, abs_lt]
          have : c' ≤ c + δ / 2 := min_le_right _ _
          constructor <;> linarith [hu.2]
        have hb := hball hu_dist
        have huc_pos : 0 < u - c := sub_pos.mpr hcu
        have hnn : 0 ≤ ‖u - c‖⁻¹ * ‖g u - g c - (u - c) • (f' c - ε)‖ := by positivity
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hb
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos huc_pos, smul_eq_mul] at hb
        have hmul := mul_lt_mul_of_pos_left hb huc_pos
        have hcancel : (u - c) * ((u - c)⁻¹ * |g u - g c - (u - c) * (f' c - ε)|) =
            |g u - g c - (u - c) * (f' c - ε)| := by
          rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt huc_pos), one_mul]
        rw [hcancel] at hmul
        have hle_abs : g u - g c - (u - c) * (f' c - ε) ≤ |g u - g c - (u - c) * (f' c - ε)| :=
          le_abs_self _
        nlinarith
    have hle_sup : c' ≤ c := le_csSup hAbdd hc'_mem
    linarith

private lemma nonpos_at_one_of_second_deriv_le_zero
    {h h' h'' : ℝ → ℝ}
    (h0 : h 0 = 0) (hd0 : h' 0 = 0)
    (hd1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h (h' s) s)
    (hd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt h' (h'' s) s)
    (h2le : ∀ s ∈ Set.Icc (0 : ℝ) 1, h'' s ≤ 0) :
    h 1 ≤ 0 := by
  have h'_nonpos : ∀ s ∈ Set.Icc (0 : ℝ) 1, h' s ≤ 0 :=
    le_zero_of_hasDerivAt_nonpos hd0 hd2 h2le
  exact le_zero_of_hasDerivAt_nonpos h0 hd1 h'_nonpos 1 (Set.right_mem_Icc.mpr (by norm_num))

/-- Unconditional second-order Taylor remainder inequality on `[0, 1]` (Section 5.2):
if `|φ''(s)| ≤ M` on `[0, 1]`, then `|φ(1) - φ(0) - φ'(0)| ≤ M / 2`. -/
theorem second_order_taylor_abs_le {φ φ' φ'' : ℝ → ℝ} {M : ℝ}
    (hd1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (φ' s) s)
    (hd2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ' (φ'' s) s)
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) 1, |φ'' s| ≤ M) :
    |φ 1 - φ 0 - φ' 0| ≤ M / 2 := by
  have hupper : φ 1 - φ 0 - φ' 0 ≤ M / 2 := by
    let h : ℝ → ℝ := fun s => φ s - φ 0 - s * φ' 0 - (M / 2) * s ^ 2
    let h' : ℝ → ℝ := fun s => φ' s - φ' 0 - M * s
    let h'' : ℝ → ℝ := fun s => φ'' s - M
    have h1 : h 1 ≤ 0 := by
      refine nonpos_at_one_of_second_deriv_le_zero (h := h) (h' := h') (h'' := h'')
        (by simp [h]) (by simp [h']) ?_ ?_ ?_
      · intro s hs
        have d1 := hd1 s hs
        have d2 : HasDerivAt (fun x : ℝ => φ 0) 0 s := hasDerivAt_const s (φ 0)
        have d3 : HasDerivAt (fun x : ℝ => x * φ' 0) (1 * φ' 0) s :=
          (hasDerivAt_id s).mul_const (φ' 0)
        have d4 : HasDerivAt (fun x : ℝ => (M / 2) * x ^ 2) ((M / 2) * (1 * s + s * 1)) s := by
          have dsq : HasDerivAt (fun x : ℝ => x * x) (1 * s + s * 1) s :=
            (hasDerivAt_id s).mul (hasDerivAt_id s)
          have hsq : (fun x : ℝ => (M / 2) * x ^ 2) = (fun x : ℝ => (M / 2) * (x * x)) := by
            ext x; ring
          rw [hsq]
          exact dsq.const_mul (M / 2)
        have d := ((d1.sub d2).sub d3).sub d4
        convert d using 1
        simp [h']
        ring
      · intro s hs
        have d1 := hd2 s hs
        have d2 : HasDerivAt (fun x : ℝ => φ' 0) 0 s := hasDerivAt_const s (φ' 0)
        have d3 : HasDerivAt (fun x : ℝ => M * x) (M * 1) s := (hasDerivAt_id s).const_mul M
        have d := (d1.sub d2).sub d3
        convert d using 1
        simp [h'']
      · intro s hs
        have hle := (abs_le.mp (hM s hs)).2
        simp only [h'']
        linarith
    simp only [h] at h1
    linarith
  have hlower : -(φ 1 - φ 0 - φ' 0) ≤ M / 2 := by
    let h : ℝ → ℝ := fun s => -(φ s - φ 0 - s * φ' 0) - (M / 2) * s ^ 2
    let h' : ℝ → ℝ := fun s => -(φ' s - φ' 0) - M * s
    let h'' : ℝ → ℝ := fun s => -φ'' s - M
    have h1 : h 1 ≤ 0 := by
      refine nonpos_at_one_of_second_deriv_le_zero (h := h) (h' := h') (h'' := h'')
        (by simp [h]) (by simp [h']) ?_ ?_ ?_
      · intro s hs
        have d1 := hd1 s hs
        have d2 : HasDerivAt (fun x : ℝ => φ 0) 0 s := hasDerivAt_const s (φ 0)
        have d3 : HasDerivAt (fun x : ℝ => x * φ' 0) (1 * φ' 0) s :=
          (hasDerivAt_id s).mul_const (φ' 0)
        have d4 : HasDerivAt (fun x : ℝ => (M / 2) * x ^ 2) ((M / 2) * (1 * s + s * 1)) s := by
          have dsq : HasDerivAt (fun x : ℝ => x * x) (1 * s + s * 1) s :=
            (hasDerivAt_id s).mul (hasDerivAt_id s)
          have hsq : (fun x : ℝ => (M / 2) * x ^ 2) = (fun x : ℝ => (M / 2) * (x * x)) := by
            ext x; ring
          rw [hsq]
          exact dsq.const_mul (M / 2)
        have d := (((d1.sub d2).sub d3).neg).sub d4
        convert d using 1
        simp [h']
        ring
      · intro s hs
        have d1 := hd2 s hs
        have d2 : HasDerivAt (fun x : ℝ => φ' 0) 0 s := hasDerivAt_const s (φ' 0)
        have d3 : HasDerivAt (fun x : ℝ => M * x) (M * 1) s := (hasDerivAt_id s).const_mul M
        have d := ((d1.sub d2).neg).sub d3
        convert d using 1
        simp [h'']
      · intro s hs
        have hle := (abs_le.mp (hM s hs)).1
        simp only [h'']
        linarith
    simp only [h] at h1
    linarith
  exact abs_le.mpr ⟨by linarith, hupper⟩

/-- Global deformed-objective lower bound along the unitary logarithm path `s ↦ e^{sZ}`
(paper Section 5.2, equation `eq:global`):
`G_t(1) ≥ c t^4 D^2 + G_0(1) - C_1 t^3 D ‖Z‖ - (C_2 / 2) t ‖Z‖^2`. -/
theorem global_deformed_objective_lower_bound
    {gt gt' gt'' g0 g0' g0'' : ℝ → ℝ}
    {c t D C1 C2 normZ : ℝ}
    (hgt1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt gt (gt' s) s)
    (hgt2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt gt' (gt'' s) s)
    (hg01 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g0 (g0' s) s)
    (hg02 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g0' (g0'' s) s)
    (hg0_0 : g0 0 = 0)
    (hg0'_0 : g0' 0 = 0)
    (hcenter : c * t ^ 4 * D ^ 2 ≤ gt 0)
    (hgrad : |gt' 0| ≤ C1 * t ^ 3 * D * normZ)
    (hhess : ∀ s ∈ Set.Icc (0 : ℝ) 1, |gt'' s - g0'' s| ≤ C2 * t * normZ ^ 2) :
    c * t ^ 4 * D ^ 2 + g0 1 - C1 * t ^ 3 * D * normZ - (C2 / 2) * t * normZ ^ 2 ≤ gt 1 := by
  have htay := second_order_taylor_abs_le
    (φ := fun s => gt s - g0 s)
    (φ' := fun s => gt' s - g0' s)
    (φ'' := fun s => gt'' s - g0'' s)
    (M := C2 * t * normZ ^ 2)
    (fun s hs => (hgt1 s hs).sub (hg01 s hs))
    (fun s hs => (hgt2 s hs).sub (hg02 s hs))
    hhess
  have hlow := (abs_le.mp htay).1
  have hglow := (abs_le.mp hgrad).1
  simp only [hg0_0, hg0'_0, sub_zero] at hlow
  linarith

/-!
## Part 4: Global Positive-Weight Deformation & Polar Transport (Section 5.2)
-/

/-- Global sum-of-squares preservation under arbitrary left/right congruence `G · C · Gᴴ`:
if `C = ∑ k, S_kᴴ * S_k`, then `G * C * Gᴴ = ∑ k, (S_k * Gᴴ)ᴴ * (S_k * Gᴴ)` (Section 5.2). -/
theorem deformed_gram_sum_of_squares {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (G : Matrix n n ℂ) (S : ι → Matrix n n ℂ) :
    G * (∑ k ∈ s, (S k)ᴴ * S k) * Gᴴ = ∑ k ∈ s, (S k * Gᴴ)ᴴ * (S k * Gᴴ) := by
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Polar-transport trace merger (Section 5.2):
when `U_D` is unitary and transports `D * Dᴴ` to `Dᴴ * D` (`U_Dᴴ * (D * Dᴴ) * U_D = Dᴴ * D`),
the two deformed Gram-weight trace pairings merge identically into
`Tr((W₁ + W₂) * (Dᴴ * D - γ • 1))`. -/
theorem polar_transport_trace_merge {n : Type*} [Fintype n] [DecidableEq n]
    (U_D W₁ W₂ D : Matrix n n ℂ) (γ : ℂ)
    (hU : U_Dᴴ * U_D = 1)
    (hpolar : U_Dᴴ * (D * Dᴴ) * U_D = Dᴴ * D) :
    Matrix.trace (W₁ * (Dᴴ * D - γ • (1 : Matrix n n ℂ))) +
      Matrix.trace ((U_D * W₂ * U_Dᴴ) * (D * Dᴴ - γ • (1 : Matrix n n ℂ))) =
    Matrix.trace ((W₁ + W₂) * (Dᴴ * D - γ • (1 : Matrix n n ℂ))) := by
  have h2 : Matrix.trace ((U_D * W₂ * U_Dᴴ) * (D * Dᴴ - γ • (1 : Matrix n n ℂ))) =
      Matrix.trace (W₂ * (Dᴴ * D - γ • (1 : Matrix n n ℂ))) := by
    calc Matrix.trace ((U_D * W₂ * U_Dᴴ) * (D * Dᴴ - γ • (1 : Matrix n n ℂ)))
        = Matrix.trace (U_D * (W₂ * (U_Dᴴ * (D * Dᴴ - γ • (1 : Matrix n n ℂ))))) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace ((W₂ * (U_Dᴴ * (D * Dᴴ - γ • (1 : Matrix n n ℂ)))) * U_D) :=
            Matrix.trace_mul_comm U_D _
      _ = Matrix.trace (W₂ * (U_Dᴴ * (D * Dᴴ - γ • (1 : Matrix n n ℂ)) * U_D)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.trace (W₂ * (Dᴴ * D - γ • (1 : Matrix n n ℂ))) := by
            congr 2
            rw [Matrix.mul_sub, Matrix.sub_mul, hpolar, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, hU]
  rw [h2, ← Matrix.trace_add, ← Matrix.add_mul]

/-!
## Part 5: UHF Projection Intertwiner, Trace Invariance & Bi-Lipschitz Cauchy Transfer (Section 6)
-/

/-- Exact algebraic intertwining identity for any pair of idempotents `P, Q` in a unital ring
(Section 6, projection trace quantization): `W = P Q + (1 - P)(1 - Q)` satisfies `P W = W Q`. -/
theorem proj_intertwiner_eq {R : Type*} [Ring R] (P Q : R)
    (hP : P * P = P) (hQ : Q * Q = Q) :
    P * (P * Q + (1 - P) * (1 - Q)) = (P * Q + (1 - P) * (1 - Q)) * Q := by
  have hP0 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP, sub_self]
  have hQ0 : (1 - Q) * Q = 0 := by rw [sub_mul, one_mul, hQ, sub_self]
  have hl : P * (P * Q + (1 - P) * (1 - Q)) = P * Q := by
    have h1 : P * (P * Q) = P * Q := by rw [← mul_assoc, hP]
    have h2 : P * ((1 - P) * (1 - Q)) = 0 := by rw [← mul_assoc, hP0, zero_mul]
    rw [mul_add, h1, h2, add_zero]
  have hr : (P * Q + (1 - P) * (1 - Q)) * Q = P * Q := by
    have h1 : (P * Q) * Q = P * Q := by rw [mul_assoc, hQ]
    have h2 : ((1 - P) * (1 - Q)) * Q = 0 := by rw [mul_assoc, hQ0, mul_zero]
    rw [add_mul, h1, h2, add_zero]
  rw [hl, hr]

/-- Exact `star W * W = 1 - star (P - Q) * (P - Q)` identity for any pair of self-adjoint
projections `P, Q` in a `*-ring` (hence invertible by Neumann series whenever `‖P - Q‖ < 1`). -/
theorem proj_intertwiner_star_mul {R : Type*} [Ring R] [StarRing R] (P Q : R)
    (hP_sa : star P = P) (hQ_sa : star Q = Q)
    (hP_id : P * P = P) (hQ_id : Q * Q = Q) :
    star (P * Q + (1 - P) * (1 - Q)) * (P * Q + (1 - P) * (1 - Q)) =
      1 - star (P - Q) * (P - Q) := by
  have hstarW : star (P * Q + (1 - P) * (1 - Q)) = Q * P + (1 - Q) * (1 - P) := by
    rw [star_add, star_mul, star_mul, star_sub, star_sub, star_one, hP_sa, hQ_sa]
  have hstarPQ : star (P - Q) = P - Q := by
    rw [star_sub, hP_sa, hQ_sa]
  rw [hstarW, hstarPQ]
  have h1 : (Q * P + (1 - Q) * (1 - P)) * (P * Q + (1 - P) * (1 - Q)) =
      Q * P * Q + (1 - Q) * (1 - P) * (1 - Q) := by
    have hP0 : P * (1 - P) = 0 := by rw [mul_sub, mul_one, hP_id, sub_self]
    have hP0' : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP_id, sub_self]
    have hcross1 : Q * P * ((1 - P) * (1 - Q)) = 0 := by
      calc Q * P * ((1 - P) * (1 - Q))
          = Q * (P * (1 - P)) * (1 - Q) := by simp only [mul_assoc]
        _ = 0 := by rw [hP0, mul_zero, zero_mul]
    have hcross2 : (1 - Q) * (1 - P) * (P * Q) = 0 := by
      calc (1 - Q) * (1 - P) * (P * Q)
          = (1 - Q) * ((1 - P) * P) * Q := by simp only [mul_assoc]
        _ = 0 := by rw [hP0', mul_zero, zero_mul]
    have hdiag1 : Q * P * (P * Q) = Q * P * Q := by
      calc Q * P * (P * Q) = Q * (P * P) * Q := by simp only [mul_assoc]
        _ = Q * P * Q := by rw [hP_id]
    have hdiag2 : (1 - Q) * (1 - P) * ((1 - P) * (1 - Q)) = (1 - Q) * (1 - P) * (1 - Q) := by
      have h1P : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hP_id]; abel
      calc (1 - Q) * (1 - P) * ((1 - P) * (1 - Q))
          = (1 - Q) * ((1 - P) * (1 - P)) * (1 - Q) := by simp only [mul_assoc]
        _ = (1 - Q) * (1 - P) * (1 - Q) := by rw [h1P]
    rw [add_mul, mul_add, mul_add, hdiag1, hcross1, hcross2, hdiag2, add_zero, zero_add]
  rw [h1]
  have hexp1 : (1 - Q) * (1 - P) * (1 - Q) = 1 - Q - P + Q * P + P * Q - Q * P * Q := by
    calc (1 - Q) * (1 - P) * (1 - Q)
        = 1 - Q - P - Q + Q * Q + Q * P + P * Q - Q * P * Q := by noncomm_ring
      _ = 1 - Q - P + Q * P + P * Q - Q * P * Q := by rw [hQ_id]; abel
  have hexp2 : (P - Q) * (P - Q) = P - P * Q - Q * P + Q := by
    calc (P - Q) * (P - Q) = P * P - P * Q - Q * P + Q * Q := by noncomm_ring
      _ = P - P * Q - Q * P + Q := by rw [hP_id, hQ_id]
  rw [hexp1, hexp2]
  abel

/-- Trace invariance of unitarily intertwined projections: if `U` is unitary and `P U = U Q`,
then `Tr(P) = Tr(Q)` (Section 6). -/
theorem proj_trace_eq_of_unitary_intertwiner {n : Type*} [Fintype n] [DecidableEq n]
    (P Q U : Matrix n n ℂ) (hU : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) (hint : P * U = U * Q) :
    Matrix.trace P = Matrix.trace Q := by
  calc Matrix.trace P
      = Matrix.trace (P * (U * Uᴴ)) := by rw [hU2, Matrix.mul_one]
    _ = Matrix.trace ((P * U) * Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace (Uᴴ * (P * U)) := Matrix.trace_mul_comm (P * U) Uᴴ
    _ = Matrix.trace (Uᴴ * (U * Q)) := by rw [hint]
    _ = Matrix.trace ((Uᴴ * U) * Q) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace Q := by rw [hU, Matrix.one_mul]

/-- Lower-Lipschitz Cauchy sequence transfer (Section 6):
if `c > 0` and `c * dist x y ≤ dist (F x) (F y)` for all `x, y`, then any sequence `u` whose
image `F ∘ u` is Cauchy is itself Cauchy. -/
theorem cauchySeq_of_lower_lipschitz {α β : Type*} [MetricSpace α] [MetricSpace β]
    (F : α → β) (c : ℝ) (hc : 0 < c)
    (hlow : ∀ x y : α, c * dist x y ≤ dist (F x) (F y))
    {u : ℕ → α} (hFu : CauchySeq (fun j => F (u j))) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff] at hFu ⊢
  intro ε hε
  rcases hFu (c * ε) (mul_pos hc hε) with ⟨N, hN⟩
  refine ⟨N, fun m hm n hn => ?_⟩
  have h1 := hN m hm n hn
  have h2 := hlow (u m) (u n)
  have h3 : c * dist (u m) (u n) < c * ε := lt_of_le_of_lt h2 h1
  exact lt_of_mul_lt_mul_left h3 (le_of_lt hc)

end NormalOrbitMonoids.BanachGlobal
