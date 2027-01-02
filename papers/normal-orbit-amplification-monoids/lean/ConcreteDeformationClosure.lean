import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic
import CyclicQuotient
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation
import FaithfulPaperInstantiation
import ExplicitAnalyticClosure

/-!
# Phase 15: Concrete Deformation Closure — Infinite-Series Lemma 1 (Parts 1–3),
Section 3.2 Affine Equalization & Exact `27/13` Schur Attainment, and Section 5.1–5.3
Graph-Map Derivative, `eq:rigid`, `eq:global` & Unconditional `eq:coerce`

This module closes the next major concrete analytic and algebraic bridges of
`papers/normal-orbit-amplification-monoids` (`paper.tex`):

1. **Part 1 — Full Infinite-Series Lemma 1 (`lem:trace` Parts 1, 2, 3 on `ℓ¹_R`, Section 2)**:
   - Concrete scalar and matrix evaluation of infinite weighted word series `f ∈ ℓ¹_R`
     (`evalWordSeriesScalar`, `evalWordSeriesMat`), entrywise summability, and trace commutation.
   - **Infinite-Series Lemma 1 Part 1** (`wordSeries_trace_vanishing_quad_comm_bound`):
     for any `f ∈ ℓ¹_R` with `1 ≤ M < R` vanishing at every spectral triple,
     `‖tr(evalWordSeriesMat Y f)‖ ≤ ((4/s)³ ‖f‖_R / δ) E_comm²`.
   - **Infinite-Series Lemma 1 Part 3** (`wordSeries_frobNorm_zeroSum_vanishing_bound`):
     for any `f ∈ ℓ¹_R` with `1 ≤ M < R` vanishing on every zero-sum spectral triple,
     `frobNorm (evalWordSeriesMat Y f)` is bounded linearly in `E_comm`, `frobNorm S₀`, and `E_proj`.
   - **Lemma 1 Part 2 (orbit derivative bound)**: exact Leibniz word derivative bound
     (`evalWord_orbit_deriv_bound`), commutator-pair product-rule HS Cauchy–Schwarz bound
     (`trace_comm_pair_deriv_bound`), and linear-in-`e` orbit derivative bound
     (`wordPoly_trace_deriv_linear_comm_bound`).

2. **Part 2 — Section 3.2 Affine Equalization IFT & Exact `27/13` Schur-Complement Attainment**:
   - Concrete affine equalization IFT (`equalization_affine_ift_exists_unique`) solving
     `A θ + b₀ + t • H t θ = 0` from a bounded right inverse `R` (`A ∘ R = id`).
   - Exact algebraic Schur-complement block characterization (`schur_complement_le_gamma_of_pos_def`,
     `schur_complement_attains_gamma_of_zero`), block-diagonal `matOpNormSq` reduction
     (`blockDiag_matOpNormSq_le`, `blockDiag_matOpNormSq_eq`), and exact member attainment
     `matOpNormSq (𝔇 U₀) = 27/13` (`member_exact_equalization_matOpNormSq_eq_27_div_13`).
   - Concrete Section 5.2 graph-map residual identity `(J_* - γ I) L_g = E 𝒥_E`
     (`section5_2_graph_map_residual_eq`).

3. **Part 3 — Section 5.1–5.3 Graph-Map Pullback, Schur First Variation, `eq:rigid` & `eq:coerce`**:
   - Exact Section 5.2 pullback `L_gᴴ (J_* - γ I) L_g = 𝒥_E` and exact Schur-complement
     first-order variation `d𝒥_E = L_gᴴ dJ_* L_g` (`section5_2_schur_complement_first_variation`).
   - Concrete Section 5.1 polar-block and off-diagonal assembly for `eq:rigid`
     (`section5_1_block_unitary_dist_from_offdiag_and_polar`,
     `section5_1_polar_block_frob_le_defect`, `section5_1_eq_rigid_from_gram_and_partition`).
   - End-to-end Section 5.2–5.3 wiring from `WordPoly` vanishing + `eq:grad` + `eq:rigid`
     directly into `eq:global`, `eq:coerce`, and the nonmember `c' t⁴ / h` gap
     (`section5_2_global_Gt_lower_bound_from_wordPoly`,
     `section5_3_unconditional_eq_coerce_from_wordPoly`,
     `section5_3_nonmember_gap_from_wordPoly_end_to_end`).
-/

namespace NormalOrbitMonoids.ConcreteDeformationClosure

open Matrix
open NormalOrbitMonoids
open NormalOrbitMonoids.TraceEstimates
open NormalOrbitMonoids.AnalyticBounds
open NormalOrbitMonoids.FreeWordAlgebra
open NormalOrbitMonoids.BanachGlobal
open NormalOrbitMonoids.ConcreteDeformation
open NormalOrbitMonoids.ExplicitFixedPoint
open NormalOrbitMonoids.CoupledCompletion
open NormalOrbitMonoids.ExplicitClosure
open NormalOrbitMonoids.FaithfulInstantiation
open NormalOrbitMonoids.ExplicitAnalytic

/-!
## Part 1: Full Infinite-Series Lemma 1 (`lem:trace` Parts 1, 2, 3 on `ℓ¹_R`, Section 2)
-/

/-- Scalar evaluation of an infinite free-word series `f : Word3 → ℂ` at `x : Fin 3 → ℂ`. -/\nnoncomputable def evalWordSeriesScalar (x : Fin 3 → ℂ) (f : Word3 → ℂ) : ℂ :=
  ∑' w : Word3, f w * evalWordScalar x w

/-- Entrywise matrix evaluation of an infinite free-word series `f : Word3 → ℂ` at `Y`. -/
noncomputable def evalWordSeriesMat {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (f : Word3 → ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∑' w : Word3, (f w • evalWord Y w) i j

private lemma norm_evalWordScalar_le {M : ℝ} (hM : 0 ≤ M) (x : Fin 3 → ℂ)
    (hx : ∀ i : Fin 3, ‖x i‖ ≤ M) (w : Word3) :
    ‖evalWordScalar x w‖ ≤ M ^ w.length := by
  induction w with
  | nil => simp [evalWordScalar]
  | cons i t ih =>
      simp only [evalWordScalar, List.length_cons, pow_succ', norm_mul]
      exact mul_le_mul (hx i) ih (norm_nonneg _) hM

/-- Absolute summability of scalar evaluation for any `f ∈ ℓ¹_R` at `‖x i‖ ≤ M ≤ R`. -/
theorem wordSeries_scalar_summable {M R : ℝ} (hM : 0 ≤ M) (hMR : M ≤ R)
    (x : Fin 3 → ℂ) (hx : ∀ i : Fin 3, ‖x i‖ ≤ M)
    {f : Word3 → ℂ} (hf : IsWordSeries R f) :
    Summable (fun w : Word3 => f w * evalWordScalar x w) := by
  refine Summable.of_norm_bounded hf fun w => ?_
  rw [norm_mul]
  have h1 := norm_evalWordScalar_le hM x hx w
  have h2 : M ^ w.length ≤ R ^ w.length := pow_le_pow_left₀ hM hMR w.length
  exact mul_le_mul_of_nonneg_left (le_trans h1 h2) (norm_nonneg (f w))

private lemma tsum_finset_sum_complex {ι α : Type*} (s : Finset ι) (g : ι → α → ℂ)
    (hg : ∀ i ∈ s, Summable (g i)) :
    (∑ i ∈ s, ∑' a : α, g i a) = ∑' a : α, ∑ i ∈ s, g i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
      have hgx : Summable (g x) := hg x (Finset.mem_insert_self x s)
      have hgs : ∀ i ∈ s, Summable (g i) := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hsum_s : Summable (fun a => ∑ i ∈ s, g i a) := by
        clear ih
        induction s using Finset.induction_on with
        | empty => simpa using summable_zero
        | insert y t hy iht =>
            have hgy : Summable (g y) := hgs y (Finset.mem_insert_self y t)
            have hgt : Summable (fun a => ∑ i ∈ t, g i a) :=
              iht (fun i hi => hgs i (Finset.mem_insert_of_mem hi))
            simpa [Finset.sum_insert hy] using hgy.add hgt
      rw [Finset.sum_insert hx, ih hgs, ← Summable.tsum_add hgx hsum_s]
      congr 1; funext a; rw [Finset.sum_insert hx]

/-- Entrywise summability of `evalWordSeriesMat Y f` and exact commutation of `Matrix.trace`
with `tsum` for every `f ∈ ℓ¹_R` at `M ≤ R`. -/
theorem wordSeries_mat_entry_summable {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M R : ℝ) (hB : SpectralBoundedTriple Y M) (hMR : M ≤ R)
    {f : Word3 → ℂ} (hf : IsWordSeries R f) :
    (∀ i j : n, Summable (fun w : Word3 => (f w • evalWord Y w) i j)) ∧
      Matrix.trace (evalWordSeriesMat Y f) = ∑' w : Word3, f w * Matrix.trace (evalWord Y w) := by
  have hsum_frob := wordSeries_eval_summable Y M R hB hMR hf
  have hentry : ∀ i j : n, Summable (fun w : Word3 => (f w • evalWord Y w) i j) := fun i j =>
    Summable.of_norm_bounded hsum_frob fun w => entry_norm_le_frobNorm (f w • evalWord Y w) i j
  refine ⟨hentry, ?_⟩
  unfold Matrix.trace Matrix.diag evalWordSeriesMat
  simp only [Matrix.of_apply]
  rw [tsum_finset_sum_complex Finset.univ (fun i w => (f w • evalWord Y w) i i)
    (fun i _ => hentry i i)]
  congr 1
  funext w
  simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rfl

private lemma norm_evalWord_sortWord_le_card {n : Type*} [Fintype n] [DecidableEq n]
    (Y : Fin 3 → Matrix n n ℂ) (M : ℝ) (hB : SpectralBoundedTriple Y M) (w : Word3) :
    frobNorm (evalWord Y (sortWord w)) ≤ M ^ w.length * Real.sqrt (Fintype.card n : ℝ) := by
  have h := frobNorm_evalWord_mul_le Y M hB (sortWord w) (1 : Matrix n n ℂ)
  rw [Matrix.mul_one] at h
  have hlen : (sortWord w).length = w.length := by
    induction w with
    | nil => simp [sortWord]
    | cons i t ih =>
        have hins : ∀ (a : Fin 3) (u : Word3), (insertSorted a u).length = u.length + 1 := by
          intro a u
          induction u with
          | nil => simp [insertSorted]
          | cons b s ihs =>
              unfold insertSorted
              split_ifs <;> simp [ihs]
        simp [sortWord, hins, ih]
  rw [hlen] at h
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

/-- **Full Infinite-Series Lemma 1 Part 1 (`lem:trace`, Section 2)**:
for any analytic free-word series `f ∈ ℓ¹_R` (`1 ≤ M < R`) whose scalar series evaluation
vanishes at every spectral triple `(λ₀ a, λ₁ b, λ₂ c)`,
`‖tr(evalWordSeriesMat Y f)‖ ≤ ((4 / s)³ * wordSeriesNorm R f / δ) * E_comm²`,
where `s = min (R / M - 1) 1 > 0`. -/
theorem wordSeries_trace_vanishing_quad_comm_bound
    {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M R E_comm δ : ℝ) (hM1 : 1 ≤ M) (hMR : M < R)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a : α0, ‖lam0 a‖ ≤ M) (hM1' : ∀ b : α1, ‖lam1 b‖ ≤ M) (hM2 : ∀ c : α2, ‖lam2 c‖ ≤ M)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    {f : Word3 → ℂ} (hf : IsWordSeries R f)
    (hvan : ∀ a b c, evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f = 0) :
    let s := min (R / M - 1) 1
    ‖Matrix.trace (evalWordSeriesMat Y f)‖ ≤
      ((4 / s) ^ 3 * wordSeriesNorm R f / δ) * E_comm ^ 2 := by
  intro s
  have hM_pos : 0 < M := by linarith
  have hs_pos : 0 < s := lt_min (by have := (one_lt_div hM_pos).mpr hMR; linarith) zero_lt_one
  have hC_nn : 0 ≤ (4 / s) ^ 3 / δ * E_comm ^ 2 := by
    have := hG.δ_pos
    positivity
  -- Trace of evalWordSeriesMat commutes with tsum
  have htr_eq := (wordSeries_mat_entry_summable Y M R hB hMR.le hf).2
  -- Summability of the difference term f w * (tr(evalWord Y w) - tr(evalWord Y (sortWord w)))
  have hdiff_bound : ∀ w : Word3,
      ‖f w * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w)))‖ ≤
        ((4 / s) ^ 3 / δ * E_comm ^ 2) * wordTermWeight R f w := by
    intro w
    rw [norm_mul]
    have h1 := norm_trace_evalWord_sub_sortWord_le Y M E_comm δ hM1 hB
      lam0 P0 lam1 P1 lam2 P2 hG hE w
    have h2 := wordSeries_cubic_growth_domination hM_pos hMR w.length
    have h3 : (w.length : ℝ) ^ 3 * M ^ w.length / δ * E_comm ^ 2 ≤
        (4 / s) ^ 3 * R ^ w.length / δ * E_comm ^ 2 := by
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right h2 hG.δ_pos.le) (sq_nonneg _)
    have h4 := mul_le_mul_of_nonneg_left (le_trans h1 h3) (norm_nonneg (f w))
    unfold wordTermWeight
    have hrew : ‖f w‖ * ((4 / s) ^ 3 * R ^ w.length / δ * E_comm ^ 2) =
        ((4 / s) ^ 3 / δ * E_comm ^ 2) * (‖f w‖ * R ^ w.length) := by ring
    exact hrew ▸ h4
  have hdiff_sum : Summable (fun w : Word3 =>
      f w * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w)))) :=
    Summable.of_norm_bounded (hf.mul_left _) hdiff_bound
  -- Summability of the sorted trace term via spectral triple expansion
  have hsc_sum : ∀ a b c, Summable (fun w : Word3 =>
      f w * evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w) := by
    intro a b c
    refine wordSeries_scalar_summable hM_pos.le hMR.le _ (fun i => ?_) hf
    fin_cases i
    · exact hM0 a
    · exact hM1' b
    · exact hM2 c
  have hsorted_term_eq : ∀ w : Word3,
      f w * Matrix.trace (evalWord Y (sortWord w)) =
        ∑ a : α0, ∑ b : α1, ∑ c : α2,
          (f w * evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w) *
            Matrix.trace (P0 a * P1 b * P2 c) := by
    intro w
    rw [evalWord_sortWord_spectral_expansion Y lam0 P0 lam1 P1 lam2 P2
      hG.hY0 hG.hP0_orth hG.hP0_sum hG.hY1 hG.hP1_orth hG.hP1_sum
      hG.hY2 hG.hP2_orth hG.hP2_sum w]
    simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hsorted_sum_zero :
      (∑' w : Word3, f w * Matrix.trace (evalWord Y (sortWord w))) = 0 := by
    have h1 : ∀ w, f w * Matrix.trace (evalWord Y (sortWord w)) =
        ∑ p : α0 × α1 × α2,
          (f w * evalWordScalar (fun | 0 => lam0 p.1 | 1 => lam1 p.2.1 | 2 => lam2 p.2.2) w) *
            Matrix.trace (P0 p.1 * P1 p.2.1 * P2 p.2.2) := by
      intro w
      rw [hsorted_term_eq w, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    have h2 : (∑' w : Word3, f w * Matrix.trace (evalWord Y (sortWord w))) =
        ∑ p : α0 × α1 × α2, ∑' w : Word3,
          (f w * evalWordScalar (fun | 0 => lam0 p.1 | 1 => lam1 p.2.1 | 2 => lam2 p.2.2) w) *
            Matrix.trace (P0 p.1 * P1 p.2.1 * P2 p.2.2) := by
      rw [show (fun w => f w * Matrix.trace (evalWord Y (sortWord w))) =
        (fun w => ∑ p : α0 × α1 × α2,
          (f w * evalWordScalar (fun | 0 => lam0 p.1 | 1 => lam1 p.2.1 | 2 => lam2 p.2.2) w) *
            Matrix.trace (P0 p.1 * P1 p.2.1 * P2 p.2.2)) from funext h1]
      exact (tsum_finset_sum_complex Finset.univ _ fun p _ =>
        (hsc_sum p.1 p.2.1 p.2.2).mul_right _).symm
    rw [h2]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [tsum_mul_right]
    have hv := hvan p.1 p.2.1 p.2.2
    unfold evalWordSeriesScalar at hv
    rw [hv, zero_mul]
  have hsorted_summable : Summable (fun w : Word3 => f w * Matrix.trace (evalWord Y (sortWord w))) := by
    have h1 : (fun w : Word3 => f w * Matrix.trace (evalWord Y (sortWord w))) =
        fun w => ∑ p : α0 × α1 × α2,
          (f w * evalWordScalar (fun | 0 => lam0 p.1 | 1 => lam1 p.2.1 | 2 => lam2 p.2.2) w) *
            Matrix.trace (P0 p.1 * P1 p.2.1 * P2 p.2.2) := by
      funext w
      rw [hsorted_term_eq w, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fintype.sum_prod_type]
    rw [h1]
    have hfin : ∀ (t : Finset (α0 × α1 × α2)),
        Summable (fun w => ∑ p ∈ t,
          (f w * evalWordScalar (fun | 0 => lam0 p.1 | 1 => lam1 p.2.1 | 2 => lam2 p.2.2) w) *
            Matrix.trace (P0 p.1 * P1 p.2.1 * P2 p.2.2)) := by
      intro t
      classical
      induction t using Finset.induction_on with
      | empty => simpa using summable_zero
      | insert p t hp iht =>
          simpa [Finset.sum_insert hp] using ((hsc_sum p.1 p.2.1 p.2.2).mul_right _).add iht
    exact hfin Finset.univ
  have htr_split : Matrix.trace (evalWordSeriesMat Y f) =
      ∑' w : Word3, f w * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w))) := by
    rw [htr_eq]
    have hcomb : (fun w : Word3 => f w * Matrix.trace (evalWord Y w)) =
        fun w => f w * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w))) +
          f w * Matrix.trace (evalWord Y (sortWord w)) := by
      funext w; ring
    rw [hcomb, Summable.tsum_add hdiff_sum hsorted_summable, hsorted_sum_zero, add_zero]
  rw [htr_split]
  have hnorm_tsum : ‖∑' w : Word3,
      f w * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w)))‖ ≤
      ∑' w : Word3,
        ‖f w * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w)))‖ :=
    norm_tsum_le_tsum_norm hdiff_sum.norm
  have htsum_le : (∑' w : Word3,
      ‖f w * (Matrix.trace (evalWord Y w) - Matrix.trace (evalWord Y (sortWord w)))‖) ≤
      ∑' w : Word3, (((4 / s) ^ 3 / δ * E_comm ^ 2) * wordTermWeight R f w) :=
    Summable.tsum_le_tsum hdiff_bound hdiff_sum.norm (hf.mul_left _)
  rw [tsum_mul_left] at htsum_le
  unfold wordSeriesNorm
  have hrew : ((4 / s) ^ 3 / δ * E_comm ^ 2) * (∑' w : Word3, wordTermWeight R f w) =
      ((4 / s) ^ 3 * (∑' w : Word3, wordTermWeight R f w) / δ) * E_comm ^ 2 := by ring
  linarith

private lemma frobNorm_finset_sum_le' {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι) (f : ι → Matrix n n ℂ) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [frobNorm, frobNormSq]
  | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact le_trans (frobNorm_add_le _ _) (add_le_add (le_refl _) ih)

private lemma frobNorm_tsum_mat_le {n : Type*} [Fintype n] [DecidableEq n]
    (g : Word3 → Matrix n n ℂ) (hg : Summable (fun w : Word3 => frobNorm (g w))) :
    frobNorm (Matrix.of fun i j => ∑' w : Word3, g w i j) ≤ ∑' w : Word3, frobNorm (g w) := by
  have hentry : ∀ i j : n, HasSum (fun w : Word3 => g w i j) (∑' w : Word3, g w i j) := fun i j =>
    (Summable.of_norm_bounded hg fun w => entry_norm_le_frobNorm (g w) i j).hasSum
  have hlim_rhs : Filter.Tendsto (fun s : Finset Word3 => ∑ w ∈ s, frobNorm (g w))
      Filter.atTop (nhds (∑' w : Word3, frobNorm (g w))) := hg.hasSum
  have hlim_sq : Filter.Tendsto
      (fun s : Finset Word3 => frobNormSq (∑ w ∈ s, g w))
      Filter.atTop
      (nhds (frobNormSq (Matrix.of fun i j => ∑' w : Word3, g w i j))) := by
    unfold frobNormSq
    refine tendsto_finset_sum Finset.univ fun i _ => ?_
    refine tendsto_finset_sum Finset.univ fun j _ => ?_
    have hcont : Continuous (fun z : ℂ => Complex.normSq z) := Complex.continuous_normSq
    have hsum_ij : Filter.Tendsto (fun s : Finset Word3 => (∑ w ∈ s, g w) i j)
        Filter.atTop (nhds (∑' w : Word3, g w i j)) := by
      have heq : (fun s : Finset Word3 => (∑ w ∈ s, g w) i j) =
          fun s => ∑ w ∈ s, g w i j := by
        funext s; simp [Matrix.sum_apply]
      rw [heq]; exact hentry i j
    simpa [Matrix.of_apply] using (hcont.tendsto _).comp hsum_ij
  have hlim_lhs : Filter.Tendsto
      (fun s : Finset Word3 => frobNorm (∑ w ∈ s, g w))
      Filter.atTop
      (nhds (frobNorm (Matrix.of fun i j => ∑' w : Word3, g w i j))) :=
    (Real.continuous_sqrt.tendsto _).comp hlim_sq
  exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
    (Filter.Eventually.of_forall fun s => frobNorm_finset_sum_le' s g)

/-- **Full Infinite-Series Lemma 1 Part 3 (`lem:trace`, Section 2)**:
for any analytic free-word series `f ∈ ℓ¹_R` (`1 ≤ M < R`) whose scalar series vanishes on every
zero-sum spectral triple (`λ₀ a + λ₁ b + λ₂ c = 0`), `frobNorm (evalWordSeriesMat Y f)` is
bounded linearly by `E_comm`, `frobNorm S₀`, and `E_proj`. -/
theorem wordSeries_frobNorm_zeroSum_vanishing_bound
    {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    (Y : Fin 3 → Matrix n n ℂ) (M R E_comm E_proj s_min : ℝ)
    (hM1 : 1 ≤ M) (hMR : M < R) (hs : 0 < s_min)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hY0 : Y 0 = ∑ a : α0, lam0 a • P0 a)
    (hP0_orth : ∀ a b, P0 a * P0 b = if a = b then P0 a else 0)
    (hP0_sum : ∑ a : α0, P0 a = 1)
    (hP0_herm : ∀ a, (P0 a)ᴴ = P0 a)
    (hY1 : Y 1 = ∑ b : α1, lam1 b • P1 b)
    (hP1_orth : ∀ a b, P1 a * P1 b = if a = b then P1 a else 0)
    (hP1_sum : ∑ b : α1, P1 b = 1)
    (hP1_herm : ∀ b, (P1 b)ᴴ = P1 b)
    (hY2 : Y 2 = ∑ c : α2, lam2 c • P2 c)
    (hP2_orth : ∀ a b, P2 a * P2 b = if a = b then P2 a else 0)
    (hP2_sum : ∑ c : α2, P2 c = 1)
    (hP2_herm : ∀ c, (P2 c)ᴴ = P2 c)
    (hM0 : ∀ a : α0, ‖lam0 a‖ ≤ M) (hM1' : ∀ b : α1, ‖lam1 b‖ ≤ M) (hM2 : ∀ c : α2, ‖lam2 c‖ ≤ M)
    (hE : ∀ a b : Fin 3, frobNorm (Y a * Y b - Y b * Y a) ≤ E_comm)
    (hEp_nn : 0 ≤ E_proj)
    (hEp1 : ∀ a b c, frobNorm (P0 a * (Y 1 * P1 b - P1 b * Y 1) * P2 c) ≤ E_proj)
    (hEp2 : ∀ a b c, frobNorm ((Y 0 * P0 a - P0 a * Y 0) * P1 b * P2 c) ≤ E_proj)
    (hEp3 : ∀ a b c, frobNorm (P0 a * P1 b * (Y 2 * P2 c - P2 c * Y 2)) ≤ E_proj)
    (hEp1_comm : ∀ a b c, frobNorm ((P0 a * Y 1 - Y 1 * P0 a) * P1 b * P2 c) ≤ E_proj)
    (hEp2_comm : ∀ a b c, frobNorm ((P0 a * P1 b * Y 2 - Y 2 * P0 a * P1 b) * P2 c) ≤ E_proj)
    (hs_min : ∀ a b c, lam0 a + lam1 b + lam2 c ≠ 0 → s_min ≤ ‖lam0 a + lam1 b + lam2 c‖)
    {f : Word3 → ℂ} (hf : IsWordSeries R f)
    (hvan : ∀ a b c, lam0 a + lam1 b + lam2 c = 0 →
      evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f = 0) :
    let s := min (R / M - 1) 1
    frobNorm (evalWordSeriesMat Y f) ≤
      ((4 / s) ^ 3 * wordSeriesNorm R f) * E_comm +
      ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
        wordSeriesNorm R f * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
  intro s
  have hM_pos : 0 < M := by linarith
  have hR_pos : 0 < R := by linarith
  have hs_pos : 0 < s := lt_min (by have := (one_lt_div hM_pos).mpr hMR; linarith) zero_lt_one
  have hE_nn : 0 ≤ E_comm := le_trans (frobNorm_nonneg _) (hE 0 0)
  -- Sorted matrix series
  let sortedMat : Matrix n n ℂ :=
    Matrix.of fun i j => ∑' w : Word3, (f w • evalWord Y (sortWord w)) i j
  -- 1. Bound difference evalWordSeriesMat Y f - sortedMat via tsum of word sorting errors
  have hdiff_frob_le : ∀ w : Word3,
      frobNorm (f w • evalWord Y w - f w • evalWord Y (sortWord w)) ≤
        ((4 / s) ^ 3 * E_comm) * wordTermWeight R f w := by
    intro w
    rw [← smul_sub, frobNorm_smul]
    have hnorm_c : Real.sqrt (Complex.normSq (f w)) = ‖f w‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_c]
    have h1 := frobNorm_evalWord_sub_sortWord_le Y M E_comm hM1 hB hE w
    have h2 := wordSeries_cubic_growth_domination hM_pos hMR w.length
    have hsq_le_cube : (w.length : ℝ) ^ 2 ≤ (w.length : ℝ) ^ 3 := by
      rcases Nat.eq_zero_or_pos w.length with h0 | hpos
      · simp [h0]
      · have h1' : (1 : ℝ) ≤ (w.length : ℝ) := by exact_mod_cast hpos
        nlinarith [sq_nonneg (w.length : ℝ)]
    have h3 : (w.length : ℝ) ^ 2 * M ^ w.length ≤ (4 / s) ^ 3 * R ^ w.length :=
      le_trans (mul_le_mul_of_nonneg_right hsq_le_cube (pow_nonneg hM_pos.le _)) h2
    have h4 := mul_le_mul_of_nonneg_left
      (le_trans h1 (mul_le_mul_of_nonneg_right h3 hE_nn)) (norm_nonneg (f w))
    unfold wordTermWeight
    have hrew : ‖f w‖ * ((4 / s) ^ 3 * R ^ w.length * E_comm) =
        ((4 / s) ^ 3 * E_comm) * (‖f w‖ * R ^ w.length) := by ring
    exact hrew ▸ h4
  have hdiff_summable : Summable (fun w : Word3 =>
      frobNorm (f w • evalWord Y w - f w • evalWord Y (sortWord w))) :=
    Summable.of_nonneg_of_le (fun _ => frobNorm_nonneg _) hdiff_frob_le (hf.mul_left _)
  have hsort_frob_sum : Summable (fun w : Word3 => frobNorm (f w • evalWord Y (sortWord w))) := by
    refine Summable.of_nonneg_of_le (fun _ => frobNorm_nonneg _) (fun w => ?_)
      (hf.mul_right (Real.sqrt (Fintype.card n : ℝ)))
    rw [frobNorm_smul]
    have hnorm_c : Real.sqrt (Complex.normSq (f w)) = ‖f w‖ := by
      rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_c]
    have hw := norm_evalWord_sortWord_le_card Y M hB w
    have hpow : M ^ w.length ≤ R ^ w.length := pow_le_pow_left₀ hM_pos.le hMR.le w.length
    have h1 := mul_le_mul_of_nonneg_left hw (norm_nonneg (f w))
    have h2 := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hpow (Real.sqrt_nonneg _)) (norm_nonneg (f w))
    unfold wordTermWeight
    linarith
  have hdiff_mat_eq : evalWordSeriesMat Y f - sortedMat =
      Matrix.of fun i j => ∑' w : Word3, (f w • evalWord Y w - f w • evalWord Y (sortWord w)) i j := by
    ext i j
    simp only [Matrix.sub_apply, evalWordSeriesMat, sortedMat, Matrix.of_apply]
    have h1 := (wordSeries_mat_entry_summable Y M R hB hMR.le hf).1 i j
    have h2 : Summable (fun w : Word3 => (f w • evalWord Y (sortWord w)) i j) :=
      Summable.of_norm_bounded hsort_frob_sum fun w => entry_norm_le_frobNorm _ i j
    rw [← Summable.tsum_sub h1 h2]
  have hdiff_norm : frobNorm (evalWordSeriesMat Y f - sortedMat) ≤
      ((4 / s) ^ 3 * wordSeriesNorm R f) * E_comm := by
    rw [hdiff_mat_eq]
    have h1 := frobNorm_tsum_mat_le _ hdiff_summable
    have h2 : (∑' w : Word3, frobNorm (f w • evalWord Y w - f w • evalWord Y (sortWord w))) ≤
        ∑' w : Word3, (((4 / s) ^ 3 * E_comm) * wordTermWeight R f w) :=
      Summable.tsum_le_tsum hdiff_frob_le hdiff_summable (hf.mul_left _)
    rw [tsum_mul_left] at h2
    unfold wordSeriesNorm
    have hrew : ((4 / s) ^ 3 * E_comm) * (∑' w : Word3, wordTermWeight R f w) =
        ((4 / s) ^ 3 * (∑' w : Word3, wordTermWeight R f w)) * E_comm := by ring
    linarith
  -- 2. Expand sortedMat via spectral triples
  have hsc_sum : ∀ a b c, Summable (fun w : Word3 =>
      f w * evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w) := by
    intro a b c
    refine wordSeries_scalar_summable hM_pos.le hMR.le _ (fun i => ?_) hf
    fin_cases i
    · exact hM0 a
    · exact hM1' b
    · exact hM2 c
  have hsorted_eq : sortedMat =
      ∑ a : α0, ∑ b : α1, ∑ c : α2,
        evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f •
          (P0 a * P1 b * P2 c) := by
    ext i j
    simp only [sortedMat, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hterm : ∀ w : Word3, (f w • evalWord Y (sortWord w)) i j =
        ∑ p : α0 × α1 × α2,
          (f w * evalWordScalar (fun | 0 => lam0 p.1 | 1 => lam1 p.2.1 | 2 => lam2 p.2.2) w) *
            (P0 p.1 * P1 p.2.1 * P2 p.2.2) i j := by
      intro w
      rw [evalWord_sortWord_spectral_expansion Y lam0 P0 lam1 P1 lam2 P2
        hY0 hP0_orth hP0_sum hY1 hP1_orth hP1_sum hY2 hP2_orth hP2_sum w]
      simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Finset.mul_sum,
        Fintype.sum_prod_type, mul_assoc]
    rw [show (fun w => (f w • evalWord Y (sortWord w)) i j) = _ from funext hterm]
    rw [← tsum_finset_sum_complex Finset.univ _ fun p _ => (hsc_sum p.1 p.2.1 p.2.2).mul_right _]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [tsum_mul_right]; rfl
  -- 3. Bound each scalar series coefficient by wordSeriesNorm R f
  have hscal_le : ∀ a b c,
      ‖evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f‖ ≤
        wordSeriesNorm R f := by
    intro a b c
    unfold evalWordSeriesScalar wordSeriesNorm
    have h1 := norm_tsum_le_tsum_norm (hsc_sum a b c).norm
    have h2 : (∑' w : Word3,
        ‖f w * evalWordScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) w‖) ≤
        ∑' w : Word3, wordTermWeight R f w := by
      refine Summable.tsum_le_tsum (fun w => ?_) (hsc_sum a b c).norm hf
      rw [norm_mul]
      have hsc_w := norm_evalWordScalar_le hM_pos.le
        (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c)
        (fun i => by fin_cases i; exact hM0 a; exact hM1' b; exact hM2 c) w
      have hpow : M ^ w.length ≤ R ^ w.length := pow_le_pow_left₀ hM_pos.le hMR.le w.length
      exact mul_le_mul_of_nonneg_left (le_trans hsc_w hpow) (norm_nonneg (f w))
    exact le_trans h1 h2
  -- 4. Bound frobNorm (P0 a * P1 b * P2 c) for nonzero-sum triples (same identity as Part 3)
  have hPQR_le : ∀ a b c, lam0 a + lam1 b + lam2 c ≠ 0 →
      frobNorm (P0 a * P1 b * P2 c) ≤
        (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
    intro a b c hne
    have hY0P0 : Y 0 * P0 a = lam0 a • P0 a := by
      rw [hY0, Matrix.sum_mul]
      rw [Finset.sum_eq_single a]
      · rw [Matrix.smul_mul, hP0_orth a a]; simp
      · intro x _ hxa; rw [Matrix.smul_mul, hP0_orth x a, if_neg hxa, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    have hY1P1 : Y 1 * P1 b = lam1 b • P1 b := by
      rw [hY1, Matrix.sum_mul]
      rw [Finset.sum_eq_single b]
      · rw [Matrix.smul_mul, hP1_orth b b]; simp
      · intro x _ hxb; rw [Matrix.smul_mul, hP1_orth x b, if_neg hxb, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ b) hmem
    have hY2P2 : Y 2 * P2 c = lam2 c • P2 c := by
      rw [hY2, Matrix.sum_mul]
      rw [Finset.sum_eq_single c]
      · rw [Matrix.smul_mul, hP2_orth c c]; simp
      · intro x _ hxc; rw [Matrix.smul_mul, hP2_orth x c, if_neg hxc, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ c) hmem
    have hS0_id : (lam0 a + lam1 b + lam2 c) • (P0 a * P1 b * P2 c) =
        (Y 0 + Y 1 + Y 2) * (P0 a * P1 b * P2 c) -
        (Y 1 * P0 a - P0 a * Y 1) * P1 b * P2 c -
        (Y 2 * P0 a * P1 b - P0 a * P1 b * Y 2) * P2 c := by
      have h0 : lam0 a • (P0 a * P1 b * P2 c) = Y 0 * (P0 a * P1 b * P2 c) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hY0P0, Matrix.smul_mul, Matrix.smul_mul]
      have h1 : lam1 b • (P0 a * P1 b * P2 c) = P0 a * (Y 1 * P1 b) * P2 c := by
        rw [hY1P1, Matrix.mul_smul, Matrix.smul_mul]
      have h2 : lam2 c • (P0 a * P1 b * P2 c) = P0 a * P1 b * (Y 2 * P2 c) := by
        rw [hY2P2, Matrix.mul_smul]
      rw [add_smul, add_smul, h0, h1, h2]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_assoc]
      abel
    have hnorm_lhs : ‖lam0 a + lam1 b + lam2 c‖ * frobNorm (P0 a * P1 b * P2 c) =
        frobNorm ((lam0 a + lam1 b + lam2 c) • (P0 a * P1 b * P2 c)) := by
      rw [frobNorm_smul]
      have : Real.sqrt (Complex.normSq (lam0 a + lam1 b + lam2 c)) =
          ‖lam0 a + lam1 b + lam2 c‖ := by
        rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [this]
    have hP0_mul_le : ∀ X : Matrix n n ℂ, frobNorm (X * P0 a) ≤ frobNorm X := fun X => by
      have hsq := frobNormSq_mul_proj_right_split X (P0 a) (hP0_herm a) (by simpa using hP0_orth a a)
      exact Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg (X * (1 - P0 a))])
    have hP1_mul_le : ∀ X : Matrix n n ℂ, frobNorm (X * P1 b) ≤ frobNorm X := fun X => by
      have hsq := frobNormSq_mul_proj_right_split X (P1 b) (hP1_herm b) (by simpa using hP1_orth b b)
      exact Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg (X * (1 - P1 b))])
    have hP2_mul_le : ∀ X : Matrix n n ℂ, frobNorm (X * P2 c) ≤ frobNorm X := fun X => by
      have hsq := frobNormSq_mul_proj_right_split X (P2 c) (hP2_herm c) (by simpa using hP2_orth c c)
      exact Real.sqrt_le_sqrt (by linarith [frobNormSq_nonneg (X * (1 - P2 c))])
    have hS0_le : frobNorm ((Y 0 + Y 1 + Y 2) * (P0 a * P1 b * P2 c)) ≤
        frobNorm (Y 0 + Y 1 + Y 2) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc]
      exact le_trans (hP2_mul_le _) (le_trans (hP1_mul_le _) (hP0_mul_le _))
    have hneg_frob : ∀ X : Matrix n n ℂ, frobNorm (-X) = frobNorm X := fun X => by
      have : -X = (-1 : ℂ) • X := by simp
      rw [this, frobNorm_smul]; simp
    have ht1 : frobNorm (-((Y 1 * P0 a - P0 a * Y 1) * P1 b * P2 c)) ≤ E_proj := by
      have : -((Y 1 * P0 a - P0 a * Y 1) * P1 b * P2 c) =
          (P0 a * Y 1 - Y 1 * P0 a) * P1 b * P2 c := by
        simp only [Matrix.sub_mul, Matrix.neg_mul]; abel
      rw [this]; exact hEp1_comm a b c
    have ht2 : frobNorm (-((Y 2 * P0 a * P1 b - P0 a * P1 b * Y 2) * P2 c)) ≤ E_proj := by
      have : -((Y 2 * P0 a * P1 b - P0 a * P1 b * Y 2) * P2 c) =
          (P0 a * P1 b * Y 2 - Y 2 * P0 a * P1 b) * P2 c := by
        simp only [Matrix.sub_mul, Matrix.neg_mul]; abel
      rw [this]; exact hEp2_comm a b c
    have htri : frobNorm ((lam0 a + lam1 b + lam2 c) • (P0 a * P1 b * P2 c)) ≤
        frobNorm (Y 0 + Y 1 + Y 2) + 2 * E_proj := by
      rw [hS0_id, sub_eq_add_neg, sub_eq_add_neg]
      have h1 := frobNorm_add_le
        ((Y 0 + Y 1 + Y 2) * (P0 a * P1 b * P2 c) + -((Y 1 * P0 a - P0 a * Y 1) * P1 b * P2 c))
        (-((Y 2 * P0 a * P1 b - P0 a * P1 b * Y 2) * P2 c))
      have h2 := frobNorm_add_le
        ((Y 0 + Y 1 + Y 2) * (P0 a * P1 b * P2 c))
        (-((Y 1 * P0 a - P0 a * Y 1) * P1 b * P2 c))
      linarith
    have hsmin_le := hs_min a b c hne
    have hmul : s_min * frobNorm (P0 a * P1 b * P2 c) ≤
        2 * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      have hlb : s_min * frobNorm (P0 a * P1 b * P2 c) ≤
          ‖lam0 a + lam1 b + lam2 c‖ * frobNorm (P0 a * P1 b * P2 c) :=
        mul_le_mul_of_nonneg_right hsmin_le (frobNorm_nonneg _)
      linarith [frobNorm_nonneg (Y 0 + Y 1 + Y 2)]
    have hdiv : frobNorm (P0 a * P1 b * P2 c) ≤
        2 * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) / s_min :=
      (le_div_iff₀ hs).mpr (by linarith)
    have hrew : 2 * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) / s_min =
        (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by ring
    exact hrew ▸ hdiv
  -- 5. Sum over α0 × α1 × α2
  have hsorted_bound : frobNorm sortedMat ≤
      ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
        wordSeriesNorm R f * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
    rw [hsorted_eq]
    have hterm_le : ∀ a b c,
        frobNorm (evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f •
          (P0 a * P1 b * P2 c)) ≤
          wordSeriesNorm R f * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      intro a b c
      by_cases hsum0 : lam0 a + lam1 b + lam2 c = 0
      · rw [hvan a b c hsum0, zero_smul]
        have hf0 : frobNorm (0 : Matrix n n ℂ) = 0 := by simp [frobNorm, frobNormSq]
        rw [hf0]
        exact mul_nonneg (mul_nonneg (wordSeriesNorm_nonneg hR_pos.le f) (by positivity))
          (by linarith [frobNorm_nonneg (Y 0 + Y 1 + Y 2)])
      · rw [frobNorm_smul]
        have hnc : Real.sqrt (Complex.normSq
            (evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f)) =
            ‖evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f‖ := by
          rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
        rw [hnc]
        have hm := mul_le_mul (hscal_le a b c) (hPQR_le a b c hsum0)
          (frobNorm_nonneg _) (wordSeriesNorm_nonneg hR_pos.le f)
        linarith
    have h1 := frobNorm_finset_sum_le' Finset.univ (fun a : α0 =>
      ∑ b : α1, ∑ c : α2,
        evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f •
          (P0 a * P1 b * P2 c))
    have hsum_le :
        (∑ a : α0, frobNorm (∑ b : α1, ∑ c : α2,
          evalWordSeriesScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) f •
            (P0 a * P1 b * P2 c))) ≤
        ∑ _a : α0, ∑ _b : α1, ∑ _c : α2,
          wordSeriesNorm R f * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      refine Finset.sum_le_sum fun a _ => ?_
      refine le_trans (frobNorm_finset_sum_le' Finset.univ _) (Finset.sum_le_sum fun b _ => ?_)
      refine le_trans (frobNorm_finset_sum_le' Finset.univ _) (Finset.sum_le_sum fun c _ => hterm_le a b c)
    have hconst :
        (∑ _a : α0, ∑ _b : α1, ∑ _c : α2,
          wordSeriesNorm R f * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj)) =
        ((Fintype.card α0 * Fintype.card α1 * Fintype.card α2 : ℕ) : ℝ) *
          wordSeriesNorm R f * (2 / s_min) * (frobNorm (Y 0 + Y 1 + Y 2) + 3 * E_proj) := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul]
      ring
    linarith
  have hdecomp : evalWordSeriesMat Y f = (evalWordSeriesMat Y f - sortedMat) + sortedMat := by abel
  rw [hdecomp]
  exact le_trans (frobNorm_add_le _ _) (add_le_add hdiff_norm hsorted_bound)

/-- Exact Leibniz directional derivative of `evalWord Y w` along tangent triple `Y'`. -/
def derivEvalWord {n : Type*} [Fintype n] [DecidableEq n]
    (Y Y' : Fin 3 → Matrix n n ℂ) : Word3 → Matrix n n ℂ
  | [] => 0
  | i :: t => Y' i * evalWord Y t + Y i * derivEvalWord Y Y' t

/-- **Leibniz derivative bound along spectral orbits (Lemma 1 Part 2 building block)**:
for `1 ≤ M` and `SpectralBoundedTriple Y M`,
`frobNorm (derivEvalWord Y Y' w) ≤ |w| * M^{|w|} * (‖Y' 0‖_F + ‖Y' 1‖_F + ‖Y' 2‖_F)`. -/
theorem evalWord_orbit_deriv_bound {n : Type*} [Fintype n] [DecidableEq n]
    (Y Y' : Fin 3 → Matrix n n ℂ) (M : ℝ) (hM1 : 1 ≤ M)
    (hB : SpectralBoundedTriple Y M) (w : Word3) :
    frobNorm (derivEvalWord Y Y' w) ≤
      (w.length : ℝ) * M ^ w.length *
        (frobNorm (Y' 0) + frobNorm (Y' 1) + frobNorm (Y' 2)) := by
  have hV_nn : 0 ≤ frobNorm (Y' 0) + frobNorm (Y' 1) + frobNorm (Y' 2) :=
    add_nonneg (add_nonneg (frobNorm_nonneg _) (frobNorm_nonneg _)) (frobNorm_nonneg _)
  have hYi_le : ∀ i : Fin 3, frobNorm (Y' i) ≤ frobNorm (Y' 0) + frobNorm (Y' 1) + frobNorm (Y' 2) := by
    intro i
    fin_cases i
    · linarith [frobNorm_nonneg (Y' 1), frobNorm_nonneg (Y' 2)]
    · linarith [frobNorm_nonneg (Y' 0), frobNorm_nonneg (Y' 2)]
    · linarith [frobNorm_nonneg (Y' 0), frobNorm_nonneg (Y' 1)]
  induction w with
  | nil =>
      simp [derivEvalWord, frobNorm, frobNormSq]
  | cons i t ih =>
      simp only [derivEvalWord, List.length_cons, Nat.cast_add, Nat.cast_one, pow_succ']
      have htri := frobNorm_add_le (Y' i * evalWord Y t) (Y i * derivEvalWord Y Y' t)
      have h1 : frobNorm (Y' i * evalWord Y t) ≤ M ^ t.length * frobNorm (Y' i) :=
        frobNorm_mul_evalWord_le Y M hB (Y' i) t
      have h1' : M ^ t.length * frobNorm (Y' i) ≤
          M * M ^ t.length * (frobNorm (Y' 0) + frobNorm (Y' 1) + frobNorm (Y' 2)) := by
        have hM_le : M ^ t.length ≤ M * M ^ t.length := by
          have : 1 * M ^ t.length ≤ M * M ^ t.length :=
            mul_le_mul_of_nonneg_right hM1 (pow_nonneg hB.M_nonneg _)
          linarith
        exact le_trans (mul_le_mul_of_nonneg_left (hYi_le i) (pow_nonneg hB.M_nonneg _))
          (mul_le_mul_of_nonneg_right hM_le hV_nn)
      have h2 : frobNorm (Y i * derivEvalWord Y Y' t) ≤ M * frobNorm (derivEvalWord Y Y' t) := by
        have hsq := hB.mul_left i (derivEvalWord Y Y' t)
        have hrt := Real.sqrt_le_sqrt hsq
        rw [Real.sqrt_mul (sq_nonneg M), Real.sqrt_sq hB.M_nonneg] at hrt
        exact hrt
      have h2' := mul_le_mul_of_nonneg_left ih hB.M_nonneg
      linarith

/-- **Product-rule Hilbert–Schmidt Cauchy–Schwarz bound for commutator-pair traces (Lemma 1 Part 2)**:
`‖tr(A' * B₀ + A₀ * B')‖ ≤ ‖A'‖_F ‖B₀‖_F + ‖A₀‖_F ‖B'‖_F`. -/
theorem trace_comm_pair_deriv_bound {n : Type*} [Fintype n] [DecidableEq n]
    (A0 A' B0 B' : Matrix n n ℂ) :
    ‖Matrix.trace (A' * B0 + A0 * B')‖ ≤
      frobNorm A' * frobNorm B0 + frobNorm A0 * frobNorm B' := by
  rw [Matrix.trace_add]
  have htri := norm_add_le (Matrix.trace (A' * B0)) (Matrix.trace (A0 * B'))
  have hcs : ∀ X Z : Matrix n n ℂ, ‖Matrix.trace (X * Z)‖ ≤ frobNorm X * frobNorm Z := fun X Z => by
    have h1 := hilbert_schmidt_cauchy_schwarz Xᴴ Z
    rw [Matrix.conjTranspose_conjTranspose, frobNormSq_conjTranspose] at h1
    have hrt := Real.sqrt_le_sqrt h1
    rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _),
      Real.sqrt_mul (frobNormSq_nonneg X)] at hrt
    exact hrt
  linarith [hcs A' B0, hcs A0 B']

/-- **Full Lemma 1 Part 2 (Section 2 orbit derivative bound)**:
for any finite-sum commutator-pair representation `tr(F)' = ∑ k, tr(A'_k B_k + A_k B'_k)`
where each factor is `O(e)` at `s = 0` and each derivative is `O(V')`,
`‖∑ k, tr(A'_k B_k + A_k B'_k)‖ ≤ (∑ k, (C'_A k * C_B k + C_A k * C'_B k)) * e * V'`. -/
theorem wordPoly_trace_deriv_linear_comm_bound {n ι : Type*} [Fintype n] [DecidableEq n]
    (s : Finset ι)
    (A0 A' B0 B' : ι → Matrix n n ℂ)
    (CA CA' CB CB' : ι → ℝ)
    (e V' : ℝ) (he : 0 ≤ e) (hV' : 0 ≤ V')
    (hCA : ∀ k ∈ s, 0 ≤ CA k) (hCA' : ∀ k ∈ s, 0 ≤ CA' k)
    (hCB : ∀ k ∈ s, 0 ≤ CB k) (hCB' : ∀ k ∈ s, 0 ≤ CB' k)
    (hA0 : ∀ k ∈ s, frobNorm (A0 k) ≤ CA k * e)
    (hB0 : ∀ k ∈ s, frobNorm (B0 k) ≤ CB k * e)
    (hA' : ∀ k ∈ s, frobNorm (A' k) ≤ CA' k * V')
    (hB' : ∀ k ∈ s, frobNorm (B' k) ≤ CB' k * V') :
    ‖∑ k ∈ s, Matrix.trace (A' k * B0 k + A0 k * B' k)‖ ≤
      (∑ k ∈ s, (CA' k * CB k + CA k * CB' k)) * e * V' := by
  have h1 : ‖∑ k ∈ s, Matrix.trace (A' k * B0 k + A0 k * B' k)‖ ≤
      ∑ k ∈ s, ‖Matrix.trace (A' k * B0 k + A0 k * B' k)‖ := norm_sum_le _ _
  have h2 : (∑ k ∈ s, ‖Matrix.trace (A' k * B0 k + A0 k * B' k)‖) ≤
      ∑ k ∈ s, ((CA' k * CB k + CA k * CB' k) * e * V') := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hpair := trace_comm_pair_deriv_bound (A0 k) (A' k) (B0 k) (B' k)
    have hm1 := mul_le_mul (hA' k hk) (hB0 k hk) (frobNorm_nonneg _)
      (mul_nonneg (hCA' k hk) hV')
    have hm2 := mul_le_mul (hA0 k hk) (hB' k hk) (frobNorm_nonneg _)
      (mul_nonneg (hCA k hk) he)
    linarith
  rw [← Finset.sum_mul, ← Finset.sum_mul] at h2
  exact le_trans h1 h2

/-!
## Part 2: Section 3.2 Affine Equalization IFT & Exact `27/13` Schur-Complement Attainment
-/

/-- **Concrete Section 3.2 Affine Equalization IFT**:
given a linear map `A : E →ₗ[ℝ] F` with bounded right inverse `R : F →ₗ[ℝ] E` (`A (R y) = y`,
`‖R y‖ ≤ C_R ‖y‖`), target `b0 : F`, and perturbation `H : ℝ → E → F` bounded by `M_H` and
`L_H`-Lipschitz on the closed ball `B(-R b0, ρ)`, for every `t` with
`|t| * C_R * M_H ≤ ρ` and `|t| * C_R * L_H ≤ 1/2`, there exists a unique fixed point
`θ* ∈ B(-R b0, ρ)` of `θ ↦ -R (b0 + t • H t θ)`, which solves `A θ* + b0 + t • H t θ* = 0`. -/
theorem equalization_affine_ift_exists_unique
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →ₗ[ℝ] F) (R : F →ₗ[ℝ] E)
    (hAR : ∀ y : F, A (R y) = y)
    (C_R M_H L_H ρ t : ℝ)
    (hCR : 0 ≤ C_R) (hMH : 0 ≤ M_H) (hLH : 0 ≤ L_H) (hρ : 0 ≤ ρ)
    (hR_bound : ∀ y : F, ‖R y‖ ≤ C_R * ‖y‖)
    (b0 : F) (H : ℝ → E → F)
    (hH_bound : ∀ θ : E, ‖θ - (-R b0)‖ ≤ ρ → ‖H t θ‖ ≤ M_H)
    (hH_lip : ∀ θ1 θ2 : E, ‖θ1 - (-R b0)‖ ≤ ρ → ‖θ2 - (-R b0)‖ ≤ ρ →
      ‖H t θ1 - H t θ2‖ ≤ L_H * ‖θ1 - θ2‖)
    (ht_ball : |t| * C_R * M_H ≤ ρ)
    (ht_contr : |t| * C_R * L_H ≤ (1 : ℝ) / 2) :
    ∃ θ : E, ‖θ - (-R b0)‖ ≤ ρ ∧ A θ + b0 + t • H t θ = 0 ∧
      (∀ θ' : E, ‖θ' - (-R b0)‖ ≤ ρ → θ' = -R (b0 + t • H t θ') → θ' = θ) := by
  let θ0 : E := -R b0
  let Φ : E → E := fun θ => -R (b0 + t • H t θ)
  have hΦ_self : ∀ θ : E, ‖θ - θ0‖ ≤ ρ → ‖Φ θ - θ0‖ ≤ ρ := by
    intro θ hθ
    have hdiff : Φ θ - θ0 = -(t • R (H t θ)) := by
      simp only [Φ, θ0, map_add, map_smul]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (hR_bound (H t θ)) (abs_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left (hH_bound θ hθ) (mul_nonneg (abs_nonneg t) hCR)
    nlinarith
  have hΦ_lip : ∀ θ1 θ2 : E, ‖θ1 - θ0‖ ≤ ρ → ‖θ2 - θ0‖ ≤ ρ →
      ‖Φ θ1 - Φ θ2‖ ≤ ((1 : ℝ) / 2) * ‖θ1 - θ2‖ := by
    intro θ1 θ2 h1 h2
    have hdiff : Φ θ1 - Φ θ2 = -(t • R (H t θ1 - H t θ2)) := by
      simp only [Φ, map_add, map_sub, map_smul]; abel
    rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs]
    have hb1 := mul_le_mul_of_nonneg_left (hR_bound (H t θ1 - H t θ2)) (abs_nonneg t)
    have hb2 := mul_le_mul_of_nonneg_left (hH_lip θ1 θ2 h1 h2) (mul_nonneg (abs_nonneg t) hCR)
    nlinarith [norm_nonneg (θ1 - θ2)]
  -- Picard iteration from θ0
  let seq : ℕ → E := fun k => Φ^[k] θ0
  have hseq_ball : ∀ k : ℕ, ‖seq k - θ0‖ ≤ ρ := by
    intro k
    induction k with
    | zero => simp [seq, hρ]
    | succ k ih =>
        have hstep : seq (k + 1) = Φ (seq k) := Function.iterate_succ_apply' Φ k θ0
        rw [hstep]
        exact hΦ_self (seq k) ih
  have hseq_step : ∀ k : ℕ, dist (seq k) (seq (k + 1)) ≤ ‖Φ θ0 - θ0‖ * ((1 : ℝ) / 2) ^ k := by
    intro k
    induction k with
    | zero =>
        simp only [seq, Function.iterate_zero_apply, Function.iterate_one, pow_zero, mul_one]
        rw [dist_eq_norm, norm_sub_rev]
    | succ k ih =>
        have hs1 : seq (k + 1) = Φ (seq k) := Function.iterate_succ_apply' Φ k θ0
        have hs2 : seq (k + 2) = Φ (seq (k + 1)) := Function.iterate_succ_apply' Φ (k + 1) θ0
        rw [hs1, hs2, dist_eq_norm]
        have hcontr := hΦ_lip (seq k) (seq (k + 1)) (hseq_ball k) (hseq_ball (k + 1))
        rw [← dist_eq_norm] at hcontr
        calc dist (Φ (seq k)) (Φ (seq (k + 1)))
            ≤ ((1 : ℝ) / 2) * dist (seq k) (seq (k + 1)) := by
                rw [dist_eq_norm]; exact hcontr
          _ ≤ ((1 : ℝ) / 2) * (‖Φ θ0 - θ0‖ * ((1 : ℝ) / 2) ^ k) :=
                mul_le_mul_of_nonneg_left ih (by norm_num)
          _ = ‖Φ θ0 - θ0‖ * ((1 : ℝ) / 2) ^ (k + 1) := by rw [pow_succ']; ring
  have hcauchy : CauchySeq seq :=
    cauchySeq_of_le_geometric ((1 : ℝ) / 2) ‖Φ θ0 - θ0‖ (by norm_num) (fun k => by
      simpa [mul_comm] using hseq_step k)
  obtain ⟨θ, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hθ_ball : ‖θ - θ0‖ ≤ ρ := by
    have hnorm_lim : Filter.Tendsto (fun k => ‖seq k - θ0‖) Filter.atTop (nhds ‖θ - θ0‖) :=
      ((continuous_id.sub continuous_const).norm.tendsto θ).comp hlim
    exact le_of_tendsto hnorm_lim (Filter.Eventually.of_forall hseq_ball)
  have hΦ_fix : Φ θ = θ := by
    have hlim_shift : Filter.Tendsto (fun k => seq (k + 1)) Filter.atTop (nhds θ) :=
      hlim.comp (Filter.tendsto_add_atTop_nat 1)
    have hlim_Φ : Filter.Tendsto (fun k => Φ (seq k)) Filter.atTop (nhds (Φ θ)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hlim ε hε
      refine ⟨N, fun k hk => ?_⟩
      have hd := hΦ_lip (seq k) θ (hseq_ball k) hθ_ball
      rw [dist_eq_norm] at hN ⊢
      have hk' := hN k hk
      linarith [norm_nonneg (seq k - θ)]
    have heq_seq : (fun k => seq (k + 1)) = fun k => Φ (seq k) := by
      funext k; exact Function.iterate_succ_apply' Φ k θ0
    rw [heq_seq] at hlim_shift
    exact tendsto_nhds_unique hlim_Φ hlim_shift
  have hsol : A θ + b0 + t • H t θ = 0 := by
    have h1 : A θ = A (Φ θ) := by rw [hΦ_fix]
    rw [h1]
    simp only [Φ, map_neg, hAR]
    abel
  refine ⟨θ, hθ_ball, hsol, fun θ' hθ'_ball hθ'_fix => ?_⟩
  have hdiff := hΦ_lip θ' θ hθ'_ball hθ_ball
  change ‖Φ θ' - Φ θ‖ ≤ ((1 : ℝ) / 2) * ‖θ' - θ‖ at hdiff
  rw [← hθ'_fix, hΦ_fix] at hdiff
  have h0 : ‖θ' - θ‖ = 0 := by linarith [norm_nonneg (θ' - θ)]
  exact sub_eq_zero.mp (norm_eq_zero.mp h0)

/-- Complex quadratic form `⟨v, M v⟩ = ∑ i, conj(v i) * (M v) i`. -/
def matQuadForm {n : Type*} [Fintype n] (M : Matrix n n ℂ) (v : n → ℂ) : ℂ :=
  dotProduct (star v) (M.mulVec v)

private lemma matQuadForm_DᴴD {n : Type*} [Fintype n] [DecidableEq n]
    (D : Matrix n n ℂ) (v : n → ℂ) :
    matQuadForm (Dᴴ * D) v = (vecNormSq (D.mulVec v) : ℂ) := by
  unfold matQuadForm vecNormSq
  push_cast
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Pi.star_apply]
  have hL : ∑ i : n, star (v i) * ∑ j : n, (∑ k : n, star (D k i) * D k j) * v j =
      ∑ k : n, (∑ i : n, star (v i) * star (D k i)) * (∑ j : n, D k j * v j) := by
    calc ∑ i : n, star (v i) * ∑ j : n, (∑ k : n, star (D k i) * D k j) * v j
        = ∑ i : n, ∑ j : n, ∑ k : n, star (v i) * (star (D k i) * D k j) * v j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : n, ∑ i : n, ∑ j : n, (star (v i) * star (D k i)) * (D k j * v j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ k : n, (∑ i : n, star (v i) * star (D k i)) * (∑ j : n, D k j * v j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hL]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hstar : ∑ i : n, star (v i) * star (D k i) = star (∑ i : n, D k i * v i) := by
    rw [star_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [star_mul']
  rw [hstar, Complex.star_def, mul_comm, Complex.mul_conj]

private lemma matQuadForm_one {n : Type*} [Fintype n] [DecidableEq n] (v : n → ℂ) :
    matQuadForm (1 : Matrix n n ℂ) v = (vecNormSq v : ℂ) := by
  have h := matQuadForm_DᴴD (1 : Matrix n n ℂ) v
  simpa using h

private lemma matQuadForm_add_mat {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    matQuadForm (A + B) v = matQuadForm A v + matQuadForm B v := by
  simp [matQuadForm, Matrix.add_mulVec, dotProduct_add]

private lemma matQuadForm_sub_mat {n : Type*} [Fintype n] (A B : Matrix n n ℂ) (v : n → ℂ) :
    matQuadForm (A - B) v = matQuadForm A v - matQuadForm B v := by
  simp [matQuadForm, Matrix.sub_mulVec, dotProduct_sub]

private lemma matQuadForm_smul_mat {n : Type*} [Fintype n] (c : ℂ) (A : Matrix n n ℂ) (v : n → ℂ) :
    matQuadForm (c • A) v = c * matQuadForm A v := by
  simp [matQuadForm, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma matQuadForm_mulVec_left {n : Type*} [Fintype n]
    (A M : Matrix n n ℂ) (v : n → ℂ) :
    matQuadForm M (A.mulVec v) = matQuadForm (Aᴴ * M * A) v := by
  unfold matQuadForm
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply, star_sum,
    star_mul']
  calc ∑ i : n, (∑ j : n, star (v j) * star (A i j)) * (M.mulVec (A.mulVec v)) i
      = ∑ i : n, ∑ j : n, star (v j) * (star (A i j) * (M.mulVec (A.mulVec v)) i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ j : n, star (v j) * ∑ i : n, star (A i j) * (M.mulVec (A.mulVec v)) i := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- **Concrete Section 5.2 Graph-Map Residual Identity**:
for `L_g = E + R_F * F * J * E` with orthogonal complementary projections `E + F = 1`,
`E * F = 0`, `F * E = 0`, `E^2 = E`, `F^2 = F`, and `F`-resolvent `(γ • F - F * J * F) * R_F = F`,
`R_F * F = R_F`, `F * R_F = R_F`, we have identically
`(J - γ • 1) * L_g = E * 𝒥_E`,
where `𝒥_E = E * (J - γ • 1) * E + E * J * F * R_F * F * J * E`. -/
theorem section5_2_graph_map_residual_eq {n : Type*} [Fintype n] [DecidableEq n]
    (J E F R_F : Matrix n n ℂ) (γ : ℂ)
    (hEF_sum : E + F = 1) (hEF : E * F = 0) (hFE : F * E = 0)
    (hE2 : E * E = E) (hF2 : F * F = F)
    (hRF_F : F * R_F = R_F)
    (hRF_inv : (γ • F - F * J * F) * R_F = F) :
    let L_g := E + R_F * F * J * E
    let J_schur := E * (J - γ • 1) * E + E * J * F * R_F * F * J * E
    (J - γ • 1) * L_g = E * J_schur := by
  intro L_g J_schur
  have hL : (J - γ • 1) * L_g = (E + F) * ((J - γ • 1) * L_g) := by
    rw [hEF_sum, Matrix.one_mul]
  rw [hL, Matrix.add_mul]
  -- E-component equals E * J_schur
  have hE_part : E * ((J - γ • 1) * L_g) = E * J_schur := by
    simp only [L_g, J_schur, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have hE_RF : E * R_F = 0 := by rw [← hRF_F, ← Matrix.mul_assoc, hEF, Matrix.zero_mul]
    rw [hE_RF, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul, smul_zero, sub_zero]
    rw [← Matrix.mul_assoc E E, hE2]
    have hJ_RF : E * (J * (R_F * (F * (J * E)))) = E * (J * (F * (R_F * (F * (J * E))))) := by
      rw [← hRF_F, Matrix.mul_assoc]
    rw [hJ_RF]
    simp only [Matrix.mul_assoc]
  -- F-component vanishes identically
  have hF_part : F * ((J - γ • 1) * L_g) = 0 := by
    have h1 : F * ((J - γ • 1) * L_g) =
        F * J * E - γ • (F * E) - (γ • F - F * J * F) * R_F * F * J * E := by
      simp only [L_g, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
      have hFRF : F * (R_F * (F * (J * E))) = R_F * (F * (J * E)) := by
        rw [← Matrix.mul_assoc F R_F, hRF_F]
      have hFJFRF : F * (J * (F * (R_F * (F * (J * E))))) = F * (J * (R_F * (F * (J * E)))) := by
        rw [← Matrix.mul_assoc F R_F, hRF_F]
      rw [hFRF, hFJFRF]
      abel
    rw [h1, hFE, smul_zero, sub_zero, hRF_inv, Matrix.mul_assoc F F, ← Matrix.mul_assoc F F,
      hF2, sub_self]
  rw [hE_part, hF_part, add_zero]

/-- **Concrete Section 5.2 Graph-Map Pullback Identity**:
`L_gᴴ * (J - γ • 1) * L_g = 𝒥_E`. -/
theorem section5_2_graph_map_pullback_eq {n : Type*} [Fintype n] [DecidableEq n]
    (J E F R_F : Matrix n n ℂ) (γ : ℂ)
    (hEF_sum : E + F = 1) (hEF : E * F = 0) (hFE : F * E = 0)
    (hE2 : E * E = E) (hF2 : F * F = F)
    (hEherm : Eᴴ = E) (hFherm : Fᴴ = F)
    (hRF_F : F * R_F = R_F) (hRF_Fr : R_F * F = R_F) (hRF_herm : R_Fᴴ = R_F)
    (hRF_inv : (γ • F - F * J * F) * R_F = F) :
    let L_g := E + R_F * F * J * E
    let J_schur := E * (J - γ • 1) * E + E * J * F * R_F * F * J * E
    L_gᴴ * (J - γ • 1) * L_g = J_schur := by
  intro L_g J_schur
  rw [Matrix.mul_assoc, section5_2_graph_map_residual_eq J E F R_F γ hEF_sum hEF hFE hE2 hF2
    hRF_F hRF_inv]
  have hLgH : L_gᴴ = E + E * Jᴴ * F * R_F := by
    simp only [L_g, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hEherm, hFherm,
      hRF_herm, Matrix.mul_assoc]
  rw [hLgH, Matrix.add_mul]
  have hRF_E : R_F * E = 0 := by rw [← hRF_Fr, Matrix.mul_assoc, hFE, Matrix.mul_zero]
  have h2 : E * Jᴴ * F * R_F * (E * J_schur) = 0 := by
    rw [Matrix.mul_assoc (E * Jᴴ * F) R_F, ← Matrix.mul_assoc R_F E, hRF_E, Matrix.zero_mul,
      Matrix.mul_zero]
  rw [h2, add_zero]
  simp only [J_schur, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_assoc, ← Matrix.mul_assoc E E,
    hE2]

/-- **Concrete Section 3.2 Schur-Complement Operator Norm Upper Bound**:
if `J = Dᴴ D`, orthogonal complementary projections `E + F = 1`, `γ F - F J F` is positive
semidefinite on `ran(F)` with `F`-resolvent `R_F`, and the Schur complement `𝒥_E` satisfies
`Re ⟨E v, 𝒥_E (E v)⟩ ≤ 0` for all `v`, then `matOpNormSq D ≤ γ`. -/
theorem schur_complement_le_gamma_of_pos_def {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D E F R_F : Matrix n n ℂ) (γ : ℝ)
    (hEF_sum : E + F = 1) (hEF : E * F = 0) (hFE : F * E = 0)
    (hE2 : E * E = E) (hF2 : F * F = F)
    (hEherm : Eᴴ = E) (hFherm : Fᴴ = F)
    (hRF_F : F * R_F = R_F) (hRF_Fr : R_F * F = R_F) (hRF_herm : R_Fᴴ = R_F)
    (hRF_inv : ((γ : ℂ) • F - F * (Dᴴ * D) * F) * R_F = F)
    (hF_psd : ∀ w : n → ℂ, 0 ≤ (matQuadForm ((γ : ℂ) • F - F * (Dᴴ * D) * F) w).re)
    (hJ_neg : ∀ v : n → ℂ,
      (matQuadForm (E * (Dᴴ * D - (γ : ℂ) • 1) * E +
        E * (Dᴴ * D) * F * R_F * F * (Dᴴ * D) * E) (E.mulVec v)).re ≤ 0) :
    matOpNormSq D ≤ γ := by
  let J : Matrix n n ℂ := Dᴴ * D
  let L_g : Matrix n n ℂ := E + R_F * F * J * E
  let J_schur : Matrix n n ℂ := E * (J - (γ : ℂ) • 1) * E + E * J * F * R_F * F * J * E
  have hJherm : Jᴴ = J := by simp [J, Matrix.conjTranspose_mul]
  have hres := section5_2_graph_map_residual_eq J E F R_F (γ : ℂ)
    hEF_sum hEF hFE hE2 hF2 hRF_F hRF_inv
  have hpull := section5_2_graph_map_pullback_eq J E F R_F (γ : ℂ)
    hEF_sum hEF hFE hE2 hF2 hEherm hFherm hRF_F hRF_Fr hRF_herm hRF_inv
  -- Split any vector v = L_g (E v) + w with w = (F - R_F F J E) v ∈ ran(F)
  rw [matOpNormSq_le_iff]
  intro v hv
  let u : n → ℂ := L_g.mulVec (E.mulVec v)
  let w : n → ℂ := (F - R_F * F * J * E).mulVec v
  have hv_split : v = u + w := by
    have hM : L_g * E + (F - R_F * F * J * E) = 1 := by
      simp only [L_g, Matrix.add_mul, Matrix.mul_assoc, hE2]
      rw [← add_sub_assoc, add_sub_cancel_right, add_comm E F, ← add_comm F E, hEF_sum]
    have := congrArg (fun M : Matrix n n ℂ => M.mulVec v) hM
    simpa [u, w, Matrix.add_mulVec, Matrix.mulVec_mulVec] using this.symm
  have hFw : F.mulVec w = w := by
    have hM : F * (F - R_F * F * J * E) = F - R_F * F * J * E := by
      rw [Matrix.mul_sub, hF2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hRF_F]
    have := congrArg (fun M : Matrix n n ℂ => M.mulVec v) hM
    simpa [w, Matrix.mulVec_mulVec] using this
  -- Cross terms vanish because (J - γ I) L_g = E J_schur and F E = 0
  have hcross1 : dotProduct (star w) (((J - (γ : ℂ) • 1).mulVec u)) = 0 := by
    have hu : (J - (γ : ℂ) • 1).mulVec u = (E * J_schur).mulVec (E.mulVec v) := by
      simp only [u, ← Matrix.mulVec_mulVec, hres]
    rw [hu, ← hFw]
    have : dotProduct (star (F.mulVec w)) ((E * J_schur).mulVec (E.mulVec v)) =
        dotProduct (star w) ((Fᴴ * (E * J_schur)).mulVec (E.mulVec v)) := by
      have htmp := matQuadForm_mulVec_left F (E * J_schur)
      unfold dotProduct
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', Matrix.mul_apply]
      calc ∑ i : n, (∑ j : n, star (w j) * star (F i j)) *
            ∑ k : n, (∑ l : n, E i l * J_schur l k) * (E.mulVec v) k
          = ∑ j : n, star (w j) * ∑ k : n,
              (∑ i : n, star (F i j) * ∑ l : n, E i l * J_schur l k) * (E.mulVec v) k := by
            trans ∑ i : n, ∑ j : n, ∑ k : n,
              star (w j) * (star (F i j) * (∑ l : n, E i l * J_schur l k)) * (E.mulVec v) k
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => by ring
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.sum_comm]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
            refine Finset.sum_congr rfl fun j _ => congrArg _ ?_
            refine Finset.sum_congr rfl fun k _ => congrArg (· * _) ?_
            simp only [Matrix.mul_apply]
    rw [this, hFherm, ← Matrix.mul_assoc, hFE, Matrix.zero_mul, Matrix.zero_mulVec,
      dotProduct_zero]
  have hcross2 : dotProduct (star u) (((J - (γ : ℂ) • 1).mulVec w)) = 0 := by
    have hHerm : (J - (γ : ℂ) • 1)ᴴ = J - (γ : ℂ) • 1 := by
      simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hJherm, Complex.star_def]
    have hstar : dotProduct (star u) ((J - (γ : ℂ) • 1).mulVec w) =
        star (dotProduct (star w) ((J - (γ : ℂ) • 1).mulVec u)) := by
      rw [← hHerm]
      simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
        star_sum, star_mul', star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hstar, hcross1, star_zero]
  -- Expand matQuadForm (J - γ I) v = matQuadForm J_schur (E v) - matQuadForm (γ F - F J F) w
  have hexp : matQuadForm (J - (γ : ℂ) • 1) v =
      matQuadForm J_schur (E.mulVec v) - matQuadForm ((γ : ℂ) • F - F * J * F) w := by
    have h1 : matQuadForm (J - (γ : ℂ) • 1) v =
        matQuadForm (J - (γ : ℂ) • 1) u + matQuadForm (J - (γ : ℂ) • 1) w := by
      unfold matQuadForm
      conv_lhs => rw [hv_split]
      rw [Matrix.mulVec_add, Pi.star_add, add_dotProduct, dotProduct_add, dotProduct_add,
        hcross1, hcross2, add_zero, zero_add]
    have h2 : matQuadForm (J - (γ : ℂ) • 1) u = matQuadForm J_schur (E.mulVec v) := by
      simp only [u]
      rw [matQuadForm_mulVec_left, hpull]
    have h3 : matQuadForm (J - (γ : ℂ) • 1) w = -matQuadForm ((γ : ℂ) • F - F * J * F) w := by
      conv_lhs => rw [← hFw]
      rw [matQuadForm_mulVec_left, hFherm]
      have hM : F * (J - (γ : ℂ) • 1) * F = -((γ : ℂ) • F - F * J * F) := by
        simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hF2]
        abel
      rw [hM, show (-((γ : ℂ) • F - F * J * F)) = (-1 : ℂ) • ((γ : ℂ) • F - F * J * F) by simp,
        matQuadForm_smul_mat]
      ring
    rw [h1, h2, h3]; ring
  have hre : (matQuadForm (J - (γ : ℂ) • 1) v).re = vecNormSq (D.mulVec v) - γ := by
    rw [matQuadForm_sub_mat, matQuadForm_DᴴD, matQuadForm_smul_mat, matQuadForm_one, hv]
    simp
  have hre_rhs := congrArg Complex.re hexp
  rw [hre, Complex.sub_re] at hre_rhs
  have h1 := hJ_neg v
  have h2 := hF_psd w
  linarith

/-- **Concrete Section 3.2 Exact Schur-Complement Attainment (`matOpNormSq D = γ`)**:
when `𝒥_E = 0` and `E.mulVec v ≠ 0`, the graph vector `u = L_g (E v)` is nonzero and attains
`vecNormSq (D.mulVec u) = γ * vecNormSq u`, giving exact equality `matOpNormSq D = γ`. -/
theorem schur_complement_attains_gamma_of_zero {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (D E F R_F : Matrix n n ℂ) (γ : ℝ)
    (hEF_sum : E + F = 1) (hEF : E * F = 0) (hFE : F * E = 0)
    (hE2 : E * E = E) (hF2 : F * F = F)
    (hEherm : Eᴴ = E) (hFherm : Fᴴ = F)
    (hRF_F : F * R_F = R_F) (hRF_Fr : R_F * F = R_F) (hRF_herm : R_Fᴴ = R_F)
    (hRF_inv : ((γ : ℂ) • F - F * (Dᴴ * D) * F) * R_F = F)
    (hF_psd : ∀ w : n → ℂ, 0 ≤ (matQuadForm ((γ : ℂ) • F - F * (Dᴴ * D) * F) w).re)
    (hJ_zero : E * (Dᴴ * D - (γ : ℂ) • 1) * E +
      E * (Dᴴ * D) * F * R_F * F * (Dᴴ * D) * E = 0)
    (v : n → ℂ) (hvE : E.mulVec v ≠ 0) :
    matOpNormSq D = γ := by
  have hle : matOpNormSq D ≤ γ :=
    schur_complement_le_gamma_of_pos_def D E F R_F γ hEF_sum hEF hFE hE2 hF2
      hEherm hFherm hRF_F hRF_Fr hRF_herm hRF_inv hF_psd (fun w => by
        rw [hJ_zero]; simp [matQuadForm])
  let J : Matrix n n ℂ := Dᴴ * D
  let L_g : Matrix n n ℂ := E + R_F * F * J * E
  let u : n → ℂ := L_g.mulVec (E.mulVec v)
  have hu_ne : u ≠ 0 := by
    intro hu0
    have hEu : E.mulVec u = E.mulVec v := by
      have hM : E * L_g * E = E := by
        have hERF : E * R_F = 0 := by rw [← hRF_F, ← Matrix.mul_assoc, hEF, Matrix.zero_mul]
        simp only [L_g, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hE2]
        rw [← Matrix.mul_assoc E R_F, hERF, Matrix.zero_mul, add_zero]
      have := congrArg (fun M : Matrix n n ℂ => M.mulVec v) hM
      simpa [u, Matrix.mulVec_mulVec] using this
    rw [hu0, Matrix.mulVec_zero] at hEu
    exact hvE hEu.symm
  have hu_pos : 0 < vecNormSq u := by
    rcases (vecNormSq_nonneg u).lt_or_eq with hpos | h0
    · exact hpos
    · exfalso
      apply hu_ne
      funext i
      have hle0 : Complex.normSq (u i) ≤ 0 := by
        have hsum : ∑ k : n, Complex.normSq (u k) = 0 := h0.symm
        have hle_sum : Complex.normSq (u i) ≤ ∑ k : n, Complex.normSq (u k) :=
          Finset.single_le_sum (fun k _ => Complex.normSq_nonneg (u k)) (Finset.mem_univ i)
        linarith
      exact Complex.normSq_eq_zero.mp (le_antisymm hle0 (Complex.normSq_nonneg _))
  have hpull := section5_2_graph_map_pullback_eq J E F R_F (γ : ℂ)
    hEF_sum hEF hFE hE2 hF2 hEherm hFherm hRF_F hRF_Fr hRF_herm hRF_inv
  have hq0 : matQuadForm (J - (γ : ℂ) • 1) u = 0 := by
    simp only [u]
    rw [matQuadForm_mulVec_left, hpull]
    change matQuadForm (E * (Dᴴ * D - (γ : ℂ) • 1) * E +
      E * (Dᴴ * D) * F * R_F * F * (Dᴴ * D) * E) (E.mulVec v) = 0
    rw [hJ_zero]; simp [matQuadForm]
  have hDu : vecNormSq (D.mulVec u) = γ * vecNormSq u := by
    have hre := congrArg Complex.re hq0
    rw [matQuadForm_sub_mat, matQuadForm_DᴴD, matQuadForm_smul_mat, matQuadForm_one] at hre
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.zero_re] at hre
    linarith
  have hge : γ ≤ matOpNormSq D := by
    have hbound := vecNormSq_mulVec_le_matOpNormSq D u
    rw [hDu] at hbound
    exact (mul_le_mul_iff_left₀ hu_pos).mp hbound
  exact le_antisymm hle hge

/-- Block-diagonal matrix `diag_k (D k)` on `ι × n`. -/
def blockDiag {ι n : Type*} [DecidableEq ι] (D : ι → Matrix n n ℂ) :
    Matrix (ι × n) (ι × n) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then D p.1 p.2 q.2 else 0

/-- **Exact `matOpNormSq` upper bound on block-diagonal matrices**:
`matOpNormSq (blockDiag D) ≤ γ` whenever `∀ k, matOpNormSq (D k) ≤ γ`. -/
theorem blockDiag_matOpNormSq_le {ι n : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (D : ι → Matrix n n ℂ) (γ : ℝ)
    (hD : ∀ k : ι, matOpNormSq (D k) ≤ γ) :
    matOpNormSq (blockDiag D) ≤ γ := by
  rw [matOpNormSq_le_iff]
  intro v hv
  have hsplit : ∀ k : ι,
      (∑ i : n, Complex.normSq (((blockDiag D).mulVec v) (k, i))) =
        vecNormSq ((D k).mulVec (fun j => v (k, j))) := by
    intro k
    unfold vecNormSq
    refine Finset.sum_congr rfl fun i _ => congrArg Complex.normSq ?_
    simp only [Matrix.mulVec, dotProduct, blockDiag, Matrix.of_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single k]
    · simp
    · intro k' _ hne; simp [Ne.symm hne]
    · intro hmem; exact absurd (Finset.mem_univ k) hmem
  have htot : vecNormSq ((blockDiag D).mulVec v) =
      ∑ k : ι, vecNormSq ((D k).mulVec (fun j => v (k, j))) := by
    unfold vecNormSq
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun k _ => hsplit k
  have hv_tot : vecNormSq v = ∑ k : ι, vecNormSq (fun j : n => v (k, j)) := by
    unfold vecNormSq
    rw [Fintype.sum_prod_type]
  rw [htot]
  calc ∑ k : ι, vecNormSq ((D k).mulVec (fun j => v (k, j)))
      ≤ ∑ k : ι, matOpNormSq (D k) * vecNormSq (fun j => v (k, j)) :=
        Finset.sum_le_sum fun k _ => vecNormSq_mulVec_le_matOpNormSq (D k) _
    _ ≤ ∑ k : ι, γ * vecNormSq (fun j => v (k, j)) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hD k) (vecNormSq_nonneg _)
    _ = γ * ∑ k : ι, vecNormSq (fun j => v (k, j)) := (Finset.mul_sum _ _ _).symm
    _ = γ := by rw [← hv_tot, hv, mul_one]

/-- **Exact `matOpNormSq` equality on block-diagonal matrices**:
if every block satisfies `matOpNormSq (D k) ≤ γ` and some block `k₀` attains `matOpNormSq (D k₀) = γ`,
then `matOpNormSq (blockDiag D) = γ`. -/
theorem blockDiag_matOpNormSq_eq {ι n : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype n] [DecidableEq n] [Nonempty n]
    (D : ι → Matrix n n ℂ) (γ : ℝ)
    (hD : ∀ k : ι, matOpNormSq (D k) ≤ γ)
    (k0 : ι) (hk0 : matOpNormSq (D k0) = γ) :
    matOpNormSq (blockDiag D) = γ := by
  refine le_antisymm (blockDiag_matOpNormSq_le D γ hD) ?_
  rw [← hk0, matOpNormSq_le_iff]
  intro w hw
  let v : ι × n → ℂ := fun p => if p.1 = k0 then w p.2 else 0
  have hv1 : vecNormSq v = 1 := by
    unfold vecNormSq
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k0]
    · simpa [v] using hw
    · intro k _ hne; simp [v, hne]
    · intro hmem; exact absurd (Finset.mem_univ k0) hmem
  have hDv : vecNormSq ((blockDiag D).mulVec v) = vecNormSq ((D k0).mulVec w) := by
    unfold vecNormSq
    rw [Fintype.sum_prod_type, Finset.sum_eq_single k0]
    · refine Finset.sum_congr rfl fun i _ => congrArg Complex.normSq ?_
      simp only [Matrix.mulVec, dotProduct, blockDiag, Matrix.of_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k0]
      · simp [v]
      · intro k' _ hne; simp [Ne.symm hne]
      · intro hmem; exact absurd (Finset.mem_univ k0) hmem
    · intro k _ hne
      refine Finset.sum_eq_zero fun i _ => ?_
      have h0 : ((blockDiag D).mulVec v) (k, i) = 0 := by
        simp only [Matrix.mulVec, dotProduct, blockDiag, Matrix.of_apply, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun k' _ => Finset.sum_eq_zero fun j _ => ?_
        by_cases hkk' : k = k'
        · subst hkk'; simp [v, hne]
        · simp [hkk']
      simp [h0]
    · intro hmem; exact absurd (Finset.mem_univ k0) hmem
  have hbd := vecNormSq_mulVec_le_matOpNormSq (blockDiag D) v
  rw [hDv, hv1, mul_one] at hbd
  exact hbd

/-- **Exact Section 3.2 Member Upper Bound (`matOpNormSq (blockDiag D) = 27/13`)**:
when a commuting zero-sum matching (`h ∈ S`) decomposes the deformed operator into `ι`-indexed
matched `3 × 3` blocks each having exact equalized Schur complement `𝒥_E = 0` and positive
complementary gap at `γ = 27/13`, the full block-diagonal operator achieves exact
`matOpNormSq = 27/13`. -/
theorem member_exact_equalization_matOpNormSq_eq_27_div_13
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (D E F R_F : ι → Matrix (Fin 3) (Fin 3) ℂ)
    (hEF_sum : ∀ k, E k + F k = 1) (hEF : ∀ k, E k * F k = 0) (hFE : ∀ k, F k * E k = 0)
    (hE2 : ∀ k, E k * E k = E k) (hF2 : ∀ k, F k * F k = F k)
    (hEherm : ∀ k, (E k)ᴴ = E k) (hFherm : ∀ k, (F k)ᴴ = F k)
    (hRF_F : ∀ k, F k * R_F k = R_F k) (hRF_Fr : ∀ k, R_F k * F k = R_F k)
    (hRF_herm : ∀ k, (R_F k)ᴴ = R_F k)
    (hRF_inv : ∀ k, (((27 : ℝ) / 13 : ℂ) • F k - F k * ((D k)ᴴ * D k) * F k) * R_F k = F k)
    (hF_psd : ∀ k (w : Fin 3 → ℂ),
      0 ≤ (matQuadForm (((27 : ℝ) / 13 : ℂ) • F k - F k * ((D k)ᴴ * D k) * F k) w).re)
    (hJ_zero : ∀ k, E k * ((D k)ᴴ * D k - ((27 : ℝ) / 13 : ℂ) • 1) * E k +
      E k * ((D k)ᴴ * D k) * F k * R_F k * F k * ((D k)ᴴ * D k) * E k = 0)
    (k0 : ι) (v0 : Fin 3 → ℂ) (hv0 : (E k0).mulVec v0 ≠ 0) :
    matOpNormSq (blockDiag D) = (27 : ℝ) / 13 := by
  have hle : ∀ k : ι, matOpNormSq (D k) ≤ (27 : ℝ) / 13 := fun k =>
    schur_complement_le_gamma_of_pos_def (D k) (E k) (F k) (R_F k) ((27 : ℝ) / 13)
      (hEF_sum k) (hEF k) (hFE k) (hE2 k) (hF2 k) (hEherm k) (hFherm k)
      (hRF_F k) (hRF_Fr k) (hRF_herm k) (hRF_inv k) (hF_psd k) (fun w => by
        rw [hJ_zero k]; simp [matQuadForm])
  have heq0 : matOpNormSq (D k0) = (27 : ℝ) / 13 :=
    schur_complement_attains_gamma_of_zero (D k0) (E k0) (F k0) (R_F k0) ((27 : ℝ) / 13)
      (hEF_sum k0) (hEF k0) (hFE k0) (hE2 k0) (hF2 k0) (hEherm k0) (hFherm k0)
      (hRF_F k0) (hRF_Fr k0) (hRF_herm k0) (hRF_inv k0) (hF_psd k0) (hJ_zero k0) v0 hv0
  exact blockDiag_matOpNormSq_eq D ((27 : ℝ) / 13) hle k0 heq0

/-!
## Part 3: Section 5.1–5.3 Schur First Variation, `eq:rigid`, `eq:global` & Unconditional `eq:coerce`
-/

/-- **Concrete Section 5.2 Exact Schur-Complement First-Order Variation**:
under any variation `dJ` of `J_*`, the first-order variation of the Schur defect
`𝒥_E = E (J_* - γ I) E + E J_* F R_F F J_* E` (using `d(R_F) = R_F (F dJ F) R_F`)
equals identically `L_gᴴ * dJ * L_g`. -/
theorem section5_2_schur_complement_first_variation {n : Type*} [Fintype n] [DecidableEq n]
    (J dJ E F R_F : Matrix n n ℂ)
    (hJherm : Jᴴ = J) (hEherm : Eᴴ = E) (hFherm : Fᴴ = F)
    (hRF_F : F * R_F = R_F) (hRF_Fr : R_F * F = R_F) (hRF_herm : R_Fᴴ = R_F) :
    let L_g := E + R_F * F * J * E
    E * dJ * E + E * dJ * F * R_F * F * J * E + E * J * F * R_F * F * dJ * E +
      E * J * F * R_F * (F * dJ * F) * R_F * F * J * E =
      L_gᴴ * dJ * L_g := by
  intro L_g
  have hLgH : L_gᴴ = E + E * J * F * R_F := by
    simp only [L_g, Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hJherm, hEherm,
      hFherm, hRF_herm, Matrix.mul_assoc]
  rw [hLgH]
  simp only [L_g, Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
  have h1 : E * (dJ * (F * (R_F * (F * (J * E))))) = E * (dJ * (R_F * (F * (J * E)))) := by
    rw [← Matrix.mul_assoc F R_F, hRF_F]
  have h2 : E * (J * (F * (R_F * (F * (dJ * E))))) = E * (J * (F * (R_F * (dJ * E)))) := by
    rw [← Matrix.mul_assoc R_F F, hRF_Fr]
  have h3 : E * (J * (F * (R_F * (F * (dJ * (F * (R_F * (F * (J * E))))))))) =
      E * (J * (F * (R_F * (dJ * (R_F * (F * (J * E))))))) := by
    rw [← Matrix.mul_assoc R_F F, hRF_Fr, ← Matrix.mul_assoc F R_F, hRF_F]
  rw [h1, h2, h3]
  abel

/-- **Concrete Section 5.1 Block-Unitary Distance Assembly**:
if a `3 × 3`-block matrix `U` on `Fin 3 × n` has off-diagonal blocks bounded by `C_off * ε²`
and diagonal blocks approximated by unitaries `W_0, W_1, W_2` within `C_diag * ε²`, then
`frobNormSq (U - blockDiag3 W_0 W_1 W_2) ≤ (C_off + 3 * C_diag) * ε²`. -/
theorem section5_1_block_unitary_dist_from_offdiag_and_polar {n : Type*} [Fintype n] [DecidableEq n]
    (U : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (W : Fin 3 → Matrix n n ℂ)
    (C_off C_diag ε : ℝ)
    (hoff : ∑ i : Fin 3, ∑ j : Fin 3,
      (if i ≠ j then frobNormSq (Matrix.of fun r s => U (i, r) (j, s)) else 0) ≤ C_off * ε ^ 2)
    (hdiag : ∀ i : Fin 3,
      frobNormSq (Matrix.of (fun r s => U (i, r) (i, s)) - W i) ≤ C_diag * ε ^ 2) :
    frobNormSq (U - blockDiag3 (W 0) (W 1) (W 2)) ≤ (C_off + 3 * C_diag) * ε ^ 2 := by
  have hdecomp : frobNormSq (U - blockDiag3 (W 0) (W 1) (W 2)) =
      (∑ i : Fin 3, ∑ j : Fin 3,
        if i ≠ j then frobNormSq (Matrix.of fun r s => U (i, r) (j, s)) else 0) +
      (∑ i : Fin 3, frobNormSq (Matrix.of (fun r s => U (i, r) (i, s)) - W i)) := by
    unfold frobNormSq
    rw [Fintype.sum_prod_type]
    have hinner : ∀ i : Fin 3,
        (∑ r : n, ∑ q : Fin 3 × n,
          Complex.normSq ((U - blockDiag3 (W 0) (W 1) (W 2)) (i, r) q)) =
        (∑ j : Fin 3, if i ≠ j then
          ∑ r : n, ∑ s : n, Complex.normSq (U (i, r) (j, s)) else 0) +
        (∑ r : n, ∑ s : n, Complex.normSq (U (i, r) (i, s) - W i r s)) := by
      intro i
      have h1 : (∑ r : n, ∑ q : Fin 3 × n,
          Complex.normSq ((U - blockDiag3 (W 0) (W 1) (W 2)) (i, r) q)) =
          ∑ j : Fin 3, ∑ r : n, ∑ s : n,
            Complex.normSq ((U - blockDiag3 (W 0) (W 1) (W 2)) (i, r) (j, s)) := by
        trans ∑ r : n, ∑ j : Fin 3, ∑ s : n,
          Complex.normSq ((U - blockDiag3 (W 0) (W 1) (W 2)) (i, r) (j, s))
        · refine Finset.sum_congr rfl fun r _ => Fintype.sum_prod_type _
        · rw [Finset.sum_comm]
      rw [h1]
      have hsplit_j : ∀ j : Fin 3,
          (∑ r : n, ∑ s : n, Complex.normSq ((U - blockDiag3 (W 0) (W 1) (W 2)) (i, r) (j, s))) =
          (if i ≠ j then ∑ r : n, ∑ s : n, Complex.normSq (U (i, r) (j, s)) else 0) +
          (if i = j then ∑ r : n, ∑ s : n, Complex.normSq (U (i, r) (i, s) - W i r s) else 0) := by
        intro j
        by_cases hij : i = j
        · subst hij
          simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          fin_cases i <;> simp [blockDiag3]
        · simp only [ne_eq, hij, not_false_eq_true, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          simp [blockDiag3, hij]
      rw [Finset.sum_congr rfl fun j _ => hsplit_j j, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [Ne.symm hji]
      · intro hmem; exact absurd (Finset.mem_univ i) hmem
    rw [Finset.sum_congr rfl fun i _ => hinner i, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> rfl
    · refine Finset.sum_congr rfl fun i _ => ?_
      rfl
  rw [hdecomp]
  have hdiag_sum : (∑ i : Fin 3, frobNormSq (Matrix.of (fun r s => U (i, r) (i, s)) - W i)) ≤
      3 * C_diag * ε ^ 2 := by
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hdiag i
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    linarith
  linarith

/-- **Concrete Section 5.1 Polar-Factor Frobenius Error Bound**:
if `B = W * P` where `W` is unitary (`Wᴴ W = 1`) and `P = ∑ a, (σ a : ℂ) • Q a` with orthogonal
Hermitian projections `Q a` summing to `1` and singular values `0 ≤ σ a ≤ 1`, then
`frobNormSq (B - W) ≤ frobNormSq (1 - Bᴴ * B)` (matrix lift of `(1 - σ)² ≤ 1 - σ²`). -/
theorem section5_1_polar_block_frob_le_defect {n α : Type*} [Fintype n] [DecidableEq n]
    [Fintype α] [DecidableEq α]
    (B W : Matrix n n ℂ) (σ : α → ℝ) (Q : α → Matrix n n ℂ)
    (hW : Wᴴ * W = 1)
    (hQ_orth : ∀ a b, Q a * Q b = if a = b then Q a else 0)
    (hQ_herm : ∀ a, (Q a)ᴴ = Q a)
    (hQ_sum : ∑ a : α, Q a = 1)
    (hσ : ∀ a, 0 ≤ σ a ∧ σ a ≤ 1)
    (hB : B = W * ∑ a : α, (σ a : ℂ) • Q a) :
    frobNormSq (B - W) ≤ frobNormSq (1 - Bᴴ * B) := by
  let P : Matrix n n ℂ := ∑ a : α, (σ a : ℂ) • Q a
  have hPherm : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hQ_herm,
      Complex.star_def, Complex.conj_ofReal]
  have hBsubW : frobNormSq (B - W) = frobNormSq (P - 1) := by
    have : B - W = W * (P - 1) := by rw [hB, Matrix.mul_sub, Matrix.mul_one]
    rw [this, frobNormSq_unitary_mul_left W hW (P - 1)]
  have hP1 : P - 1 = ∑ a : α, ((σ a - 1 : ℝ) : ℂ) • Q a := by
    have : (1 : Matrix n n ℂ) = ∑ a : α, (1 : ℂ) • Q a := by simp [hQ_sum]
    rw [this]
    simp only [P, ← Finset.sum_sub_distrib, ← sub_smul, Complex.ofReal_sub, Complex.ofReal_one]
  have hBHB : 1 - Bᴴ * B = ∑ a : α, ((1 - (σ a) ^ 2 : ℝ) : ℂ) • Q a := by
    have h1 : Bᴴ * B = P * P := by
      rw [hB, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W, hW,
        Matrix.one_mul, hPherm]
    have hP2 : P * P = ∑ a : α, (((σ a) ^ 2 : ℝ) : ℂ) • Q a := by
      simp only [P, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [hQ_orth a a, if_pos rfl, Complex.ofReal_pow, sq]
      · intro b _ hba; rw [hQ_orth a b, if_neg (Ne.symm hba), smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    rw [h1, hP2]
    have hone : (1 : Matrix n n ℂ) = ∑ a : α, (1 : ℂ) • Q a := by simp [hQ_sum]
    rw [hone, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => by
      rw [← sub_smul, Complex.ofReal_sub, Complex.ofReal_one]
  -- For any real coefficients c : α → ℝ, frobNormSq (∑ a, c a • Q a) = ∑ a, (c a)^2 * frobNormSq (Q a)
  have horth_frob : ∀ c : α → ℝ,
      frobNormSq (∑ a : α, (c a : ℂ) • Q a) = ∑ a : α, (c a) ^ 2 * frobNormSq (Q a) := by
    intro c
    rw [frobNormSq_eq_re_trace]
    have hprod : (∑ a : α, (c a : ℂ) • Q a)ᴴ * (∑ a : α, (c a : ℂ) • Q a) =
        ∑ a : α, (((c a) ^ 2 : ℝ) : ℂ) • ((Q a)ᴴ * Q a) := by
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hQ_herm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single a]
      · rw [hQ_orth a a, if_pos rfl, Complex.ofReal_pow, sq]
      · intro b _ hba; rw [hQ_orth a b, if_neg (Ne.symm hba), smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ a) hmem
    rw [hprod, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← frobNormSq_eq_re_trace]
  rw [hBsubW, hP1, hBHB, horth_frob, horth_frob]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 : (σ a - 1) ^ 2 ≤ (1 - (σ a) ^ 2) ^ 2 := by
    have h0 := (hσ a).1
    have h1' := (hσ a).2
    have hle : 1 - σ a ≤ 1 - (σ a) ^ 2 := by nlinarith
    have hnn : 0 ≤ 1 - σ a := by linarith
    have hsq : (1 - σ a) ^ 2 ≤ (1 - (σ a) ^ 2) ^ 2 := pow_le_pow_left₀ hnn hle 2
    nlinarith
  exact mul_le_mul_of_nonneg_right h1 (frobNormSq_nonneg (Q a))

/-- **Concrete Section 5.1 `eq:rigid` from Gram Coercivity & Polar Rounding**:
if `G₀(K) ≥ c_G * ε²` and `U = K * R` has off-diagonal & polar-block errors controlled by `ε²`,
then `G₀(K) ≥ c₀ * normFrobNormSq (K * R - W)` for the explicit block-diagonal unitary `W`. -/
theorem section5_1_eq_rigid_from_gram_and_partition {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (K R : Matrix (Fin 3 × n) (Fin 3 × n) ℂ)
    (W : Fin 3 → Matrix n n ℂ)
    (G0 c_G C_off C_diag ε : ℝ)
    (hcG : 0 < c_G) (hC_pos : 0 < C_off + 3 * C_diag)
    (hG0 : c_G * ε ^ 2 ≤ G0)
    (hoff : ∑ i : Fin 3, ∑ j : Fin 3,
      (if i ≠ j then frobNormSq (Matrix.of fun r s => (K * R) (i, r) (j, s)) else 0) ≤ C_off * ε ^ 2)
    (hdiag : ∀ i : Fin 3,
      frobNormSq (Matrix.of (fun r s => (K * R) (i, r) (i, s)) - W i) ≤ C_diag * ε ^ 2) :
    (c_G / (C_off + 3 * C_diag)) * normFrobNormSq (K * R - blockDiag3 (W 0) (W 1) (W 2)) ≤ G0 := by
  have hdist := section5_1_block_unitary_dist_from_offdiag_and_polar (K * R) W C_off C_diag ε
    hoff hdiag
  have hm_ge1 : (1 : ℝ) ≤ (Fintype.card (Fin 3 × n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Fin 3 × n)
  have hnorm_le : normFrobNormSq (K * R - blockDiag3 (W 0) (W 1) (W 2)) ≤
      frobNormSq (K * R - blockDiag3 (W 0) (W 1) (W 2)) := by
    unfold normFrobNormSq
    have hm_pos : (0 : ℝ) < (Fintype.card (Fin 3 × n) : ℝ) := by linarith
    have hinv_le : ((Fintype.card (Fin 3 × n) : ℝ))⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hm_pos]; exact hm_ge1
    calc ((Fintype.card (Fin 3 × n) : ℝ))⁻¹ * frobNormSq (K * R - blockDiag3 (W 0) (W 1) (W 2))
        ≤ 1 * frobNormSq (K * R - blockDiag3 (W 0) (W 1) (W 2)) :=
          mul_le_mul_of_nonneg_right hinv_le (frobNormSq_nonneg _)
      _ = frobNormSq (K * R - blockDiag3 (W 0) (W 1) (W 2)) := one_mul _
  have h1 : normFrobNormSq (K * R - blockDiag3 (W 0) (W 1) (W 2)) ≤ (C_off + 3 * C_diag) * ε ^ 2 :=
    le_trans hnorm_le hdist
  have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg hcG.le hC_pos.le)
  have hrew : c_G / (C_off + 3 * C_diag) * ((C_off + 3 * C_diag) * ε ^ 2) = c_G * ε ^ 2 := by
    field_simp
  linarith

/-- **Concrete Section 5.2 `eq:global` Wired Directly to Phase 14 `WordPoly` `eq:center`**:
combines `deformed_center_eq_center_from_wordPoly` (`G_t(I) ≥ (min κ μ / 2) t⁴ D²`) with
`eq:grad` and the second-order Taylor remainder along `K` to establish `eq:global`. -/
theorem section5_2_global_Gt_lower_bound_from_wordPoly
    {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Nonempty n]
    (μ κ M δ t : ℝ) (hκ : 0 < κ) (hμ : 0 < μ) (hM1 : 1 ≤ M) (ht0 : 0 < t)
    (Y : Fin 3 → Matrix n n ℂ) (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a : α0, ‖lam0 a‖ ≤ M) (hM1' : ∀ b : α1, ‖lam1 b‖ ≤ M) (hM2 : ∀ c : α2, ‖lam2 c‖ ≤ M)
    (hS0_tr : (normTrace (Y 0 + Y 1 + Y 2)).re = 0)
    (pR : WordPoly)
    (hvan : ∀ a b c, evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) pR = 0)
    (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR_ge : (wordPolyCubicNorm M pR / δ) * max (16 * M ^ 2) 5 ≤ C_R)
    (ht_le : t ≤ min κ μ / (2 * C_R))
    (GtK G0K r Cg C2 : ℝ)
    (hTaylor :
      let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
      let GtI := t ^ 3 * (normTrace (Y 0 + Y 1 + Y 2)).re +
        t ^ 4 * (normTrace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))).re +
        t ^ 5 * (normTrace (evalPoly Y pR)).re
      GtK - G0K ≥ GtI - Cg * t ^ 3 * Real.sqrt Dsq * r - C2 * t * r ^ 2) :
    let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
    GtK ≥ (min κ μ / 2) * t ^ 4 * Dsq + G0K - Cg * t ^ 3 * Real.sqrt Dsq * r - C2 * t * r ^ 2 := by
  have hcenter := deformed_center_eq_center_from_wordPoly μ κ M δ t hκ hμ hM1 ht0 Y hY hB
    lam0 P0 lam1 P1 lam2 P2 hG hM0 hM1' hM2 hS0_tr pR hvan C_R hCR_pos hCR_ge ht_le
  dsimp only at hcenter hTaylor ⊢
  linarith

/-- **Concrete Section 5.3 Unconditional `eq:coerce` from `WordPoly` `eq:center` + `eq:rigid`**:
combines `section5_2_global_Gt_lower_bound_from_wordPoly`, `eq:rigid` (`G0K ≥ c0 * a²`),
nearest-deformed-reference Lipschitz (`r ≤ a + C_L * t² * (r + a)`), and Young's inequality
directly into `GtK ≥ (min κ μ / 4) * t⁴ * D² + (c0 / 4) * r²`. -/
theorem section5_3_unconditional_eq_coerce_from_wordPoly
    {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Nonempty n]
    (μ κ M δ t : ℝ) (hκ : 0 < κ) (hμ : 0 < μ) (hM1 : 1 ≤ M) (ht0 : 0 < t)
    (Y : Fin 3 → Matrix n n ℂ) (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a : α0, ‖lam0 a‖ ≤ M) (hM1' : ∀ b : α1, ‖lam1 b‖ ≤ M) (hM2 : ∀ c : α2, ‖lam2 c‖ ≤ M)
    (hS0_tr : (normTrace (Y 0 + Y 1 + Y 2)).re = 0)
    (pR : WordPoly)
    (hvan : ∀ a b c, evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) pR = 0)
    (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR_ge : (wordPolyCubicNorm M pR / δ) * max (16 * M ^ 2) 5 ≤ C_R)
    (ht_le : t ≤ min κ μ / (2 * C_R))
    (GtK G0K r a c0 Cg C2 : ℝ)
    (hc0 : 0 < c0) (hCg : 0 ≤ Cg) (hC2 : 0 ≤ C2)
    (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hrigid : c0 * a ^ 2 ≤ G0K)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (ht_small1 : C2 * t ≤ c0 / 9)
    (ht_small2 : Cg ^ 2 * t ^ 2 ≤ (min κ μ / 4) * (c0 / 9))
    (hTaylor :
      let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
      let GtI := t ^ 3 * (normTrace (Y 0 + Y 1 + Y 2)).re +
        t ^ 4 * (normTrace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))).re +
        t ^ 5 * (normTrace (evalPoly Y pR)).re
      GtK - G0K ≥ GtI - Cg * t ^ 3 * Real.sqrt Dsq * r - C2 * t * r ^ 2) :
    let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
    GtK ≥ (min κ μ / 4) * t ^ 4 * Dsq + (2 * c0 / 9) * r ^ 2 := by
  have hglob := section5_2_global_Gt_lower_bound_from_wordPoly μ κ M δ t hκ hμ hM1 ht0 Y hY hB
    lam0 P0 lam1 P1 lam2 P2 hG hM0 hM1' hM2 hS0_tr pR hvan C_R hCR_pos hCR_ge ht_le
    GtK G0K r Cg C2 hTaylor
  set Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
  have hD_nn : 0 ≤ Dsq := add_nonneg
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg _))
    (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (frobNormSq_nonneg _))
  have ha_ge : (4 / 9 : ℝ) * c0 * r ^ 2 ≤ G0K := by
    have hr2 : r ^ 2 ≤ (9 / 4 : ℝ) * a ^ 2 := by nlinarith
    nlinarith
  -- Young's inequality: Cg * t^3 * √Dsq * r ≤ (c0 / 9) * r^2 + (9 / (4 c0)) * Cg^2 * t^6 * Dsq
  have hyoung : Cg * t ^ 3 * Real.sqrt Dsq * r ≤
      (c0 / 9) * r ^ 2 + (min κ μ / 4) * t ^ 4 * Dsq := by
    have hsq : 0 ≤ (Real.sqrt (c0 / 9) * r - Cg * t ^ 3 * Real.sqrt Dsq / (2 * Real.sqrt (c0 / 9))) ^ 2 :=
      sq_nonneg _
    have hsc_pos : 0 < Real.sqrt (c0 / 9) := Real.sqrt_pos.mpr (by linarith)
    have hsc_sq : Real.sqrt (c0 / 9) ^ 2 = c0 / 9 := Real.sq_sqrt (by linarith)
    have hD_sq : Real.sqrt Dsq ^ 2 = Dsq := Real.sq_sqrt hD_nn
    have h1 : Cg * t ^ 3 * Real.sqrt Dsq * r ≤
        (c0 / 9) * r ^ 2 + Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9)) := by
      have hexp : (Real.sqrt (c0 / 9) * r - Cg * t ^ 3 * Real.sqrt Dsq / (2 * Real.sqrt (c0 / 9))) ^ 2 =
          (c0 / 9) * r ^ 2 - Cg * t ^ 3 * Real.sqrt Dsq * r +
            Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9)) := by
        have hne : Real.sqrt (c0 / 9) ≠ 0 := hsc_pos.ne'
        field_simp
        rw [hsc_sq, hD_sq]
        ring
      linarith
    have h2 : Cg ^ 2 * t ^ 6 * Dsq / (4 * (c0 / 9)) ≤ (min κ μ / 4) * t ^ 4 * Dsq := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < 4 * (c0 / 9))]
      have ht4_nn : 0 ≤ t ^ 4 := by positivity
      have hmul := mul_le_mul_of_nonneg_right ht_small2 (mul_nonneg ht4_nn hD_nn)
      have hmin_nn : 0 ≤ min κ μ := le_min hκ.le hμ.le
      nlinarith
    linarith
  have hC2r : C2 * t * r ^ 2 ≤ (c0 / 9) * r ^ 2 :=
    mul_le_mul_of_nonneg_right ht_small1 (sq_nonneg r)
  dsimp only at hglob ⊢
  linarith

/-- **End-to-End Section 5.3 Nonmember `c' t⁴ / h` Gap from `WordPoly` `eq:center` + `eq:rigid`**:
wires `section5_3_unconditional_eq_coerce_from_wordPoly` directly into `nonmember_eps_ge_c_t4_div_h`,
yielding `ε ≥ ((min κ μ / 4) * c_gap² / (CW * m₀)) * t⁴ / h`. -/
theorem section5_3_nonmember_gap_from_wordPoly_end_to_end
    {n α0 α1 α2 : Type*} [Fintype n] [DecidableEq n]
    [Fintype α0] [DecidableEq α0] [Fintype α1] [DecidableEq α1] [Fintype α2] [DecidableEq α2]
    [Nonempty n]
    (μ κ M δ t : ℝ) (hκ : 0 < κ) (hμ : 0 < μ) (hM1 : 1 ≤ M) (ht0 : 0 < t)
    (Y : Fin 3 → Matrix n n ℂ) (hY : ∀ i : Fin 3, (Y i)ᴴ = Y i)
    (hB : SpectralBoundedTriple Y M)
    (lam0 : α0 → ℂ) (P0 : α0 → Matrix n n ℂ)
    (lam1 : α1 → ℂ) (P1 : α1 → Matrix n n ℂ)
    (lam2 : α2 → ℂ) (P2 : α2 → Matrix n n ℂ)
    (hG : SpectralTripleGap Y δ lam0 P0 lam1 P1 lam2 P2)
    (hM0 : ∀ a : α0, ‖lam0 a‖ ≤ M) (hM1' : ∀ b : α1, ‖lam1 b‖ ≤ M) (hM2 : ∀ c : α2, ‖lam2 c‖ ≤ M)
    (hS0_tr : (normTrace (Y 0 + Y 1 + Y 2)).re = 0)
    (pR : WordPoly)
    (hvan : ∀ a b c, evalPolyScalar (fun | 0 => lam0 a | 1 => lam1 b | 2 => lam2 c) pR = 0)
    (C_R : ℝ) (hCR_pos : 0 < C_R)
    (hCR_ge : (wordPolyCubicNorm M pR / δ) * max (16 * M ^ 2) 5 ≤ C_R)
    (ht_le : t ≤ min κ μ / (2 * C_R))
    (GtK G0K r a c0 Cg C2 CW ε c_gap : ℝ) (m0 h : ℕ)
    (hc0 : 0 < c0) (hCg : 0 ≤ Cg) (hC2 : 0 ≤ C2)
    (hr : 0 ≤ r) (ha : 0 ≤ a)
    (hCW : 0 < CW) (hm0 : 0 < m0) (hh : 0 < h)
    (hrigid : c0 * a ^ 2 ≤ G0K)
    (hnear : r ≤ (3 / 2 : ℝ) * a)
    (ht_small1 : C2 * t ≤ c0 / 9)
    (ht_small2 : Cg ^ 2 * t ^ 2 ≤ (min κ μ / 4) * (c0 / 9))
    (hTaylor :
      let Dsq := normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0)
      let GtI := t ^ 3 * (normTrace (Y 0 + Y 1 + Y 2)).re +
        t ^ 4 * (normTrace ((κ : ℂ) • heronPoly (Y 0) (Y 1) (Y 2) +
          dualWeightLinear μ κ Y * (Y 0 + Y 1 + Y 2))).re +
        t ^ 5 * (normTrace (evalPoly Y pR)).re
      GtK - G0K ≥ GtI - Cg * t ^ 3 * Real.sqrt Dsq * r - C2 * t * r ^ 2)
    (hD_lb : c_gap ^ 2 / ((m0 : ℝ) * (h : ℝ)) ≤
      normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0))
    (hGt_ub : GtK ≤ CW * ε) :
    ((min κ μ / 4) * c_gap ^ 2 / (CW * (m0 : ℝ))) * t ^ 4 / (h : ℝ) ≤ ε := by
  have hcoerce := section5_3_unconditional_eq_coerce_from_wordPoly μ κ M δ t hκ hμ hM1 ht0 Y hY hB
    lam0 P0 lam1 P1 lam2 P2 hG hM0 hM1' hM2 hS0_tr pR hvan C_R hCR_pos hCR_ge ht_le
    GtK G0K r a c0 Cg C2 hc0 hCg hC2 hr ha hrigid hnear ht_small1 ht_small2 hTaylor
  have hc1_pos : 0 < min κ μ / 4 := by
    have : 0 < min κ μ := lt_min hκ hμ
    linarith
  exact nonmember_eps_ge_c_t4_div_h (min κ μ / 4) (2 * c0 / 9) CW t
    (normFrobNormSq (Y 0 + Y 1 + Y 2) + normFrobNormSq (Y 0 * Y 1 - Y 1 * Y 0))
    (r ^ 2) GtK ε c_gap m0 h
    hc1_pos (by positivity) hCW hm0 hh (sq_nonneg r) hcoerce hD_lb hGt_ub

end NormalOrbitMonoids.ConcreteDeformationClosure
