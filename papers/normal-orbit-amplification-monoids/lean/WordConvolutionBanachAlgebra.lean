import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic
import TraceEstimatesAndPinching
import AnalyticBoundsAndRigidity
import FreeWordBanachAlgebra
import BanachContractionAndGlobalDeformation

namespace NormalOrbitMonoids.WordConvolution

open Matrix NormalOrbitMonoids.TraceEstimates NormalOrbitMonoids.AnalyticBounds
  NormalOrbitMonoids.FreeWordAlgebra NormalOrbitMonoids.BanachGlobal

/-!
## Part 1: Complete Normed Free-Word Convolution `*-`Algebra (`ℓ¹_R`, Sections 2 & 3.2)

We upgrade the weighted free-word Banach space `ℓ¹_R` from `BanachContractionAndGlobalDeformation`
to a complete normed unital convolution `*-`algebra with unit `wordOne`, associative convolution
`wordConv`, anti-multiplicative adjoint `adjointSeries`, submultiplicative norm
`‖f * g‖_R ≤ ‖f‖_R ‖g‖_R`, completeness (`wordSeries_complete`), and bilinear Lipschitz stability.
-/

/-- The multiplicative unit `1` in the free-word convolution algebra `ℓ¹_R`:
`1` on the empty word `[]` and `0` elsewhere. -/
def wordOne : Word3 → ℂ :=
  fun w => if w = [] then 1 else 0

/-- Cauchy convolution product on free-word series:
`(f * g)_w = ∑_{i=0}^{|w|} f(w.take i) · g(w.drop i)`. -/
def wordConv (f g : Word3 → ℂ) : Word3 → ℂ :=
  fun w => ∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i)

private lemma list_drop_take {α : Type*} :
    ∀ (l : List α) (i j : ℕ), (l.take i).drop j = (l.drop j).take (i - j)
  | [], _, _ => by simp
  | _ :: _, 0, _ => by simp
  | _ :: _, _ + 1, 0 => by simp
  | _ :: l, i + 1, j + 1 => by
      simpa [Nat.succ_sub_succ_eq_sub] using list_drop_take l i j

private lemma list_reverse_take_sub {α : Type*} (w : List α) (i : ℕ) :
    w.reverse.take (w.length - i) = (w.drop i).reverse := by
  have hsplit : w.reverse = (w.drop i).reverse ++ (w.take i).reverse := by
    conv_lhs => rw [← List.take_append_drop i w]
    exact List.reverse_append
  rw [hsplit]
  have hlen : (w.drop i).reverse.length = w.length - i := by
    simp [List.length_drop]
  rw [← hlen, List.take_left]

private lemma list_reverse_drop_sub {α : Type*} (w : List α) (i : ℕ) :
    w.reverse.drop (w.length - i) = (w.take i).reverse := by
  have hsplit : w.reverse = (w.drop i).reverse ++ (w.take i).reverse := by
    conv_lhs => rw [← List.take_append_drop i w]
    exact List.reverse_append
  rw [hsplit]
  have hlen : (w.drop i).reverse.length = w.length - i := by
    simp [List.length_drop]
  rw [← hlen, List.drop_left]

/-- The unit element `wordOne` belongs to `ℓ¹_R` for any weight `R`. -/
theorem wordOne_isWordSeries (R : ℝ) : IsWordSeries R wordOne := by
  refine summable_of_ne_finset_zero (s := {([] : Word3)}) fun w hw => ?_
  have hne : w ≠ [] := by simpa using hw
  simp [wordTermWeight, wordOne, hne]

/-- The `ℓ¹_R` norm of the multiplicative unit `wordOne` is `1`. -/
theorem wordSeriesNorm_one (R : ℝ) : wordSeriesNorm R wordOne = 1 := by
  unfold wordSeriesNorm
  rw [tsum_eq_single ([] : Word3)]
  · simp [wordTermWeight, wordOne]
  · intro w hw
    simp [wordTermWeight, wordOne, hw]

/-- Left unit law for free-word convolution: `1 * f = f`. -/
theorem wordConv_one_left (f : Word3 → ℂ) (w : Word3) :
    wordConv wordOne f w = f w := by
  unfold wordConv
  rw [Finset.sum_eq_single 0]
  · simp [wordOne]
  · intro i hi hne
    have htake : w.take i ≠ [] := by
      intro h0
      have hlen : (w.take i).length = 0 := by rw [h0]; rfl
      rw [List.length_take] at hlen
      have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [Nat.min_eq_left hi_le] at hlen
      exact hne hlen
    simp [wordOne, htake]
  · intro h0
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ w.length)) h0

/-- Right unit law for free-word convolution: `f * 1 = f`. -/
theorem wordConv_one_right (f : Word3 → ℂ) (w : Word3) :
    wordConv f wordOne w = f w := by
  unfold wordConv
  rw [Finset.sum_eq_single w.length]
  · simp [wordOne]
  · intro i hi hne
    have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hdrop : w.drop i ≠ [] := by
      intro h0
      have hlen : (w.drop i).length = 0 := by rw [h0]; rfl
      rw [List.length_drop] at hlen
      exact hne (Nat.le_antisymm hi_le (Nat.sub_eq_zero_iff_le.mp hlen))
    simp [wordOne, hdrop]
  · intro hw
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self w.length)) hw

/-- Associativity of free-word convolution: `(f * g) * h = f * (g * h)`. -/
theorem wordConv_assoc (f g h : Word3 → ℂ) (w : Word3) :
    wordConv (wordConv f g) h w = wordConv f (wordConv g h) w := by
  unfold wordConv
  have hlhs :
      ∑ i ∈ Finset.range (w.length + 1),
        (∑ j ∈ Finset.range ((w.take i).length + 1),
          f ((w.take i).take j) * g ((w.take i).drop j)) * h (w.drop i) =
      ∑ p ∈ (Finset.range (w.length + 1)).sigma (fun i => Finset.range (i + 1)),
        f (w.take p.2) * g ((w.take p.1).drop p.2) * h (w.drop p.1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hlen : (w.take i).length = i := by
      rw [List.length_take, Nat.min_eq_left hi_le]
    rw [hlen, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [List.take_take, Nat.min_eq_left hj_le]
  have hrhs :
      ∑ j ∈ Finset.range (w.length + 1),
        f (w.take j) * (∑ k ∈ Finset.range ((w.drop j).length + 1),
          g ((w.drop j).take k) * h ((w.drop j).drop k)) =
      ∑ q ∈ (Finset.range (w.length + 1)).sigma (fun j => Finset.range (w.length - j + 1)),
        f (w.take q.1) * (g ((w.drop q.1).take q.2) * h ((w.drop q.1).drop q.2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.length_drop, Finset.mul_sum]
  rw [hlhs, hrhs]
  refine Finset.sum_nbij (fun p => (⟨p.2, p.1 - p.2⟩ : Sigma fun _ => ℕ)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p₁ hp₁ p₂ hp₂ hEq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂
    dsimp only at hEq
    cases p₁ with
    | mk i₁ j₁ =>
      cases p₂ with
      | mk i₂ j₂ =>
        dsimp only at hp₁ hp₂ hEq
        have h1 : j₁ = j₂ := congrArg Sigma.fst hEq
        have h2 : i₁ - j₁ = i₂ - j₂ := by
          have := congrArg Sigma.snd hEq
          simpa using this
        have hi : i₁ = i₂ := by omega
        subst h1
        subst hi
        rfl
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨q.1 + q.2, q.1⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
      omega
    · cases q with
      | mk j k =>
        have hk : j + k - j = k := by omega
        change (⟨j, j + k - j⟩ : Sigma fun _ => ℕ) = ⟨j, k⟩
        rw [hk]
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hji : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
    rw [list_drop_take, List.drop_drop, Nat.add_sub_cancel' hji, mul_assoc]

/-- Anti-multiplicativity of the adjoint involution under free-word convolution:
`(f * g)* = g* * f*`. -/
theorem wordConv_adjoint (f g : Word3 → ℂ) (w : Word3) :
    adjointSeries (wordConv f g) w = wordConv (adjointSeries g) (adjointSeries f) w := by
  unfold adjointSeries wordConv
  rw [List.length_reverse, star_sum]
  refine Finset.sum_nbij (fun i => w.length - i) ?_ ?_ ?_ ?_
  · intro i hi
    have hi' : i < w.length + 1 := Finset.mem_range.mp hi
    exact Finset.mem_range.mpr (by omega)
  · intro i₁ hi₁ i₂ hi₂ hEq
    have h1 : i₁ < w.length + 1 := Finset.mem_range.mp hi₁
    have h2 : i₂ < w.length + 1 := Finset.mem_range.mp hi₂
    dsimp only at hEq
    omega
  · intro j hj
    have hj' : j < w.length + 1 := Finset.mem_range.mp hj
    refine ⟨w.length - j, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only
    omega
  · intro i hi
    dsimp only
    have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [star_mul, ← list_reverse_drop_sub w (w.length - i),
      ← list_reverse_take_sub w (w.length - i), Nat.sub_sub_self hi_le]

private lemma wordConv_finset_sum_le {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) (s : Finset Word3) :
    ∑ w ∈ s, wordTermWeight R (wordConv f g) w ≤
      wordSeriesNorm R f * wordSeriesNorm R g := by
  have hstep1 :
      ∑ w ∈ s, wordTermWeight R (wordConv f g) w ≤
        ∑ w ∈ s, ∑ i ∈ Finset.range (w.length + 1),
          wordTermWeight R f (w.take i) * wordTermWeight R g (w.drop i) := by
    refine Finset.sum_le_sum fun w _ => ?_
    unfold wordTermWeight wordConv
    have hpow_nonneg : 0 ≤ R ^ w.length := pow_nonneg hR _
    calc
      ‖∑ i ∈ Finset.range (w.length + 1), f (w.take i) * g (w.drop i)‖ * R ^ w.length
          ≤ (∑ i ∈ Finset.range (w.length + 1), ‖f (w.take i) * g (w.drop i)‖) * R ^ w.length :=
            mul_le_mul_of_nonneg_right (norm_sum_le _ _) hpow_nonneg
      _ = ∑ i ∈ Finset.range (w.length + 1),
            ‖f (w.take i)‖ * R ^ (w.take i).length * (‖g (w.drop i)‖ * R ^ (w.drop i).length) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i hi => ?_
            have hi_le : i ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hlen : (w.take i).length + (w.drop i).length = w.length := by
              rw [List.length_take, List.length_drop, Nat.min_eq_left hi_le,
                Nat.add_sub_cancel' hi_le]
            rw [norm_mul, ← hlen, pow_add]
            ring
  set F : Finset Word3 :=
    s.biUnion fun w => (Finset.range (w.length + 1)).image (fun i => w.take i)
  set G : Finset Word3 :=
    s.biUnion fun w => (Finset.range (w.length + 1)).image (fun i => w.drop i)
  set S : Finset (Sigma fun _ : Word3 => ℕ) := s.sigma fun w => Finset.range (w.length + 1)
  have hstep2 :
      ∑ w ∈ s, ∑ i ∈ Finset.range (w.length + 1),
        wordTermWeight R f (w.take i) * wordTermWeight R g (w.drop i) ≤
      (∑ u ∈ F, wordTermWeight R f u) * (∑ v ∈ G, wordTermWeight R g v) := by
    let φ : (Sigma fun _ : Word3 => ℕ) → Word3 × Word3 := fun p => (p.1.take p.2, p.1.drop p.2)
    have hsig :
        ∑ w ∈ s, ∑ i ∈ Finset.range (w.length + 1),
          wordTermWeight R f (w.take i) * wordTermWeight R g (w.drop i) =
        ∑ p ∈ S, wordTermWeight R f (φ p).1 * wordTermWeight R g (φ p).2 := by
      simpa [S, φ] using
        (Finset.sum_sigma s (fun w => Finset.range (w.length + 1))
          (fun p => wordTermWeight R f (p.1.take p.2) * wordTermWeight R g (p.1.drop p.2))).symm
    rw [hsig, Finset.sum_mul_sum, ← Finset.sum_product']
    have hinj : Set.InjOn φ S := by
      intro p₁ hp₁ p₂ hp₂ hEq
      have hp₁' : p₁.1 ∈ s ∧ p₁.2 < p₁.1.length + 1 := by simpa [S] using hp₁
      have hp₂' : p₂.1 ∈ s ∧ p₂.2 < p₂.1.length + 1 := by simpa [S] using hp₂
      have h1 : p₁.1.take p₁.2 = p₂.1.take p₂.2 := congrArg Prod.fst hEq
      have h2 : p₁.1.drop p₁.2 = p₂.1.drop p₂.2 := congrArg Prod.snd hEq
      have hw : p₁.1 = p₂.1 := by
        rw [← List.take_append_drop p₁.2 p₁.1, ← List.take_append_drop p₂.2 p₂.1, h1, h2]
      have hi : p₁.2 = p₂.2 := by
        have hl1 : (p₁.1.take p₁.2).length = p₁.2 := by
          rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp hp₁'.2)]
        have hl2 : (p₂.1.take p₂.2).length = p₂.2 := by
          rw [List.length_take, Nat.min_eq_left (Nat.lt_succ_iff.mp hp₂'.2)]
        rw [← hl1, h1, hl2]
      cases p₁; cases p₂
      subst hw
      subst hi
      rfl
    have hsub : S.image φ ⊆ F ×ˢ G := by
      intro q hq
      rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
      have hp' : p.1 ∈ s ∧ p.2 ∈ Finset.range (p.1.length + 1) := by simpa [S] using hp
      refine Finset.mem_product.mpr ⟨?_, ?_⟩
      · exact Finset.mem_biUnion.mpr ⟨p.1, hp'.1, Finset.mem_image.mpr ⟨p.2, hp'.2, rfl⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨p.1, hp'.1, Finset.mem_image.mpr ⟨p.2, hp'.2, rfl⟩⟩
    calc
      ∑ p ∈ S, wordTermWeight R f (φ p).1 * wordTermWeight R g (φ p).2
          = ∑ q ∈ S.image φ, wordTermWeight R f q.1 * wordTermWeight R g q.2 := by
            rw [Finset.sum_image hinj]
      _ ≤ ∑ q ∈ F ×ˢ G, wordTermWeight R f q.1 * wordTermWeight R g q.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
              mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
                (mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
  have hF : ∑ u ∈ F, wordTermWeight R f u ≤ wordSeriesNorm R f :=
    hf.sum_le_tsum F fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)
  have hG : ∑ v ∈ G, wordTermWeight R g v ≤ wordSeriesNorm R g :=
    hg.sum_le_tsum G fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)
  have hF_nonneg : 0 ≤ ∑ u ∈ F, wordTermWeight R f u :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)
  exact le_trans hstep1 (le_trans hstep2
    (mul_le_mul hF hG (Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
      (le_trans hF_nonneg hF)))

/-- Closure of `ℓ¹_R` under free-word convolution. -/
theorem wordConv_isWordSeries {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    IsWordSeries R (wordConv f g) :=
  summable_of_sum_le
    (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _))
    (fun s => wordConv_finset_sum_le hR hf hg s)

/-- Submultiplicativity of the `ℓ¹_R` Banach algebra norm: `‖f * g‖_R ≤ ‖f‖_R ‖g‖_R`. -/
theorem wordSeriesNorm_conv_le {R : ℝ} (hR : 0 ≤ R) {f g : Word3 → ℂ}
    (hf : IsWordSeries R f) (hg : IsWordSeries R g) :
    wordSeriesNorm R (wordConv f g) ≤ wordSeriesNorm R f * wordSeriesNorm R g :=
  (wordConv_isWordSeries hR hf hg).tsum_le_of_sum_le (fun s => wordConv_finset_sum_le hR hf hg s)

/-- Coefficient domination by the `ℓ¹_R` norm: `‖f w‖ · R^{|w|} ≤ ‖f‖_R`. -/
theorem wordSeries_coeff_le {R : ℝ} (hR : 0 ≤ R) {f : Word3 → ℂ}
    (hf : IsWordSeries R f) (w : Word3) :
    ‖f w‖ * R ^ w.length ≤ wordSeriesNorm R f :=
  hf.le_tsum w fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR _)

/-- Positive definiteness of the `ℓ¹_R` norm for `R > 0`: `‖f‖_R = 0 ↔ f = 0`. -/
theorem wordSeriesNorm_eq_zero_iff {R : ℝ} (hR : 0 < R) {f : Word3 → ℂ}
    (hf : IsWordSeries R f) :
    wordSeriesNorm R f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    funext w
    have hle : ‖f w‖ * R ^ w.length ≤ 0 := by
      simpa [h0] using wordSeries_coeff_le hR.le hf w
    have hge : 0 ≤ ‖f w‖ * R ^ w.length :=
      mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
    have heq : ‖f w‖ * R ^ w.length = 0 := le_antisymm hle hge
    have hpow : R ^ w.length ≠ 0 := (pow_pos hR w.length).ne'
    have hnorm : ‖f w‖ = 0 := (mul_eq_zero.mp heq).resolve_right hpow
    exact norm_eq_zero.mp hnorm
  · intro hf0
    subst hf0
    simp [wordSeriesNorm, wordTermWeight]

private lemma tendsto_finset_sum_real {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {u : ι → ℕ → ℝ} {a : ι → ℝ}
    (hu : ∀ i ∈ s, Filter.Tendsto (u i) Filter.atTop (nhds (a i))) :
    Filter.Tendsto (fun n => ∑ i ∈ s, u i n) Filter.atTop (nhds (∑ i ∈ s, a i)) := by
  induction s using Finset.induction_on with
  | empty =>
      simp
  | insert i t hi ih =>
      have h1 := hu i (Finset.mem_insert_self i t)
      have h2 := ih fun j hj => hu j (Finset.mem_insert_of_mem hj)
      simpa [Finset.sum_insert hi] using h1.add h2

/-- Completeness of the weighted free-word Banach `*-`algebra `ℓ¹_R` for `R > 0`:
every `ℓ¹_R`-Cauchy sequence converges in `ℓ¹_R` to a unique limit in `ℓ¹_R`. -/
theorem wordSeries_complete {R : ℝ} (hR : 0 < R) (f : ℕ → Word3 → ℂ)
    (hf : ∀ n, IsWordSeries R (f n))
    (hcauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      wordSeriesNorm R (fun w => f m w - f n w) < ε) :
    ∃ g : Word3 → ℂ, IsWordSeries R g ∧
      ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, wordSeriesNorm R (fun w => f n w - g w) ≤ ε := by
  have hcw : ∀ w : Word3, CauchySeq (fun n => f n w) := by
    intro w
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpow : 0 < R ^ w.length := pow_pos hR w.length
    rcases hcauchy (ε * R ^ w.length) (mul_pos hε hpow) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    have hdiff_summ : IsWordSeries R (fun u => f m u - f n u) := by
      have hneg : IsWordSeries R (fun u => (-1 : ℂ) * f n u) :=
        wordSeries_summable_smul (-1 : ℂ) (hf n)
      simpa [sub_eq_add_neg] using wordSeries_summable_add hR.le (hf m) hneg
    have hcoeff := wordSeries_coeff_le hR.le hdiff_summ w
    have hlt : ‖f m w - f n w‖ * R ^ w.length < ε * R ^ w.length :=
      lt_of_le_of_lt hcoeff (hN m hm n hn)
    rw [dist_eq_norm]
    exact lt_of_mul_lt_mul_right hlt hpow.le
  have hlim_ex : ∀ w : Word3, ∃ z : ℂ, Filter.Tendsto (fun n => f n w) Filter.atTop (nhds z) :=
    fun w => CompleteSpace.complete (hcw w)
  let g : Word3 → ℂ := fun w => Classical.choose (hlim_ex w)
  have hg_tend : ∀ w : Word3, Filter.Tendsto (fun n => f n w) Filter.atTop (nhds (g w)) :=
    fun w => Classical.choose_spec (hlim_ex w)
  have hfin_bound :
      ∀ {ε : ℝ}, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ s : Finset Word3,
        ∑ w ∈ s, wordTermWeight R (fun u => f n u - g u) w ≤ ε := by
    intro ε hε
    rcases hcauchy ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn s => ?_⟩
    have hterm_tend : ∀ w ∈ s,
        Filter.Tendsto (fun m => wordTermWeight R (fun u => f n u - f m u) w)
          Filter.atTop (nhds (wordTermWeight R (fun u => f n u - g u) w)) := by
      intro w _
      unfold wordTermWeight
      exact ((tendsto_const_nhds.sub (hg_tend w)).norm).mul tendsto_const_nhds
    have hsum_tend := tendsto_finset_sum_real s hterm_tend
    refine le_of_tendsto hsum_tend (Filter.eventually_atTop.mpr ⟨N, fun m hm => ?_⟩)
    have hdiff_summ : IsWordSeries R (fun u => f n u - f m u) := by
      have hneg : IsWordSeries R (fun u => (-1 : ℂ) * f m u) :=
        wordSeries_summable_smul (-1 : ℂ) (hf m)
      simpa [sub_eq_add_neg] using wordSeries_summable_add hR.le (hf n) hneg
    have hle := hdiff_summ.sum_le_tsum s fun _ _ =>
      mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _)
    exact le_trans hle (hN n hn m hm).le
  rcases hfin_bound zero_lt_one with ⟨N₀, hN₀⟩
  have hdiffN₀ : IsWordSeries R (fun u => f N₀ u - g u) :=
    summable_of_sum_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _))
      (fun s => hN₀ N₀ le_rfl s)
  have hg_summ : IsWordSeries R g := by
    have hneg : IsWordSeries R (fun u => (-1 : ℂ) * (f N₀ u - g u)) :=
      wordSeries_summable_smul (-1 : ℂ) hdiffN₀
    have hadd := wordSeries_summable_add hR.le (hf N₀) hneg
    have heq : (fun u => f N₀ u + (-1 : ℂ) * (f N₀ u - g u)) = g := by
      funext u; ring
    rwa [heq] at hadd
  refine ⟨g, hg_summ, fun ε hε => ?_⟩
  rcases hfin_bound hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hdiff_n : IsWordSeries R (fun u => f n u - g u) :=
    summable_of_sum_le
      (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg hR.le _))
      (fun s => hN n hn s)
  exact hdiff_n.tsum_le_of_sum_le (fun s => hN n hn s)

/-- Bilinear Lipschitz stability of free-word convolution in `ℓ¹_R`:
`‖f₁ * g₁ - f₂ * g₂‖_R ≤ ‖f₁ - f₂‖_R ‖g₁‖_R + ‖f₂‖_R ‖g₁ - g₂‖_R`. -/
theorem wordConv_sub_norm_le {R : ℝ} (hR : 0 ≤ R) {f₁ f₂ g₁ g₂ : Word3 → ℂ}
    (hf₁ : IsWordSeries R f₁) (hf₂ : IsWordSeries R f₂)
    (hg₁ : IsWordSeries R g₁) (hg₂ : IsWordSeries R g₂) :
    wordSeriesNorm R (fun w => wordConv f₁ g₁ w - wordConv f₂ g₂ w) ≤
      wordSeriesNorm R (fun w => f₁ w - f₂ w) * wordSeriesNorm R g₁ +
        wordSeriesNorm R f₂ * wordSeriesNorm R (fun w => g₁ w - g₂ w) := by
  have hdf : IsWordSeries R (fun w => f₁ w - f₂ w) := by
    simpa [sub_eq_add_neg] using
      wordSeries_summable_add hR hf₁ (wordSeries_summable_smul (-1 : ℂ) hf₂)
  have hdg : IsWordSeries R (fun w => g₁ w - g₂ w) := by
    simpa [sub_eq_add_neg] using
      wordSeries_summable_add hR hg₁ (wordSeries_summable_smul (-1 : ℂ) hg₂)
  have hsplit :
      (fun w => wordConv f₁ g₁ w - wordConv f₂ g₂ w) =
        fun w => wordConv (fun u => f₁ u - f₂ u) g₁ w +
          wordConv f₂ (fun u => g₁ u - g₂ u) w := by
    funext w
    unfold wordConv
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hsplit]
  have hadd := wordSeriesNorm_add_le hR
    (wordConv_isWordSeries hR hdf hg₁) (wordConv_isWordSeries hR hf₂ hdg)
  have h1 := wordSeriesNorm_conv_le hR hdf hg₁
  have h2 := wordSeriesNorm_conv_le hR hf₂ hdg
  linarith

/-!
## Part 2: Concrete Matrix Frobenius Norm, Unitary Geodesic Derivatives & Second-Order Taylor Bound
-/

/-- Concrete Frobenius (Hilbert–Schmidt) norm `‖A‖_F = √(∑_{i,j} |A_{ij}|²)` on `Matrix n n ℂ`. -/
noncomputable def frobNorm {n : Type*} [Fintype n] (A : Matrix n n ℂ) : ℝ :=
  Real.sqrt (frobNormSq A)

private lemma frobNormSq_nonneg' {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ frobNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

private lemma frobNorm_nonneg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

private lemma frobNorm_sq {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNorm A ^ 2 = frobNormSq A :=
  Real.sq_sqrt (frobNormSq_nonneg' A)

private lemma complex_finset_cs {ι : Type*} (s : Finset ι) (f g : ι → ℂ) :
    Complex.normSq (∑ i ∈ s, star (f i) * g i) ≤
      (∑ i ∈ s, Complex.normSq (f i)) * (∑ i ∈ s, Complex.normSq (g i)) := by
  set A : ℝ := ∑ i ∈ s, Complex.normSq (f i)
  set B : ℝ := ∑ i ∈ s, Complex.normSq (g i)
  set C : ℂ := ∑ i ∈ s, star (f i) * g i
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (f i)
  rcases hA_nonneg.eq_or_lt with hA0 | hApos
  · have hf0 : ∀ i ∈ s, f i = 0 := by
      intro i hi
      exact Complex.normSq_eq_zero.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg (f j)).mp hA0.symm i hi)
    have hC0 : C = 0 := Finset.sum_eq_zero fun i hi => by rw [hf0 i hi, star_zero, zero_mul]
    rw [hC0, ← hA0]
    simp
  · have hsum_nonneg : 0 ≤ ∑ i ∈ s, Complex.normSq ((A : ℂ) * g i - C * f i) :=
      Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
    have hexp :
        ∑ i ∈ s, Complex.normSq ((A : ℂ) * g i - C * f i) =
          A * (A * B - Complex.normSq C) := by
      have hterm : ∀ i ∈ s,
          Complex.normSq ((A : ℂ) * g i - C * f i) =
            A ^ 2 * Complex.normSq (g i) - 2 * A * (star C * (star (f i) * g i)).re +
              Complex.normSq C * Complex.normSq (f i) := by
        intro i _
        simp [Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
      have hre :
          ∑ i ∈ s, (star C * (star (f i) * g i)).re = Complex.normSq C := by
        rw [← Complex.re_sum, ← Finset.mul_sum]
        change (star C * C).re = Complex.normSq C
        simp [Complex.mul_re, Complex.normSq_apply]
      rw [hre]
      change A ^ 2 * B - 2 * A * Complex.normSq C + Complex.normSq C * A =
        A * (A * B - Complex.normSq C)
      ring
    rw [hexp] at hsum_nonneg
    have hdiff : 0 ≤ A * B - Complex.normSq C := nonneg_of_mul_nonneg_right hsum_nonneg hApos
    linarith

private lemma frobNorm_add_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNorm (A + B) ≤ frobNorm A + frobNorm B := by
  have hcross_sq :
      (∑ i : n, ∑ j : n, (star (A i j) * B i j).re) ^ 2 ≤
        frobNormSq A * frobNormSq B := by
    let z : ℂ := ∑ p : n × n, star (A p.1 p.2) * B p.1 p.2
    have hz_re : z.re = ∑ i : n, ∑ j : n, (star (A i j) * B i j).re := by
      simp only [z, Complex.re_sum, Fintype.sum_prod_type]
    have hre_le : z.re ^ 2 ≤ Complex.normSq z := by
      rw [Complex.normSq_apply]
      nlinarith
    have hcs := complex_finset_cs (Finset.univ : Finset (n × n))
      (fun p => A p.1 p.2) (fun p => B p.1 p.2)
    have hA : ∑ p : n × n, Complex.normSq (A p.1 p.2) = frobNormSq A := by
      simp [frobNormSq, Fintype.sum_prod_type]
    have hB : ∑ p : n × n, Complex.normSq (B p.1 p.2) = frobNormSq B := by
      simp [frobNormSq, Fintype.sum_prod_type]
    rw [← hz_re]
    exact le_trans hre_le (by simpa [z, hA, hB] using hcs)
  have hcross :
      ∑ i : n, ∑ j : n, (star (A i j) * B i j).re ≤ frobNorm A * frobNorm B := by
    have hmul_sq : (frobNorm A * frobNorm B) ^ 2 = frobNormSq A * frobNormSq B := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]
    have hprod_nn : 0 ≤ frobNorm A * frobNorm B :=
      mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B)
    nlinarith [hcross_sq, hmul_sq, hprod_nn]
  have hexp :
      frobNormSq (A + B) =
        frobNormSq A + frobNormSq B + 2 * ∑ i : n, ∑ j : n, (star (A i j) * B i j).re := by
    unfold frobNormSq
    have hpt : ∀ i j : n,
        Complex.normSq ((A + B) i j) =
          Complex.normSq (A i j) + Complex.normSq (B i j) + 2 * (star (A i j) * B i j).re := by
      intro i j
      simp [Complex.normSq_apply, Complex.mul_re]
      ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq : frobNormSq (A + B) ≤ (frobNorm A + frobNorm B) ^ 2 := by
    rw [add_sq, frobNorm_sq, frobNorm_sq]
    linarith
  exact (Real.sqrt_le_iff).mpr ⟨add_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B), hsq⟩

private lemma frobNorm_neg {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNorm (-A) = frobNorm A := by
  unfold frobNorm frobNormSq
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.normSq_apply]

private lemma frobNorm_sub_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  rw [sub_eq_add_neg]
  simpa [frobNorm_neg] using frobNorm_add_le A (-B)

/-- Submultiplicativity of the concrete Frobenius norm: `‖A B‖_F ≤ ‖A‖_F ‖B‖_F`. -/
theorem frobNorm_mul_le {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    frobNorm (A * B) ≤ frobNorm A * frobNorm B := by
  have hsq : frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
    unfold frobNormSq
    calc
      ∑ i : n, ∑ j : n, Complex.normSq ((A * B) i j)
          ≤ ∑ i : n, ∑ j : n,
              (∑ k : n, Complex.normSq (A i k)) * (∑ k : n, Complex.normSq (B k j)) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            have hcs := complex_finset_cs (Finset.univ : Finset n)
              (fun k => star (A i k)) (fun k => B k j)
            simpa [Matrix.mul_apply] using hcs
      _ = (∑ i : n, ∑ k : n, Complex.normSq (A i k)) *
            (∑ j : n, ∑ k : n, Complex.normSq (B k j)) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ = (∑ i : n, ∑ k : n, Complex.normSq (A i k)) *
            (∑ k : n, ∑ j : n, Complex.normSq (B k j)) := by
            rw [Finset.sum_comm (f := fun j k => Complex.normSq (B k j))]
  unfold frobNorm
  rw [← Real.sqrt_mul (frobNormSq_nonneg' A)]
  exact Real.sqrt_le_sqrt hsq

/-- Hilbert–Schmidt trace pairing bound: `|Re Tr(A B)| ≤ ‖A‖_F ‖B‖_F`. -/
theorem abs_re_trace_mul_le_frobNorm {n : Type*} [Fintype n] (A B : Matrix n n ℂ) :
    |((A * B).trace).re| ≤ frobNorm A * frobNorm B := by
  have htr : (A * B).trace = ∑ p : n × n, star (star (A p.1 p.2)) * B p.2 p.1 := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  have hcs := complex_finset_cs (Finset.univ : Finset (n × n))
    (fun p => star (A p.1 p.2)) (fun p => B p.2 p.1)
  have hA : ∑ p : n × n, Complex.normSq (A p.1 p.2) = frobNormSq A := by
    simp [frobNormSq, Fintype.sum_prod_type]
  have hB : ∑ p : n × n, Complex.normSq (B p.2 p.1) = frobNormSq B := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    rfl
  have hnormSq : Complex.normSq ((A * B).trace) ≤ frobNormSq A * frobNormSq B := by
    rw [htr]
    simpa [hA, hB] using hcs
  have hre_sq : (((A * B).trace).re) ^ 2 ≤ (frobNorm A * frobNorm B) ^ 2 := by
    have h1 : (((A * B).trace).re) ^ 2 ≤ Complex.normSq ((A * B).trace) := by
      rw [Complex.normSq_apply]
      nlinarith
    rw [mul_pow, frobNorm_sq, frobNorm_sq]
    exact le_trans h1 hnormSq
  exact abs_le_of_sq_le_sq hre_sq (mul_nonneg (frobNorm_nonneg A) (frobNorm_nonneg B))

private lemma frobNormSq_eq_re_trace_conjTranspose_mul {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNormSq A = ((Aᴴ * A).trace).re := by
  unfold frobNormSq
  rw [Matrix.trace, Complex.re_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.mul_re, Complex.normSq_apply]

private lemma frobNormSq_conjTranspose {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    frobNormSq (Aᴴ) = frobNormSq A := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.conjTranspose_apply, Complex.normSq_apply]

private lemma frobNorm_unitary_conj {n : Type*} [Fintype n] [DecidableEq n]
    {U B : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    frobNorm (U * B * Uᴴ) = frobNorm B := by
  have hleft : ∀ M : Matrix n n ℂ, frobNormSq (U * M) = frobNormSq M := by
    intro M
    rw [frobNormSq_eq_re_trace_conjTranspose_mul, frobNormSq_eq_re_trace_conjTranspose_mul]
    have hmul : (U * M)ᴴ * (U * M) = Mᴴ * M := by
      rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U M, hU1, Matrix.one_mul]
    rw [hmul]
  have hsq : frobNormSq (U * B * Uᴴ) = frobNormSq B := by
    calc
      frobNormSq (U * B * Uᴴ) = frobNormSq ((U * B * Uᴴ)ᴴ) := (frobNormSq_conjTranspose _).symm
      _ = frobNormSq (U * (Bᴴ * Uᴴ)) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      _ = frobNormSq (Bᴴ * Uᴴ) := hleft _
      _ = frobNormSq ((Bᴴ * Uᴴ)ᴴ) := (frobNormSq_conjTranspose _).symm
      _ = frobNormSq (U * B) := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
              Matrix.conjTranspose_conjTranspose]
      _ = frobNormSq B := hleft B
  have _ := hU2
  unfold frobNorm
  rw [hsq]

private lemma hasDerivAt_matrix_mul_const_right {n : Type*} [Fintype n]
    {M M' : ℝ → Matrix n n ℂ} {s : ℝ} (C : Matrix n n ℂ)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' s i j) s) :
    ∀ i j, HasDerivAt (fun t => (M t * C) i j) ((M' s * C) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hM i k).mul_const (C k j)

private lemma hasDerivAt_matrix_const_left_mul {n : Type*} [Fintype n]
    {M M' : ℝ → Matrix n n ℂ} {s : ℝ} (C : Matrix n n ℂ)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' s i j) s) :
    ∀ i j, HasDerivAt (fun t => (C * M t) i j) ((C * M' s) i j) s := by
  intro i j
  simp only [Matrix.mul_apply]
  exact HasDerivAt.fun_sum fun k _ => (hM k j).const_mul (C i k)

private lemma hasDerivAt_matrix_conj_geodesic {n : Type*} [Fintype n]
    {K : ℝ → Matrix n n ℂ} {B Z : Matrix n n ℂ} {s : ℝ}
    (hZ : Zᴴ = -Z)
    (hK : ∀ i j, HasDerivAt (fun t => K t i j) ((Z * K s) i j) s) :
    ∀ i j, HasDerivAt (fun t => (K t * B * (K t)ᴴ) i j)
      ((Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) i j) s := by
  have hKB : ∀ i j, HasDerivAt (fun t => (K t * B) i j) ((Z * K s * B) i j) s := by
    intro i j
    simpa [Matrix.mul_assoc] using
      hasDerivAt_matrix_mul_const_right (M := K) (M' := fun t => Z * K t) B hK i j
  have hKh : ∀ i j, HasDerivAt (fun t => (K t)ᴴ i j) (-((K s)ᴴ * Z) i j) s := by
    intro i j
    have hconj : HasDerivAt (fun t => star (K t j i)) (star ((Z * K s) j i)) s := by
      have h0 := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt s (hK j i)
      exact h0
    have hval : star ((Z * K s) j i) = -((K s)ᴴ * Z) i j := by
      have h1 : star ((Z * K s) j i) = (Z * K s)ᴴ i j := rfl
      rw [h1, Matrix.conjTranspose_mul, hZ, Matrix.mul_neg, Matrix.neg_apply]
    rw [hval] at hconj
    exact hconj
  intro i j
  have hsum :
      HasDerivAt (fun t => ∑ k : n, (K t * B) i k * (K t)ᴴ k j)
        (∑ k : n, ((Z * K s * B) i k * (K s)ᴴ k j + (K s * B) i k * (-((K s)ᴴ * Z) k j))) s :=
    HasDerivAt.fun_sum fun k _ => (hKB i k).mul (hKh k j)
  have hval :
      ∑ k : n, ((Z * K s * B) i k * (K s)ᴴ k j + (K s * B) i k * (-((K s)ᴴ * Z) k j)) =
        (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) i j := by
    rw [Finset.sum_add_distrib]
    have h1 : ∑ k : n, (Z * K s * B) i k * (K s)ᴴ k j = (Z * (K s * B * (K s)ᴴ)) i j := by
      change ((Z * K s * B) * (K s)ᴴ) i j = (Z * (K s * B * (K s)ᴴ)) i j
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (K s) B]
    have h2 : ∑ k : n, (K s * B) i k * (-((K s)ᴴ * Z) k j) = -((K s * B * (K s)ᴴ) * Z) i j := by
      have hneg : ∀ k : n, (K s * B) i k * (-((K s)ᴴ * Z) k j) = -((K s * B) i k * ((K s)ᴴ * Z) k j) :=
        fun k => mul_neg _ _
      simp_rw [hneg, Finset.sum_neg_distrib]
      congr 1
      change ((K s * B) * ((K s)ᴴ * Z)) i j = ((K s * B * (K s)ᴴ) * Z) i j
      rw [← Matrix.mul_assoc]
    rw [h1, h2, Matrix.sub_apply, sub_eq_add_neg]
  rw [hval] at hsum
  exact hsum

private lemma hasDerivAt_re_trace_mul_left {n : Type*} [Fintype n]
    {M M' : ℝ → Matrix n n ℂ} {s : ℝ} (A : Matrix n n ℂ)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (M' s i j) s) :
    HasDerivAt (fun t => ((A * M t).trace).re) (((A * M' s).trace).re) s := by
  have hAM := hasDerivAt_matrix_const_left_mul (M := M) (M' := M') A hM
  have htr : HasDerivAt (fun t => (A * M t).trace) ((A * M' s).trace) s := by
    change HasDerivAt (fun t => ∑ i ∈ (Finset.univ : Finset n), (A * M t) i i)
      (∑ i ∈ (Finset.univ : Finset n), (A * M' s) i i) s
    exact HasDerivAt.fun_sum fun i _ => hAM i i
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s htr

/-- First geodesic derivative along a skew-Hermitian unitary flow `K'(s) = Z K(s)` (`Zᴴ = -Z`):
`d/ds Re Tr(A K(s) B K(s)ᴴ) = Re Tr(A [Z, K(s) B K(s)ᴴ])`. -/
theorem conjugation_geodesic_first_deriv {n : Type*} [Fintype n]
    {K : ℝ → Matrix n n ℂ} {A B Z : Matrix n n ℂ} {s : ℝ}
    (hZ : Zᴴ = -Z)
    (hK : ∀ i j, HasDerivAt (fun t => K t i j) ((Z * K s) i j) s) :
    HasDerivAt (fun t => ((A * (K t * B * (K t)ᴴ)).trace).re)
      (((A * (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z)).trace).re) s :=
  hasDerivAt_re_trace_mul_left (M := fun t => K t * B * (K t)ᴴ)
    (M' := fun t => Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z)
    A (hasDerivAt_matrix_conj_geodesic hZ hK)

/-- Second geodesic derivative along `K'(s) = Z K(s)` (`Zᴴ = -Z`):
`d²/ds² Re Tr(A K(s) B K(s)ᴴ) = Re Tr(A [Z, [Z, K(s) B K(s)ᴴ]])`. -/
theorem conjugation_geodesic_second_deriv {n : Type*} [Fintype n]
    {K : ℝ → Matrix n n ℂ} {A B Z : Matrix n n ℂ} {s : ℝ}
    (hZ : Zᴴ = -Z)
    (hK : ∀ i j, HasDerivAt (fun t => K t i j) ((Z * K s) i j) s) :
    HasDerivAt
      (fun t => ((A * (Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z)).trace).re)
      (((A * (Z * (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) -
        (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) * Z)).trace).re) s := by
  have hM := hasDerivAt_matrix_conj_geodesic (K := K) (B := B) hZ hK
  have hZM := hasDerivAt_matrix_const_left_mul (M := fun t => K t * B * (K t)ᴴ)
    (M' := fun t => Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z) Z hM
  have hMZ := hasDerivAt_matrix_mul_const_right (M := fun t => K t * B * (K t)ᴴ)
    (M' := fun t => Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z) Z hM
  have hcomm : ∀ i j,
      HasDerivAt (fun t => (Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z) i j)
        ((Z * (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) -
          (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) * Z) i j) s :=
    fun i j => (hZM i j).sub (hMZ i j)
  exact hasDerivAt_re_trace_mul_left
    (M := fun t => Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z)
    (M' := fun t => Z * (Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z) -
      (Z * (K t * B * (K t)ᴴ) - (K t * B * (K t)ᴴ) * Z) * Z)
    A hcomm

/-- Uniform Frobenius bound on the second geodesic derivative at any unitary `U`:
`|Re Tr(A [Z, [Z, U B Uᴴ]])| ≤ 4 ‖A‖_F ‖B‖_F ‖Z‖_F²`. -/
theorem conjugation_geodesic_second_deriv_bound {n : Type*} [Fintype n] [DecidableEq n]
    {U A B Z : Matrix n n ℂ} (hU1 : Uᴴ * U = 1) (hU2 : U * Uᴴ = 1) :
    |((A * (Z * (Z * (U * B * Uᴴ) - (U * B * Uᴴ) * Z) -
      (Z * (U * B * Uᴴ) - (U * B * Uᴴ) * Z) * Z)).trace).re| ≤
      4 * frobNorm A * frobNorm B * frobNorm Z ^ 2 := by
  set M : Matrix n n ℂ := U * B * Uᴴ
  have hM : frobNorm M = frobNorm B := frobNorm_unitary_conj hU1 hU2
  have hcomm1 : frobNorm (Z * M - M * Z) ≤ 2 * frobNorm B * frobNorm Z := by
    have h1 := frobNorm_sub_le (Z * M) (M * Z)
    have h2 := frobNorm_mul_le Z M
    have h3 := frobNorm_mul_le M Z
    rw [hM] at h2 h3
    linarith
  have hcomm2 :
      frobNorm (Z * (Z * M - M * Z) - (Z * M - M * Z) * Z) ≤
        4 * frobNorm B * frobNorm Z ^ 2 := by
    have h1 := frobNorm_sub_le (Z * (Z * M - M * Z)) ((Z * M - M * Z) * Z)
    have h2 := frobNorm_mul_le Z (Z * M - M * Z)
    have h3 := frobNorm_mul_le (Z * M - M * Z) Z
    have hZ0 := frobNorm_nonneg Z
    nlinarith
  have htr := abs_re_trace_mul_le_frobNorm A (Z * (Z * M - M * Z) - (Z * M - M * Z) * Z)
  have hA0 := frobNorm_nonneg A
  nlinarith

/-- Concrete matrix second-order Taylor bound along a unitary conjugation geodesic (`eq:global`):
`|φ(t) - φ(0) - t φ'(0)| ≤ 2 ‖A‖_F ‖B‖_F ‖Z‖_F² t²` for any `t : ℝ`. -/
theorem conjugation_geodesic_taylor_bound {n : Type*} [Fintype n] [DecidableEq n]
    {K : ℝ → Matrix n n ℂ} {A B Z : Matrix n n ℂ} (t : ℝ)
    (hZ : Zᴴ = -Z)
    (hU : ∀ s, (K s)ᴴ * K s = 1 ∧ K s * (K s)ᴴ = 1)
    (hK : ∀ s i j, HasDerivAt (fun r => K r i j) ((Z * K s) i j) s) :
    |((A * (K t * B * (K t)ᴴ)).trace).re -
      ((A * (K 0 * B * (K 0)ᴴ)).trace).re -
      t * ((A * (Z * (K 0 * B * (K 0)ᴴ) - (K 0 * B * (K 0)ᴴ) * Z)).trace).re| ≤
      2 * frobNorm A * frobNorm B * frobNorm Z ^ 2 * t ^ 2 := by
  let φ : ℝ → ℝ := fun s => ((A * (K s * B * (K s)ᴴ)).trace).re
  let φ' : ℝ → ℝ := fun s =>
    ((A * (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z)).trace).re
  let φ'' : ℝ → ℝ := fun s =>
    ((A * (Z * (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) -
      (Z * (K s * B * (K s)ᴴ) - (K s * B * (K s)ᴴ) * Z) * Z)).trace).re
  let ψ : ℝ → ℝ := fun s => φ (t * s)
  let ψ' : ℝ → ℝ := fun s => φ' (t * s) * t
  let ψ'' : ℝ → ℝ := fun s => φ'' (t * s) * t ^ 2
  let M : ℝ := 4 * frobNorm A * frobNorm B * frobNorm Z ^ 2 * t ^ 2
  have hlin : ∀ s : ℝ, HasDerivAt (fun r : ℝ => t * r) t s := fun s => by
    simpa using (hasDerivAt_id s).const_mul t
  have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' s) s := fun s _ =>
    (conjugation_geodesic_first_deriv hZ (hK (t * s))).comp s (hlin s)
  have h2 : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ψ' (ψ'' s) s := fun s _ => by
    have hd := ((conjugation_geodesic_second_deriv (A := A) (B := B) hZ (hK (t * s))).comp s
      (hlin s)).mul_const t
    convert hd using 1
    dsimp [ψ'']; ring
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) 1, |ψ'' s| ≤ M := fun s _ => by
    have hb := conjugation_geodesic_second_deriv_bound (A := A) (B := B) (Z := Z)
      (hU (t * s)).1 (hU (t * s)).2
    have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
    dsimp [ψ'', M]
    rw [abs_mul, abs_of_nonneg ht2]
    exact mul_le_mul_of_nonneg_right hb ht2
  have htay := second_order_taylor_abs_le h1 h2 hbd
  have hcoeff : M / 2 = 2 * frobNorm A * frobNorm B * frobNorm Z ^ 2 * t ^ 2 := by
    dsimp [M]; ring
  have hval : ψ 1 - ψ 0 - ψ' 0 =
      ((A * (K t * B * (K t)ᴴ)).trace).re -
        ((A * (K 0 * B * (K 0)ᴴ)).trace).re -
        t * ((A * (Z * (K 0 * B * (K 0)ᴴ) - (K 0 * B * (K 0)ᴴ) * Z)).trace).re := by
    dsimp only [ψ, ψ', φ, φ']
    rw [mul_one, mul_zero, mul_comm _ t]
  rw [hval, hcoeff] at htay
  exact htay

/-!
## Part 3: Concrete Matrix Bi-Lipschitz Deformation & Polar-Block Retraction Contraction
-/

/-- Upper Frobenius Lipschitz bound for a concrete matrix deformation `F(X) = L(X) X`
on the Frobenius ball `‖X‖_F ≤ R` when `‖L(X) - 1‖_F ≤ δ` and `L` is `cL`-Lipschitz. -/
theorem deformed_ref_upper_lipschitz {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℂ → Matrix n n ℂ} {cL δ R : ℝ}
    (hcL : 0 ≤ cL) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hLip : ∀ X Y, frobNorm (L X - L Y) ≤ cL * frobNorm (X - Y))
    (hNear : ∀ X, frobNorm (L X - 1) ≤ δ)
    {X Y : Matrix n n ℂ} (hX : frobNorm X ≤ R) :
    frobNorm (L X * X - L Y * Y) ≤ (1 + δ + cL * R) * frobNorm (X - Y) := by
  have hdecomp :
      L X * X - L Y * Y = (L X - L Y) * X + ((L Y - 1) * (X - Y) + (X - Y)) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
    abel
  rw [hdecomp]
  have h1 := frobNorm_add_le ((L X - L Y) * X) ((L Y - 1) * (X - Y) + (X - Y))
  have h2 := frobNorm_add_le ((L Y - 1) * (X - Y)) (X - Y)
  have h3 := frobNorm_mul_le (L X - L Y) X
  have h4 := frobNorm_mul_le (L Y - 1) (X - Y)
  have h5 : frobNorm (L X - L Y) * frobNorm X ≤ (cL * frobNorm (X - Y)) * R :=
    mul_le_mul (hLip X Y) hX (frobNorm_nonneg X) (mul_nonneg hcL (frobNorm_nonneg (X - Y)))
  have h6 : frobNorm (L Y - 1) * frobNorm (X - Y) ≤ δ * frobNorm (X - Y) :=
    mul_le_mul_of_nonneg_right (hNear Y) (frobNorm_nonneg (X - Y))
  have _ := hδ
  have _ := hR
  nlinarith

/-- Lower Frobenius Lipschitz bound (coercivity / invertibility) for `F(X) = L(X) X`
when `δ + cL * R < 1`. -/
theorem deformed_ref_lower_lipschitz {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℂ → Matrix n n ℂ} {cL δ R : ℝ}
    (hcL : 0 ≤ cL) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (hLip : ∀ X Y, frobNorm (L X - L Y) ≤ cL * frobNorm (X - Y))
    (hNear : ∀ X, frobNorm (L X - 1) ≤ δ)
    {X Y : Matrix n n ℂ} (hX : frobNorm X ≤ R) :
    (1 - (δ + cL * R)) * frobNorm (X - Y) ≤ frobNorm (L X * X - L Y * Y) := by
  have hdecomp :
      X - Y = (L X * X - L Y * Y) - ((L X - L Y) * X + (L Y - 1) * (X - Y)) := by
    rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul]
    abel
  have h1 : frobNorm (X - Y) ≤
      frobNorm (L X * X - L Y * Y) + frobNorm ((L X - L Y) * X + (L Y - 1) * (X - Y)) := by
    conv_lhs => rw [hdecomp]
    exact frobNorm_sub_le _ _
  have h2 := frobNorm_add_le ((L X - L Y) * X) ((L Y - 1) * (X - Y))
  have h3 := frobNorm_mul_le (L X - L Y) X
  have h4 := frobNorm_mul_le (L Y - 1) (X - Y)
  have h5 : frobNorm (L X - L Y) * frobNorm X ≤ (cL * frobNorm (X - Y)) * R :=
    mul_le_mul (hLip X Y) hX (frobNorm_nonneg X) (mul_nonneg hcL (frobNorm_nonneg (X - Y)))
  have h6 : frobNorm (L Y - 1) * frobNorm (X - Y) ≤ δ * frobNorm (X - Y) :=
    mul_le_mul_of_nonneg_right (hNear Y) (frobNorm_nonneg (X - Y))
  have _ := hδ
  have _ := hR
  nlinarith

/-- Concrete Frobenius-Cauchy transfer across `F(X) = L(X) X` when `δ + cL * R < 1`:
if `F(X_k)` is Frobenius-Cauchy inside the `R`-ball, then `X_k` is Frobenius-Cauchy. -/
theorem deformed_ref_cauchy_transfer {n : Type*} [Fintype n] [DecidableEq n]
    {L : Matrix n n ℂ → Matrix n n ℂ} {cL δ R : ℝ}
    (hcL : 0 ≤ cL) (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hsmall : δ + cL * R < 1)
    (hLip : ∀ X Y, frobNorm (L X - L Y) ≤ cL * frobNorm (X - Y))
    (hNear : ∀ X, frobNorm (L X - 1) ≤ δ)
    (X : ℕ → Matrix n n ℂ) (hball : ∀ k, frobNorm (X k) ≤ R)
    (hF : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N,
      frobNorm (L (X m) * X m - L (X k) * X k) < ε) :
    ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ k ≥ N, frobNorm (X m - X k) < ε := by
  intro ε hε
  have hc : 0 < 1 - (δ + cL * R) := sub_pos.mpr hsmall
  rcases hF ((1 - (δ + cL * R)) * ε) (mul_pos hc hε) with ⟨N, hN⟩
  refine ⟨N, fun m hm k hk => ?_⟩
  have hlow := deformed_ref_lower_lipschitz hcL hδ hR hLip hNear (hball m) (Y := X k)
  have hlt : (1 - (δ + cL * R)) * frobNorm (X m - X k) < (1 - (δ + cL * R)) * ε :=
    lt_of_le_of_lt hlow (hN m hm k hk)
  exact lt_of_mul_lt_mul_left hlt hc.le

/-- Polar-block retraction contraction fixed point in any complete metric space:
if `step` is `L_s`-Lipschitz on `closedBall x₀ r`, the retraction `R` is `L_R`-Lipschitz,
`L_R * L_s < 1`, and `dist (R (step x₀)) x₀ ≤ (1 - L_R * L_s) * r`, then `x ↦ R (step x)`
has a unique fixed point in `closedBall x₀ r`. -/
theorem retraction_contraction_fixed_point {E : Type*} [MetricSpace E] [CompleteSpace E]
    {step R : E → E} {x₀ : E} {r L_s L_R : ℝ}
    (hr : 0 ≤ r) (hLs : 0 ≤ L_s) (hLR : 0 ≤ L_R) (hK : L_R * L_s < 1)
    (hstep : ∀ x ∈ Metric.closedBall x₀ r, ∀ y ∈ Metric.closedBall x₀ r,
      dist (step x) (step y) ≤ L_s * dist x y)
    (hR : ∀ u v : E, dist (R u) (R v) ≤ L_R * dist u v)
    (h0 : dist (R (step x₀)) x₀ ≤ (1 - L_R * L_s) * r) :
    ∃! x, x ∈ Metric.closedBall x₀ r ∧ R (step x) = x := by
  refine banach_contraction_ball_exists_unique (fun x => R (step x)) x₀ r (L_R * L_s)
    (mul_nonneg hLR hLs) hK hr h0 ?_
  intro x hx y hy
  calc
    dist (R (step x)) (R (step y)) ≤ L_R * dist (step x) (step y) := hR _ _
    _ ≤ L_R * (L_s * dist x y) := mul_le_mul_of_nonneg_left (hstep x hx y hy) hLR
    _ = (L_R * L_s) * dist x y := by ring

end NormalOrbitMonoids.WordConvolution
