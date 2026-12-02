import EvenFold

namespace BarryKevrekidis.Spectral
open BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def cutMass (delta : ℝ) (n : ℕ) : ℝ :=
  2*Real.sinh delta*oddDecay delta n

def cutA (delta : ℝ) (U V : ℕ → ℝ) (n : ℕ) : ℝ :=
  2*Real.sinh delta*(1+oddDecay delta n)*(U n+V n)

def cutB (delta : ℝ) (U V : ℕ → ℝ) (n : ℕ) : ℝ :=
  2*((1-oddDecay delta n)/oddRate n)*(U n+V n)

def cutD (delta : ℝ) (U V : ℕ → ℝ) (n : ℕ) : ℝ :=
  cutMass delta n*(U n+V n)

def cutZ (delta : ℝ) (U V : ℕ → ℝ) (n : ℕ) : ℝ :=
  cutMass delta n*(1-U n)*(1-V n)

theorem cutMass_hasSum (delta : ℝ) (hd : 0 < delta) :
    HasSum (cutMass delta) 1 := oddDecay_mass_hasSum delta hd

theorem cutMass_pos (delta : ℝ) (hd : 0 < delta) (n : ℕ) :
    0 < cutMass delta n := by
  unfold cutMass
  exact mul_pos (mul_pos (by norm_num) (Real.sinh_pos_iff.mpr hd)) (oddDecay_pos _ _)

theorem cutA_nonneg (delta : ℝ) (U V : ℕ → ℝ) (hd : 0 < delta)
    (hU : ∀ n, 0 ≤ U n) (hV : ∀ n, 0 ≤ V n) (n : ℕ) :
    0 ≤ cutA delta U V n := by
  unfold cutA
  have h := (Real.sinh_pos_iff.mpr hd).le
  have hr := (oddDecay_pos delta n).le
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h) (add_nonneg (by norm_num) hr))
    (add_nonneg (hU n) (hV n))

theorem cutD_nonneg (delta : ℝ) (U V : ℕ → ℝ) (hd : 0 < delta)
    (hU : ∀ n, 0 ≤ U n) (hV : ∀ n, 0 ≤ V n) (n : ℕ) :
    0 ≤ cutD delta U V n := by
  unfold cutD
  exact mul_nonneg (cutMass_pos delta hd n).le (add_nonneg (hU n) (hV n))

theorem cutB_nonneg (delta : ℝ) (U V : ℕ → ℝ) (hd : 0 < delta)
    (hU : ∀ n, 0 ≤ U n) (hV : ∀ n, 0 ≤ V n) (n : ℕ) :
    0 ≤ cutB delta U V n := by
  unfold cutB
  have h := sub_nonneg.mpr (oddDecay_lt_one delta hd n).le
  have hk := (oddRate_pos n).le
  have hUV := add_nonneg (hU n) (hV n)
  positivity

theorem cutZ_pos (delta : ℝ) (U V : ℕ → ℝ) (hd : 0 < delta)
    (hU : ∀ n, U n < 1) (hV : ∀ n, V n < 1) (n : ℕ) :
    0 < cutZ delta U V n := by
  unfold cutZ
  exact mul_pos (mul_pos (cutMass_pos delta hd n) (sub_pos.mpr (hU n)))
    (sub_pos.mpr (hV n))

theorem cutB_le (delta : ℝ) (U V : ℕ → ℝ) (hd : 0 < delta)
    (hU : ∀ n, 0 ≤ U n) (hV : ∀ n, 0 ≤ V n) (n : ℕ) :
    cutB delta U V n ≤ (11/32:ℝ)*cutA delta U V n+(1/2:ℝ)*cutD delta U V n := by
  have h := mode_loss_unconditional (oddRate n) delta (U n) (V n)
    (oddRate_pos n) hd (hU n) (hV n)
  unfold cutB cutA cutD cutMass oddDecay
  nlinarith only [h]

theorem cutZ_le (delta : ℝ) (U V : ℕ → ℝ) (hd : 0 < delta)
    (hU0 : ∀ n, 0 ≤ U n) (hU1 : ∀ n, U n < 1)
    (hV0 : ∀ n, 0 ≤ V n) (hV1 : ∀ n, V n < 1) (n : ℕ) :
    cutZ delta U V n ≤ cutMass delta n+(-(1/2:ℝ))*cutD delta U V n := by
  have h := alternating_tail_product_bound (U n) (V n)
    (hU0 n) (hU1 n).le (hV0 n) (hV1 n).le
  have hh := mul_le_mul_of_nonneg_left h (cutMass_pos delta hd n).le
  unfold cutZ cutD
  nlinarith only [hh]

/-- All convergence and normalized mass conditions are discharged from
summable nonnegative tails; only the actual equilibrium loss bound A<2
remains an explicit hypothesis. -/
theorem cut_comparison_of_tails (delta : ℝ) (U V : ℕ → ℝ) (hd : 0 < delta)
    (hU0 : ∀ n, 0 ≤ U n) (hU1 : ∀ n, U n < 1)
    (hV0 : ∀ n, 0 ≤ V n) (hV1 : ∀ n, V n < 1)
    (hUs : Summable U) (hVs : Summable V)
    (hA : (∑' n, cutA delta U V n) < 2) :
    Real.exp (-(11/16:ℝ)) <
      Real.exp (-(∑' n, cutB delta U V n))/(∑' n, cutZ delta U V n) := by
  have hm := cutMass_hasSum delta hd
  have ha : Summable (cutA delta U V) := by
    apply Summable.of_nonneg_of_le (cutA_nonneg delta U V hd hU0 hV0)
      _ ((hUs.add hVs).mul_left (4*Real.sinh delta))
    intro n
    have hh : 0 ≤ 2*Real.sinh delta*(U n+V n) :=
      mul_nonneg (by have := (Real.sinh_pos_iff.mpr hd).le; positivity)
        (add_nonneg (hU0 n) (hV0 n))
    have h := mul_le_mul_of_nonneg_left
      (show 1+oddDecay delta n ≤ 2 by linarith [oddDecay_lt_one delta hd n]) hh
    unfold cutA
    nlinarith only [h]
  have hds : Summable (cutD delta U V) := by
    apply Summable.of_nonneg_of_le (cutD_nonneg delta U V hd hU0 hV0)
      _ ((hUs.add hVs).mul_left (2*Real.sinh delta))
    intro n
    have hh : 0 ≤ 2*Real.sinh delta*(U n+V n) :=
      mul_nonneg (by have := (Real.sinh_pos_iff.mpr hd).le; positivity)
        (add_nonneg (hU0 n) (hV0 n))
    have h := mul_le_mul_of_nonneg_left (oddDecay_lt_one delta hd n).le hh
    unfold cutD cutMass
    nlinarith only [h]
  have hb : Summable (cutB delta U V) :=
    Summable.of_nonneg_of_le (cutB_nonneg delta U V hd hU0 hV0)
      (cutB_le delta U V hd hU0 hV0)
      ((ha.mul_left (11/32:ℝ)).add (hds.mul_left (1/2:ℝ)))
  have hz : Summable (cutZ delta U V) := by
    refine Summable.of_nonneg_of_le
      (fun n => (cutZ_pos delta U V hd hU1 hV1 n).le) ?_ hm.summable
    intro n
    have h := cutZ_le delta U V hd hU0 hU1 hV0 hV1 n
    have h' := cutD_nonneg delta U V hd hU0 hV0 n
    linarith
  have hz0 : 0 < ∑' n, cutZ delta U V n := by
    have h := hz.sum_le_tsum ({0}:Finset ℕ)
      (fun n _ => (cutZ_pos delta U V hd hU1 hV1 n).le)
    rw [Finset.sum_singleton] at h
    exact (cutZ_pos delta U V hd hU1 hV1 0).trans_le h
  exact cut_comparison_of_summable_modes (cutA delta U V) (cutB delta U V)
    (cutD delta U V) (cutZ delta U V) (cutMass delta)
    ha hb hds hz hm.summable hA hz0 hm.tsum_eq
    (cutB_le delta U V hd hU0 hV0)
    (cutZ_le delta U V hd hU0 hU1 hV0 hV1)

/-- The infinite-series inequality for actual finite alternating distance
tails. No convergence, tail positivity, or normalization hypothesis is
left; the loss bound A<2 must still be identified from equilibrium. -/
theorem cut_comparison_of_distances (delta : ℝ) (m l : ℕ)
    (left right : ℕ → ℝ) (hd : 0 < delta)
    (hl : Monotone left) (hr : Monotone right)
    (hl0 : 0 < left 0) (hr0 : 0 < right 0)
    (hA : (∑' n, cutA delta (distanceTail m left) (distanceTail l right) n) < 2) :
    Real.exp (-(11/16:ℝ)) <
      Real.exp (-(∑' n, cutB delta (distanceTail m left) (distanceTail l right) n))/
        (∑' n, cutZ delta (distanceTail m left) (distanceTail l right) n) := by
  exact cut_comparison_of_tails delta (distanceTail m left) (distanceTail l right) hd
    (fun n => (distanceTail_bounds m left hl n).1)
    (distanceTail_lt_one m left hl hl0)
    (fun n => (distanceTail_bounds l right hr n).1)
    (distanceTail_lt_one l right hr hr0)
    (distanceTail_summable m left hl hl0)
    (distanceTail_summable l right hr hr0) hA

end
end BarryKevrekidis.Spectral
