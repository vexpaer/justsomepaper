import Mathlib
import TwoSidedResolventWitness
import SpinFlipHypercube

/-!
Spin-Flip Rank Clipping (Part 5/7): Analytic Face Reduction on `{d ∈ [0, 1]^8 : ∑ d_x ≤ 5}`.
-/

open scoped Matrix
open Matrix
open IsotropicZeroErrorSchmidt.TwoSidedResolventWitness

noncomputable section

namespace IsotropicZeroErrorSchmidt.SpinFlipRankClipping

/-- Diagonal quadratic objective `Q_diag v d = 2 * ‖∑_x d_x v_x‖² - 8 * ∑_x d_x²` on 8
non-complementary hypercube representatives `v : Fin 8 → Q4`. -/
def Q_diag (v : Fin 8 → Q4) (d : Fin 8 → ℝ) : ℝ :=
  2 * (∑ j : Fin 4, (∑ x : Fin 8, d x * zVec (v x) j) ^ 2) - 8 * ∑ x : Fin 8, d x ^ 2

/-- **Theorem 2b (Analytic face reduction on `{d ∈ [0, 1]^8 : ∑ d_x ≤ 5}`)**:
For any 8 pairwise non-equal, non-complementary 4-cube vertices `v : Fin 8 → Q4` and any
`d : Fin 8 → ℝ` with `0 ≤ d x ≤ 1` and `∑ x, d x ≤ 5`, `Q_diag v d ≤ 34`. -/
theorem analytic_face_reduction_diagonal_quad (v : Fin 8 → Q4)
    (hv_inj : Function.Injective v)
    (hv_nocompl : ∀ x y : Fin 8, v x ≠ fun j => !(v y j))
    (d : Fin 8 → ℝ) (hd0 : ∀ x, 0 ≤ d x) (hd1 : ∀ x, d x ≤ 1)
    (hdsum : ∑ x : Fin 8, d x ≤ 5) :
    Q_diag v d ≤ 34 := by
  -- Compactness on K = {d ∈ [0,1]^8 : ∑ d ≤ 5} gives a maximizer
  let K : Set (Fin 8 → ℝ) :=
    (Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1) ∩ {f | ∑ x : Fin 8, f x ≤ 5}
  have hK_compact : IsCompact K := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc).inter_right ?_
    exact isClosed_le (continuous_finset_sum _ fun x _ => continuous_apply x) continuous_const
  have hK_ne : K.Nonempty := ⟨d, ⟨fun x _ => ⟨hd0 x, hd1 x⟩, hdsum⟩⟩
  have hQ_cont : Continuous (Q_diag v) := by
    unfold Q_diag
    refine Continuous.sub ?_ ?_
    · refine continuous_const.mul (continuous_finset_sum _ fun j _ => ?_)
      exact (continuous_finset_sum _ fun x _ => (continuous_apply x).mul continuous_const).pow 2
    · exact continuous_const.mul (continuous_finset_sum _ fun x _ => (continuous_apply x).pow 2)
  obtain ⟨d0, hd0K, hd0_max⟩ := hK_compact.exists_isMaxOn hK_ne hQ_cont.continuousOn
  have hd_le_d0 : Q_diag v d ≤ Q_diag v d0 := hd0_max ⟨fun x _ => ⟨hd0 x, hd1 x⟩, hdsum⟩
  -- Pick a maximizer d* ∈ K minimizing the number of fractional coordinates
  let fracCard (f : Fin 8 → ℝ) : ℕ :=
    (Finset.univ.filter (fun x : Fin 8 => 0 < f x ∧ f x < 1)).card
  have hex_min : ∃ n : ℕ, ∃ f ∈ K, Q_diag v f = Q_diag v d0 ∧ fracCard f = n :=
    ⟨fracCard d0, d0, hd0K, rfl, rfl⟩
  let nMin := Nat.find hex_min
  obtain ⟨f, hfK, hf_max, hf_card⟩ := Nat.find_spec hex_min
  have hf_min : ∀ g ∈ K, Q_diag v g = Q_diag v d0 → nMin ≤ fracCard g := fun g hgK hgM =>
    Nat.find_min' hex_min ⟨g, hgK, hgM, rfl⟩
  have hf0 : ∀ x, 0 ≤ f x := fun x => (hfK.1 x (Set.mem_univ x)).1
  have hf1 : ∀ x, f x ≤ 1 := fun x => (hfK.1 x (Set.mem_univ x)).2
  have hfsum : ∑ x : Fin 8, f x ≤ 5 := hfK.2
  -- Key algebraic identity: Q_diag is AFFINE in each single coordinate f x (its x^2 term is 2*4 - 8 = 0)!
  have hQ_single : ∀ (g : Fin 8 → ℝ) (x : Fin 8) (t : ℝ),
      Q_diag v (Function.update g x t) - Q_diag v g =
        (t - g x) * (4 * ∑ y ∈ Finset.univ.erase x, g y *
          ∑ j : Fin 4, zVec (v x) j * zVec (v y) j) := by
    intro g x t
    unfold Q_diag
    have hzx2 : ∑ j : Fin 4, zVec (v x) j ^ 2 = 4 := by
      have : ∀ j : Fin 4, zVec (v x) j ^ 2 = 1 := fun j => by cases v x j <;> simp [zVec]
      simp [this]
    have hsum_j : ∀ j : Fin 4,
        (∑ y : Fin 8, Function.update g x t y * zVec (v y) j) ^ 2 -
        (∑ y : Fin 8, g y * zVec (v y) j) ^ 2 =
        (t ^ 2 - g x ^ 2) * zVec (v x) j ^ 2 +
        2 * (t - g x) * zVec (v x) j * ∑ y ∈ Finset.univ.erase x, g y * zVec (v y) j := by
      intro j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self]
      have hrest : ∑ y ∈ Finset.univ.erase x, Function.update g x t y * zVec (v y) j =
          ∑ y ∈ Finset.univ.erase x, g y * zVec (v y) j :=
        Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      rw [hrest]; ring
    have hsq_diff : (∑ y : Fin 8, Function.update g x t y ^ 2) - (∑ y : Fin 8, g y ^ 2) =
        t ^ 2 - g x ^ 2 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self]
      have hrest : ∑ y ∈ Finset.univ.erase x, Function.update g x t y ^ 2 =
          ∑ y ∈ Finset.univ.erase x, g y ^ 2 :=
        Finset.sum_congr rfl fun y hy => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hy)]
      rw [hrest]; ring
    have hdiff_full :
        2 * (∑ j : Fin 4, (∑ y : Fin 8, Function.update g x t y * zVec (v y) j) ^ 2) -
        2 * (∑ j : Fin 4, (∑ y : Fin 8, g y * zVec (v y) j) ^ 2) =
        8 * (t ^ 2 - g x ^ 2) +
        4 * (t - g x) * ∑ y ∈ Finset.univ.erase x, g y * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      simp_rw [hsum_j, Finset.sum_add_distrib, ← Finset.mul_sum, hzx2]
      have hswap : ∑ j : Fin 4, 2 * (t - g x) * zVec (v x) j *
          ∑ y ∈ Finset.univ.erase x, g y * zVec (v y) j =
          2 * (t - g x) * ∑ y ∈ Finset.univ.erase x, g y * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hswap]; ring
    linarith
  -- Key algebraic identity for moving two coordinates (x, y) in opposite directions:
  -- g' = update (update g x (g x + ε)) y (g y - ε) has ε^2 coeff = -4 * (z_x · z_y)!
  have hQ_pair : ∀ (g : Fin 8 → ℝ) (x y : Fin 8) (hxy : x ≠ y) (ε : ℝ),
      let g' := Function.update (Function.update g x (g x + ε)) y (g y - ε)
      Q_diag v g' + Q_diag v (Function.update (Function.update g x (g x - ε)) y (g y + ε)) -
        2 * Q_diag v g =
      -8 * (∑ j : Fin 4, zVec (v x) j * zVec (v y) j) * ε ^ 2 := by
    intro g x y hxy ε
    dsimp only
    unfold Q_diag
    have hzx2 : ∑ j : Fin 4, zVec (v x) j ^ 2 = 4 := by
      have : ∀ j : Fin 4, zVec (v x) j ^ 2 = 1 := fun j => by cases v x j <;> simp [zVec]
      simp [this]
    have hzy2 : ∑ j : Fin 4, zVec (v y) j ^ 2 = 4 := by
      have : ∀ j : Fin 4, zVec (v y) j ^ 2 = 1 := fun j => by cases v y j <;> simp [zVec]
      simp [this]
    have hlin : ∀ (s : ℝ) (j : Fin 4),
        ∑ u : Fin 8, Function.update (Function.update g x (g x + s)) y (g y - s) u * zVec (v u) j =
        (∑ u : Fin 8, g u * zVec (v u) j) + s * (zVec (v x) j - zVec (v y) j) := by
      intro s j
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ y),
          Function.update_self]
      have hx_mem : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
      rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem,
          Function.update_of_ne hxy, Function.update_self]
      have hrest : ∑ u ∈ (Finset.univ.erase y).erase x,
          Function.update (Function.update g x (g x + s)) y (g y - s) u * zVec (v u) j =
          ∑ u ∈ (Finset.univ.erase y).erase x, g u * zVec (v u) j := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hux : u ≠ x := Finset.ne_of_mem_erase hu
        have huy : u ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        rw [Function.update_of_ne huy, Function.update_of_ne hux]
      rw [hrest]; ring
    have hsq_p : ∀ s : ℝ,
        ∑ u : Fin 8, Function.update (Function.update g x (g x + s)) y (g y - s) u ^ 2 =
        (∑ u : Fin 8, g u ^ 2) + 2 * s * (g x - g y) + 2 * s ^ 2 := by
      intro s
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ y), Function.update_self]
      have hx_mem : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
      rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem,
          Function.update_of_ne hxy, Function.update_self]
      have hrest : ∑ u ∈ (Finset.univ.erase y).erase x,
          Function.update (Function.update g x (g x + s)) y (g y - s) u ^ 2 =
          ∑ u ∈ (Finset.univ.erase y).erase x, g u ^ 2 := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hux : u ≠ x := Finset.ne_of_mem_erase hu
        have huy : u ≠ y := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
        rw [Function.update_of_ne huy, Function.update_of_ne hux]
      rw [hrest]; ring
    have hlin_neg : ∀ j : Fin 4,
        ∑ u : Fin 8, Function.update (Function.update g x (g x - ε)) y (g y + ε) u * zVec (v u) j =
        (∑ u : Fin 8, g u * zVec (v u) j) + (-ε) * (zVec (v x) j - zVec (v y) j) := by
      intro j
      simpa [sub_eq_add_neg] using hlin (-ε) j
    have hsq_neg :
        ∑ u : Fin 8, Function.update (Function.update g x (g x - ε)) y (g y + ε) u ^ 2 =
        (∑ u : Fin 8, g u ^ 2) + 2 * (-ε) * (g x - g y) + 2 * (-ε) ^ 2 := by
      simpa [sub_eq_add_neg] using hsq_p (-ε)
    simp_rw [hlin ε, hlin_neg, hsq_p ε, hsq_neg]
    have hcomb_j : ∑ j : Fin 4,
        (((∑ u : Fin 8, g u * zVec (v u) j) + ε * (zVec (v x) j - zVec (v y) j)) ^ 2 +
         ((∑ u : Fin 8, g u * zVec (v u) j) + (-ε) * (zVec (v x) j - zVec (v y) j)) ^ 2 -
         2 * (∑ u : Fin 8, g u * zVec (v u) j) ^ 2) =
        2 * ε ^ 2 * (4 + 4 - 2 * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j) := by
      have hpt : ∀ j : Fin 4,
          ((∑ u : Fin 8, g u * zVec (v u) j) + ε * (zVec (v x) j - zVec (v y) j)) ^ 2 +
          ((∑ u : Fin 8, g u * zVec (v u) j) + (-ε) * (zVec (v x) j - zVec (v y) j)) ^ 2 -
          2 * (∑ u : Fin 8, g u * zVec (v u) j) ^ 2 =
          2 * ε ^ 2 * (zVec (v x) j ^ 2 + zVec (v y) j ^ 2 - 2 * (zVec (v x) j * zVec (v y) j)) := by
        intro j; ring
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hzx2, hzy2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib] at hcomb_j
    linarith
  -- Now analyze fracCard f:
  let Frac := Finset.univ.filter (fun x : Fin 8 => 0 < f x ∧ f x < 1)
  -- Step 1: If Frac is nonempty, then ∑ f = 5
  have hsum_eq5_of_frac : Frac.Nonempty → ∑ x : Fin 8, f x = 5 := by
    rintro ⟨x, hx⟩
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1⟩
    by_contra hne
    have hlt5 : ∑ y : Fin 8, f y < 5 := lt_of_le_of_ne hfsum hne
    -- Pick small δ > 0 so f x ± δ ∈ [0, 1] and ∑ ± δ ≤ 5
    set δ : ℝ := min (min (f x) (1 - f x)) (5 - ∑ y : Fin 8, f y)
    have hδpos : 0 < δ := lt_min (lt_min hx0 (by linarith)) (by linarith)
    have hmem_plus : Function.update f x (f x + δ) ∈ K := by
      refine ⟨fun y _ => ?_, ?_⟩
      · by_cases hy : y = x
        · subst hy; simp only [Function.update_self, Set.mem_Icc]
          exact ⟨by linarith, by linarith [min_le_left (min (f x) (1 - f x)) (5 - ∑ u, f u),
            min_le_right (f x) (1 - f x)]⟩
        · rw [Function.update_of_ne hy]; exact hfK.1 y (Set.mem_univ y)
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self]
        have hrest : ∑ y ∈ Finset.univ.erase x, Function.update f x (f x + δ) y =
            ∑ y ∈ Finset.univ.erase x, f y :=
          Finset.sum_congr rfl fun y hy => Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _
        rw [hrest]
        have hsum_x : f x + ∑ y ∈ Finset.univ.erase x, f y = ∑ y : Fin 8, f y :=
          Finset.add_sum_erase _ _ (Finset.mem_univ x)
        have hδle : δ ≤ 5 - ∑ y : Fin 8, f y := min_le_right _ _
        linarith
    have hmem_minus : Function.update f x (f x - δ) ∈ K := by
      refine ⟨fun y _ => ?_, ?_⟩
      · by_cases hy : y = x
        · subst hy; simp only [Function.update_self, Set.mem_Icc]
          exact ⟨by linarith [min_le_left (min (f x) (1 - f x)) (5 - ∑ u, f u),
            min_le_left (f x) (1 - f x)], by linarith⟩
        · rw [Function.update_of_ne hy]; exact hfK.1 y (Set.mem_univ y)
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self]
        have hrest : ∑ y ∈ Finset.univ.erase x, Function.update f x (f x - δ) y =
            ∑ y ∈ Finset.univ.erase x, f y :=
          Finset.sum_congr rfl fun y hy => Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _
        rw [hrest]
        have hsum_x : f x + ∑ y ∈ Finset.univ.erase x, f y = ∑ y : Fin 8, f y :=
          Finset.add_sum_erase _ _ (Finset.mem_univ x)
        linarith
    have hqp := hd0_max hmem_plus
    have hqm := hd0_max hmem_minus
    rw [← hf_max] at hqp hqm
    have h1 := hQ_single f x (f x + δ)
    have h2 := hQ_single f x (f x - δ)
    set slope := 4 * ∑ y ∈ Finset.univ.erase x, f y * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j
    have hslope0 : slope = 0 := by nlinarith
    -- Now set coordinate x to 0: stays in K, keeps Q_diag equal, strictly reduces fracCard!
    let f0 := Function.update f x 0
    have hf0K : f0 ∈ K := by
      refine ⟨fun y _ => ?_, ?_⟩
      · by_cases hy : y = x
        · subst hy; simp [f0]
        · rw [Function.update_of_ne hy]; exact hfK.1 y (Set.mem_univ y)
      · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
        simp only [f0, Function.update_self, zero_add]
        have hrest : ∑ y ∈ Finset.univ.erase x, Function.update f x 0 y =
            ∑ y ∈ Finset.univ.erase x, f y :=
          Finset.sum_congr rfl fun y hy => Function.update_of_ne (Finset.ne_of_mem_erase hy) _ _
        rw [hrest]
        have hsum_x : f x + ∑ y ∈ Finset.univ.erase x, f y = ∑ y : Fin 8, f y :=
          Finset.add_sum_erase _ _ (Finset.mem_univ x)
        linarith
    have hf0_val : Q_diag v f0 = Q_diag v d0 := by
      have h3 := hQ_single f x 0
      change Q_diag v f0 - Q_diag v f = (0 - f x) * slope at h3
      rw [hslope0, mul_zero] at h3
      linarith
    have hf0_card : fracCard f0 < fracCard f := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨x, hx, ?_⟩; simp [f0]
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, f0] at hy ⊢
        by_cases hyx : y = x
        · subst hyx; simp at hy
        · rw [Function.update_of_ne hyx] at hy; exact hy
    have hge := hf_min f0 hf0K hf0_val
    omega
  -- Step 2: Every pair of distinct fractional coordinates x ≠ y has z_x · z_y > 0 (so = 2, i.e. adjacent!)
  have hfrac_dot_pos : ∀ x ∈ Frac, ∀ y ∈ Frac, x ≠ y →
      0 < ∑ j : Fin 4, zVec (v x) j * zVec (v y) j := by
    intro x hx y hy hxy
    rcases (Finset.mem_filter.mp hx).2 with ⟨hx0, hx1⟩
    rcases (Finset.mem_filter.mp hy).2 with ⟨hy0, hy1⟩
    by_contra hle
    push Not at hle
    -- Move (f x, f y) along (f x + ε, f y - ε) to the boundary ε_max or -ε_min
    set ε_hi : ℝ := min (1 - f x) (f y)
    set ε_lo : ℝ := min (f x) (1 - f y)
    have hεhi_pos : 0 < ε_hi := lt_min (by linarith) hy0
    have hεlo_pos : 0 < ε_lo := lt_min hx0 (by linarith)
    -- Both endpoints are in K and have strictly smaller fracCard!
    have hstep_K : ∀ s : ℝ, -ε_lo ≤ s → s ≤ ε_hi →
        Function.update (Function.update f x (f x + s)) y (f y - s) ∈ K := by
      intro s hs_lo hs_hi
      refine ⟨fun u _ => ?_, ?_⟩
      · by_cases huy : u = y
        · subst huy; simp only [Function.update_self, Set.mem_Icc]
          exact ⟨by linarith [min_le_right (1 - f x) (f y)],
                 by linarith [min_le_right (f x) (1 - f y)]⟩
        · rw [Function.update_of_ne huy]
          by_cases hux : u = x
          · subst hux; simp only [Function.update_self, Set.mem_Icc]
            exact ⟨by linarith [min_le_left (f x) (1 - f y)],
                   by linarith [min_le_left (1 - f x) (f y)]⟩
          · rw [Function.update_of_ne hux]; exact hfK.1 u (Set.mem_univ u)
      · have hsum_eq : ∑ u : Fin 8, Function.update (Function.update f x (f x + s)) y (f y - s) u =
            ∑ u : Fin 8, f u := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ y), Function.update_self]
          have hx_mem : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
          rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem,
              Function.update_of_ne hxy, Function.update_self]
          have hrest : ∑ u ∈ (Finset.univ.erase y).erase x,
              Function.update (Function.update f x (f x + s)) y (f y - s) u =
              ∑ u ∈ (Finset.univ.erase y).erase x, f u := by
            refine Finset.sum_congr rfl fun u hu => ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)),
                Function.update_of_ne (Finset.ne_of_mem_erase hu)]
          rw [hrest]; ring
        rw [hsum_eq]; exact hfsum
    -- Along s ∈ [-ε_lo, ε_hi], Q(s) is convex (second coeff = -4*(z_x·z_y) ≥ 0),
    -- so max(Q(ε_hi), Q(-ε_lo)) ≥ Q(0) = Q_diag v d0!
    -- Verify via the 3-point convexity inequality on s = -ε_lo, 0, ε_hi:
    -- Since Q(s) = Q(0) + b*s + c*s^2 with c = -4*(z_x·z_y) ≥ 0,
    -- ε_lo * Q(ε_hi) + ε_hi * Q(-ε_lo) = (ε_lo + ε_hi)*Q(0) + c*ε_lo*ε_hi*(ε_lo+ε_hi) ≥ (ε_lo+ε_hi)*Q(0)!
    set fp := Function.update (Function.update f x (f x + ε_hi)) y (f y - ε_hi)
    set fm := Function.update (Function.update f x (f x - ε_lo)) y (f y + ε_lo)
    have hfpK : fp ∈ K := hstep_K ε_hi (by linarith) le_rfl
    have hfmK : fm ∈ K := by
      simpa [fm, sub_eq_add_neg] using hstep_K (-ε_lo) le_rfl (by linarith)
    -- Compute Q(ε) - Q(0) as a quadratic in ε:
    -- Actually, just use hQ_pair with ε = min ε_hi ε_lo? No, we need an ENDPOINT (ε_hi or -ε_lo)
    -- so that one coordinate hits 0 or 1!
    -- Express Q_diag v (g_s) = Q_diag v f + b*s + c*s^2 directly!
    have hquad_s : ∃ b : ℝ, ∀ s : ℝ,
        Q_diag v (Function.update (Function.update f x (f x + s)) y (f y - s)) =
        Q_diag v f + b * s + (-4 * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j) * s ^ 2 := by
      -- For any s, Q(s) - Q(0) is quadratic with coeff -4*(z_x·z_y) on s^2:
      -- Check using hQ_pair at s = 1 to read off b = (Q(1) - Q(-1))/2!
      set g1 := Function.update (Function.update f x (f x + 1)) y (f y - 1)
      set gm1 := Function.update (Function.update f x (f x - 1)) y (f y + 1)
      refine ⟨(Q_diag v g1 - Q_diag v gm1) / 2, fun s => ?_⟩
      -- Expand both sides directly using hlin and hsq_p!
      have hzx2 : ∑ j : Fin 4, zVec (v x) j ^ 2 = 4 := by
        have : ∀ j : Fin 4, zVec (v x) j ^ 2 = 1 := fun j => by cases v x j <;> simp [zVec]
        simp [this]
      have hzy2 : ∑ j : Fin 4, zVec (v y) j ^ 2 = 4 := by
        have : ∀ j : Fin 4, zVec (v y) j ^ 2 = 1 := fun j => by cases v y j <;> simp [zVec]
        simp [this]
      have hlin : ∀ (t : ℝ) (j : Fin 4),
          ∑ u : Fin 8, Function.update (Function.update f x (f x + t)) y (f y - t) u * zVec (v u) j =
          (∑ u : Fin 8, f u * zVec (v u) j) + t * (zVec (v x) j - zVec (v y) j) := by
        intro t j
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ y), Function.update_self]
        have hx_mem : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
        rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem,
            Function.update_of_ne hxy, Function.update_self]
        have hrest : ∑ u ∈ (Finset.univ.erase y).erase x,
            Function.update (Function.update f x (f x + t)) y (f y - t) u * zVec (v u) j =
            ∑ u ∈ (Finset.univ.erase y).erase x, f u * zVec (v u) j := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)),
              Function.update_of_ne (Finset.ne_of_mem_erase hu)]
        rw [hrest]; ring
      have hsq_p : ∀ t : ℝ,
          ∑ u : Fin 8, Function.update (Function.update f x (f x + t)) y (f y - t) u ^ 2 =
          (∑ u : Fin 8, f u ^ 2) + 2 * t * (f x - f y) + 2 * t ^ 2 := by
        intro t
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ y),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ y), Function.update_self]
        have hx_mem : x ∈ Finset.univ.erase y := Finset.mem_erase.mpr ⟨hxy, Finset.mem_univ x⟩
        rw [← Finset.add_sum_erase _ _ hx_mem, ← Finset.add_sum_erase _ _ hx_mem,
            Function.update_of_ne hxy, Function.update_self]
        have hrest : ∑ u ∈ (Finset.univ.erase y).erase x,
            Function.update (Function.update f x (f x + t)) y (f y - t) u ^ 2 =
            ∑ u ∈ (Finset.univ.erase y).erase x, f u ^ 2 := by
          refine Finset.sum_congr rfl fun u hu => ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)),
              Function.update_of_ne (Finset.ne_of_mem_erase hu)]
        rw [hrest]; ring
      have hQ_eval : ∀ t : ℝ,
          Q_diag v (Function.update (Function.update f x (f x + t)) y (f y - t)) =
          Q_diag v f +
          t * (4 * (∑ j : Fin 4, (∑ u : Fin 8, f u * zVec (v u) j) * (zVec (v x) j - zVec (v y) j)) -
               16 * (f x - f y)) +
          (-4 * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j) * t ^ 2 := by
        intro t
        unfold Q_diag
        simp_rw [hlin t, hsq_p t]
        have hsum_exp : ∑ j : Fin 4,
            ((∑ u : Fin 8, f u * zVec (v u) j) + t * (zVec (v x) j - zVec (v y) j)) ^ 2 =
            (∑ j : Fin 4, (∑ u : Fin 8, f u * zVec (v u) j) ^ 2) +
            2 * t * (∑ j : Fin 4, (∑ u : Fin 8, f u * zVec (v u) j) * (zVec (v x) j - zVec (v y) j)) +
            t ^ 2 * (4 + 4 - 2 * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j) := by
          have hpt : ∀ j : Fin 4,
              ((∑ u : Fin 8, f u * zVec (v u) j) + t * (zVec (v x) j - zVec (v y) j)) ^ 2 =
              (∑ u : Fin 8, f u * zVec (v u) j) ^ 2 +
              2 * t * ((∑ u : Fin 8, f u * zVec (v u) j) * (zVec (v x) j - zVec (v y) j)) +
              t ^ 2 * (zVec (v x) j ^ 2 + zVec (v y) j ^ 2 - 2 * (zVec (v x) j * zVec (v y) j)) :=
            fun j => by ring
          simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
            Finset.sum_add_distrib, ← Finset.mul_sum, hzx2, hzy2]
        rw [hsum_exp]; ring
      have h1 := hQ_eval 1
      have hm1 : Q_diag v gm1 = Q_diag v f +
          (-1) * (4 * (∑ j : Fin 4, (∑ u : Fin 8, f u * zVec (v u) j) * (zVec (v x) j - zVec (v y) j)) -
                  16 * (f x - f y)) +
          (-4 * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j) * (-1) ^ 2 := by
        simpa [gm1, sub_eq_add_neg] using hQ_eval (-1)
      have hs := hQ_eval s
      linarith
    rcases hquad_s with ⟨b, hb⟩
    have hQp := hb ε_hi
    have hQm : Q_diag v fm = Q_diag v f + b * (-ε_lo) +
        (-4 * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j) * (-ε_lo) ^ 2 := by
      simpa [fm, sub_eq_add_neg] using hb (-ε_lo)
    have hQp_le : Q_diag v fp ≤ Q_diag v f := by rw [hf_max]; exact hd0_max hfpK
    have hQm_le : Q_diag v fm ≤ Q_diag v f := by rw [hf_max]; exact hd0_max hfmK
    have hconv : ε_lo * Q_diag v fp + ε_hi * Q_diag v fm ≥ (ε_lo + ε_hi) * Q_diag v f := by
      have hc_nn : 0 ≤ -4 * ∑ j : Fin 4, zVec (v x) j * zVec (v y) j := by linarith
      nlinarith [mul_pos hεlo_pos hεhi_pos]
    -- Therefore EITHER Q_diag v fp = Q_diag v f OR Q_diag v fm = Q_diag v f (in fact both!)
    have hQp_eq : Q_diag v fp = Q_diag v d0 := by nlinarith
    -- Check fracCard fp < fracCard f (since either fp x = 1 or fp y = 0!)
    have hfp_card : fracCard fp < fracCard f := by
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_of_subset]
      · rcases le_total (1 - f x) (f y) with hle1 | hle2
        · refine ⟨x, hx, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fp, Function.update_of_ne hxy,
            Function.update_self, min_eq_left hle1]
          linarith
        · refine ⟨y, hy, ?_⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, fp, Function.update_self,
            min_eq_right hle2]
          linarith
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, fp] at hu ⊢
        by_cases huy : u = y
        · subst huy; exact ⟨hy0, hy1⟩
        · rw [Function.update_of_ne huy] at hu
          by_cases hux : u = x
          · subst hux; exact ⟨hx0, hx1⟩
          · rw [Function.update_of_ne hux] at hu; exact hu
    have hge := hf_min fp hfpK hQp_eq
    omega
  -- Step 3: Any two distinct x, y ∈ Frac have opposite hypercube parity (z_x·z_y = 2 ⇒ Hamming dist 1)!
  -- Hence Frac.card ≤ 2 (pigeonhole on parity ∈ Bool)!
  have hham1 : ∀ x ∈ Frac, ∀ y ∈ Frac, x ≠ y →
      (Finset.univ.filter (fun j : Fin 4 => v x j ≠ v y j)).card = 1 := by
    intro x hx y hy hxy
    have hpos := hfrac_dot_pos x hx y hy hxy
    have hne : v x ≠ v y := fun h => hxy (hv_inj h)
    have hnc : v x ≠ fun j => !(v y j) := hv_nocompl x y
    let D := Finset.univ.filter (fun j : Fin 4 => v x j ≠ v y j)
    have hdot : ∑ j : Fin 4, zVec (v x) j * zVec (v y) j = 4 - 2 * (D.card : ℝ) := by
      have h1 : ∀ j : Fin 4, zVec (v x) j * zVec (v y) j = if v x j ≠ v y j then (-1 : ℝ) else 1 := by
        intro j; cases v x j <;> cases v y j <;> simp [zVec]
      simp_rw [h1]
      have h2 : ∑ j : Fin 4, (if v x j ≠ v y j then (-1 : ℝ) else 1) =
          ∑ j : Fin 4, ((1 : ℝ) - 2 * if v x j ≠ v y j then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun j _ => by split_ifs <;> norm_num
      rw [h2, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp [D, Finset.card_filter]
    have hD_pos : 0 < D.card := by
      by_contra h0
      have h0' : D.card = 0 := by omega
      apply hne; ext j
      by_contra hj
      have : j ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      exact absurd (Finset.card_pos.mpr ⟨j, this⟩) (by omega)
    have hD_lt2 : D.card < 2 := by
      have : (D.card : ℝ) < 2 := by linarith
      exact_mod_cast this
    omega
  have hFrac_le2 : Frac.card ≤ 2 := by
    let parity : Q4 → Bool := fun u => xor (xor (u 0) (u 1)) (xor (u 2) (u 3))
    have hpar_inj : Set.InjOn (fun x => parity (v x)) (Frac : Set (Fin 8)) := by
      intro x hx y hy hpeq
      by_contra hxy
      have hd1 := hham1 x hx y hy hxy
      rcases Finset.card_eq_one.mp hd1 with ⟨k, hk⟩
      have hdiff : ∀ j : Fin 4, j ≠ k → v x j = v y j := by
        intro j hj; by_contra hne
        have : j ∈ Finset.univ.filter (fun i : Fin 4 => v x i ≠ v y i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hk, Finset.mem_singleton] at this; exact hj this
      have hkx : v x k ≠ v y k := by
        have : k ∈ Finset.univ.filter (fun i : Fin 4 => v x i ≠ v y i) := by rw [hk]; simp
        exact (Finset.mem_filter.mp this).2
      have hpar_ne : parity (v x) ≠ parity (v y) := by
        fin_cases k
        · have h1 := hdiff 1 (by decide); have h2 := hdiff 2 (by decide); have h3 := hdiff 3 (by decide)
          simp only [parity, h1, h2, h3]
          cases h0x : v x 0 <;> cases h0y : v y 0 <;> cases v y 1 <;> cases v y 2 <;> cases v y 3 <;>
            simp_all
        · have h0 := hdiff 0 (by decide); have h2 := hdiff 2 (by decide); have h3 := hdiff 3 (by decide)
          simp only [parity, h0, h2, h3]
          cases v y 0 <;> cases h1x : v x 1 <;> cases h1y : v y 1 <;> cases v y 2 <;> cases v y 3 <;>
            simp_all
        · have h0 := hdiff 0 (by decide); have h1 := hdiff 1 (by decide); have h3 := hdiff 3 (by decide)
          simp only [parity, h0, h1, h3]
          cases v y 0 <;> cases v y 1 <;> cases h2x : v x 2 <;> cases h2y : v y 2 <;> cases v y 3 <;>
            simp_all
        · have h0 := hdiff 0 (by decide); have h1 := hdiff 1 (by decide); have h2 := hdiff 2 (by decide)
          simp only [parity, h0, h1, h2]
          cases v y 0 <;> cases v y 1 <;> cases v y 2 <;> cases h3x : v x 3 <;> cases h3y : v y 3 <;>
            simp_all
      exact hpar_ne hpeq
    calc Frac.card = (Frac.image (fun x => parity (v x))).card :=
          (Finset.card_image_of_injOn hpar_inj).symm
      _ ≤ (Finset.univ : Finset Bool).card := Finset.card_le_card (Finset.subset_univ _)
      _ = 2 := by decide
  -- Step 4: Conclude Q_diag v f ≤ 34 by case split on Frac.card ∈ {0, 1, 2}!
  have hf_le34 : Q_diag v f ≤ 34 := by
    let Full := Finset.univ.filter (fun x : Fin 8 => f x = 1)
    have hnonfrac : ∀ x : Fin 8, x ∉ Frac → f x = 0 ∨ f x = 1 := by
      intro x hx
      simp only [Frac, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_lt] at hx
      rcases hx with h0 | h1
      · exact Or.inl (le_antisymm h0 (hf0 x))
      · exact Or.inr (le_antisymm (hf1 x) h1)
    have hcases : Frac.card = 0 ∨ Frac.card = 1 ∨ Frac.card = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · -- 0 fractional coordinates: f ∈ {0, 1}^8 with Full.card ≤ 5
      have h01 : ∀ x : Fin 8, f x = 0 ∨ f x = 1 := fun x =>
        hnonfrac x (by rw [Finset.card_eq_zero.mp hc0]; simp)
      have hFull_card : Full.card ≤ 5 := by
        have hsum_eq : ∑ x : Fin 8, f x = (Full.card : ℝ) := by
          rw [Finset.card_filter]; push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases h01 x with h | h <;> simp [h]
        rw [hsum_eq] at hfsum
        exact_mod_cast hfsum
      let S : Finset Q4 := Full.image v
      have hS_card : S.card = Full.card := Finset.card_image_of_injective _ hv_inj
      have hQ_eq : Q_diag v f = 2 * (∑ j : Fin 4, (∑ u ∈ S, zVec u j) ^ 2) - 8 * (S.card : ℝ) := by
        unfold Q_diag
        have hsum1 : ∀ j : Fin 4, ∑ x : Fin 8, f x * zVec (v x) j = ∑ u ∈ S, zVec u j := by
          intro j
          rw [Finset.sum_image (fun a _ b _ h => hv_inj h)]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin 8 => f x = 1)]
          have hzero : ∑ x ∈ Finset.univ.filter (fun x : Fin 8 => ¬ f x = 1), f x * zVec (v x) j = 0 := by
            refine Finset.sum_eq_zero fun x hx => ?_
            have hne1 : f x ≠ 1 := (Finset.mem_filter.mp hx).2
            rcases h01 x with h0 | h1
            · simp [h0]
            · exact absurd h1 hne1
          rw [hzero, add_zero]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [(Finset.mem_filter.mp hx).2, one_mul]
        have hsum2 : ∑ x : Fin 8, f x ^ 2 = (S.card : ℝ) := by
          rw [hS_card, Finset.card_filter]; push_cast
          refine Finset.sum_congr rfl fun x _ => ?_
          rcases h01 x with h | h <;> simp [h]
        simp_rw [hsum1, hsum2]
      rw [hQ_eq]
      linarith [hypercube_sum_sq_bounds.1 S (by omega)]
    · -- 1 fractional coordinate is impossible since ∑ f = 5 is an integer!
      exfalso
      rcases Finset.card_eq_one.mp hc1 with ⟨x, hx⟩
      have h5 := hsum_eq5_of_frac ⟨x, by rw [hx]; simp⟩
      have hx_mem : x ∈ Frac := by rw [hx]; simp
      rcases (Finset.mem_filter.mp hx_mem).2 with ⟨hx0, hx1⟩
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x)] at h5
      have hrest_int : ∃ k : ℕ, ∑ y ∈ Finset.univ.erase x, f y = (k : ℝ) := by
        refine ⟨((Finset.univ.erase x).filter (fun y => f y = 1)).card, ?_⟩
        rw [Finset.card_filter]; push_cast
        refine Finset.sum_congr rfl fun y hy => ?_
        have hy_not : y ∉ Frac := by rw [hx, Finset.mem_singleton]; exact Finset.ne_of_mem_erase hy
        rcases hnonfrac y hy_not with h0 | h1 <;> simp [h0, h1]
      rcases hrest_int with ⟨k, hk⟩
      rw [hk] at h5
      have hlt : (k : ℝ) < 5 := by linarith
      have hgt : (4 : ℝ) < (k : ℝ) := by linarith
      have h1 : k < 5 := by exact_mod_cast hlt
      have h2 : 4 < k := by exact_mod_cast hgt
      omega
    · -- 2 fractional coordinates x, y with Hamming distance 1, Full.card = 4, f x + f y = 1!
      rcases Finset.card_eq_two.mp hc2 with ⟨x, y, hxy, hFrac_eq⟩
      have hx_mem : x ∈ Frac := by rw [hFrac_eq]; simp
      have hy_mem : y ∈ Frac := by rw [hFrac_eq]; simp
      rcases (Finset.mem_filter.mp hx_mem).2 with ⟨hx0, hx1⟩
      rcases (Finset.mem_filter.mp hy_mem).2 with ⟨hy0, hy1⟩
      have h5 := hsum_eq5_of_frac ⟨x, hx_mem⟩
      have hrest_01 : ∀ u : Fin 8, u ≠ x → u ≠ y → f u = 0 ∨ f u = 1 := fun u hux huy =>
        hnonfrac u (by rw [hFrac_eq]; simp [hux, huy])
      have hsum_split : ∑ u : Fin 8, f u = f x + f y + (Full.card : ℝ) := by
        have hdisj : Disjoint Frac Full := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have := (Finset.mem_filter.mp hu1).2.2
          have := (Finset.mem_filter.mp hu2).2
          linarith
        have hzero : ∀ u : Fin 8, u ∉ Frac ∪ Full → f u = 0 := by
          intro u hu
          simp only [Finset.mem_union, not_or] at hu
          rcases hnonfrac u hu.1 with h0 | h1
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩) hu.2
        rw [← Finset.sum_subset (Finset.subset_univ (Frac ∪ Full)) (fun u _ hu => hzero u hu),
            Finset.sum_union hdisj, hFrac_eq, Finset.sum_pair hxy]
        congr 1
        calc ∑ u ∈ Full, f u = ∑ _u ∈ Full, (1 : ℝ) :=
              Finset.sum_congr rfl fun u hu => (Finset.mem_filter.mp hu).2
          _ = (Full.card : ℝ) := by simp
      rw [hsum_split] at h5
      have hFull4 : Full.card = 4 := by
        have hlt : (Full.card : ℝ) < 5 := by linarith
        have hgt : (3 : ℝ) < (Full.card : ℝ) := by linarith
        have h1 : Full.card < 5 := by exact_mod_cast hlt
        have h2 : 3 < Full.card := by exact_mod_cast hgt
        omega
      have hfxy1 : f y = 1 - f x := by rw [hFull4] at h5; push_cast at h5; linarith
      have hd1 := hham1 x hx_mem y hy_mem hxy
      rcases Finset.card_eq_one.mp hd1 with ⟨k, hk⟩
      have hxk : v x k ≠ v y k := by
        have : k ∈ Finset.univ.filter (fun i : Fin 4 => v x i ≠ v y i) := by rw [hk]; simp
        exact (Finset.mem_filter.mp this).2
      have hdiff_k : ∀ j : Fin 4, j ≠ k → v x j = v y j := by
        intro j hj; by_contra hne
        have : j ∈ Finset.univ.filter (fun i : Fin 4 => v x i ≠ v y i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩
        rw [hk, Finset.mem_singleton] at this; exact hj this
      let S : Finset Q4 := Full.image v
      have hS4 : S.card = 4 := by rw [Finset.card_image_of_injective _ hv_inj, hFull4]
      have hvxS : v x ∉ S := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, huv⟩
        have hux : u = x := hv_inj huv
        subst hux
        have := (Finset.mem_filter.mp hu).2
        linarith
      have hvyS : v y ∉ S := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, hu, huv⟩
        have huy : u = y := hv_inj huv
        subst huy
        have := (Finset.mem_filter.mp hu).2
        linarith
      have hQ_eq : Q_diag v f =
          2 * (∑ j : Fin 4, ((∑ u ∈ S, zVec u j) + f x * zVec (v x) j + (1 - f x) * zVec (v y) j) ^ 2) -
          8 * (4 + f x ^ 2 + (1 - f x) ^ 2) := by
        unfold Q_diag
        have hdisj : Disjoint Frac Full := by
          rw [Finset.disjoint_left]
          intro u hu1 hu2
          have := (Finset.mem_filter.mp hu1).2.2
          have := (Finset.mem_filter.mp hu2).2
          linarith
        have hzero : ∀ u : Fin 8, u ∉ Frac ∪ Full → f u = 0 := by
          intro u hu
          simp only [Finset.mem_union, not_or] at hu
          rcases hnonfrac u hu.1 with h0 | h1
          · exact h0
          · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩) hu.2
        have hsum1 : ∀ j : Fin 4, ∑ u : Fin 8, f u * zVec (v u) j =
            (∑ u ∈ S, zVec u j) + f x * zVec (v x) j + (1 - f x) * zVec (v y) j := by
          intro j
          rw [← Finset.sum_subset (Finset.subset_univ (Frac ∪ Full))
                (fun u _ hu => by rw [hzero u hu, zero_mul]),
              Finset.sum_union hdisj, hFrac_eq, Finset.sum_pair hxy, hfxy1]
          have hS_sum : ∑ u ∈ Full, f u * zVec (v u) j = ∑ u ∈ S, zVec u j := by
            rw [Finset.sum_image (fun a _ b _ h => hv_inj h)]
            refine Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2, one_mul]
          rw [hS_sum]; ring
        have hsum2 : ∑ u : Fin 8, f u ^ 2 = 4 + f x ^ 2 + (1 - f x) ^ 2 := by
          rw [← Finset.sum_subset (Finset.subset_univ (Frac ∪ Full))
                (fun u _ hu => by rw [hzero u hu]; ring),
              Finset.sum_union hdisj, hFrac_eq, Finset.sum_pair hxy, hfxy1]
          have hFull_sq : ∑ u ∈ Full, f u ^ 2 = 4 := by
            calc ∑ u ∈ Full, f u ^ 2 = ∑ _u ∈ Full, (1 : ℝ) :=
                  Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]; norm_num
              _ = (Full.card : ℝ) := by simp
              _ = 4 := by rw [hFull4]; norm_num
          rw [hFull_sq]; ring
        simp_rw [hsum1, hsum2]
      rw [hQ_eq]
      exact hypercube_sum_sq_bounds.2.2.1 S (v x) (v y) k (f x) hS4 hvxS hvyS hxk hdiff_k
        (le_of_lt hx0) (le_of_lt hx1)
  linarith


end IsotropicZeroErrorSchmidt.SpinFlipRankClipping
