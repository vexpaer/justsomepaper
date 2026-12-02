/-
Copyright (c) 2026. All rights reserved.
Gap and empty-arc analysis for `n = 2k + 4` (`k ≥ 6`),
completing the proof of Vetrík–Imran–Knor–Škrekovski (2023), Conjecture 1.
-/

import CirculantMetricDim.ParityCases

namespace CirculantMetricDim

/-! ### Clockwise gap function on `W` -/

/-- Fuel-based clockwise search for the first vertex of `W` starting from `x`. -/
def findWStep {n : Nat} (W : List (Fin n)) (x : Fin n) : Nat → Nat
  | 0 => 0
  | fuel + 1 =>
    if x ∈ W then 0
    else 1 + findWStep W (nextFin n x) fuel

/-- Clockwise gap from `w ∈ W` to the next element of `W` (`1 ≤ gapW n W w ≤ n`). -/
def gapW {n : Nat} (W : List (Fin n)) (w : Fin n) : Nat :=
  1 + findWStep W (nextFin n w) n

private theorem findWStep_spec {n : Nat} (W : List (Fin n)) :
    ∀ (fuel : Nat) (x : Fin n),
      (∃ t, t < fuel ∧ addMod n x t ∈ W) →
      findWStep W x fuel < fuel ∧
      addMod n x (findWStep W x fuel) ∈ W ∧
      ∀ s, s < findWStep W x fuel → addMod n x s ∉ W := by
  intro fuel
  induction fuel with
  | zero => intro _ ⟨_, ht, _⟩; omega
  | succ f ih =>
    intro x ⟨t, ht, hmem⟩
    unfold findWStep
    by_cases hx : x ∈ W
    · simp only [hx, ↓reduceIte]
      exact ⟨by omega, by rw [addMod_zero]; exact hx, fun _ hs => by omega⟩
    · simp only [hx, ↓reduceIte]
      have ht_pos : 1 ≤ t := by
        by_cases h0 : t = 0
        · subst h0; rw [addMod_zero] at hmem; exact absurd hmem hx
        · omega
      have hex : ∃ t', t' < f ∧ addMod n (nextFin n x) t' ∈ W := by
        refine ⟨t - 1, by omega, ?_⟩
        rw [nextFin_eq_addMod, addMod_add]
        have : 1 + (t - 1) = t := by omega
        rw [this]; exact hmem
      rcases ih (nextFin n x) hex with ⟨hlt, hrec_mem, hrec_not⟩
      have hadd : addMod n x (1 + findWStep W (nextFin n x) f) =
          addMod n (nextFin n x) (findWStep W (nextFin n x) f) := by
        rw [nextFin_eq_addMod, addMod_add]
      rw [hadd]
      refine ⟨by omega, hrec_mem, ?_⟩
      intro s hs
      by_cases hs0 : s = 0
      · subst hs0; rw [addMod_zero]; exact hx
      · have hadd_s : addMod n x s = addMod n (nextFin n x) (s - 1) := by
          rw [nextFin_eq_addMod, addMod_add]
          congr 1; omega
        rw [hadd_s]
        exact hrec_not (s - 1) (by omega)

theorem gapW_spec {n : Nat} {W : List (Fin n)} {w : Fin n} (hw : w ∈ W) :
    1 ≤ gapW W w ∧ gapW W w ≤ n ∧
    addMod n w (gapW W w) ∈ W ∧
    ∀ t, 1 ≤ t → t < gapW W w → addMod n w t ∉ W := by
  have hn : 0 < n := Nat.zero_lt_of_lt w.isLt
  have hex : ∃ t, t < n ∧ addMod n (nextFin n w) t ∈ W := by
    refine ⟨n - 1, by omega, ?_⟩
    rw [nextFin_eq_addMod, addMod_add]
    have : 1 + (n - 1) = n := by omega
    rw [this, addMod_n]; exact hw
  rcases findWStep_spec W n (nextFin n w) hex with ⟨hlt, hmem, hnot⟩
  unfold gapW
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [← addMod_add, ← nextFin_eq_addMod]; exact hmem
  · intro t ht1 htg
    have hadd : addMod n w t = addMod n (nextFin n w) (t - 1) := by
      rw [nextFin_eq_addMod, addMod_add]; congr 1; omega
    rw [hadd]
    exact hnot (t - 1) (by omega)

theorem gapW_le_of_mem {n : Nat} {W : List (Fin n)} {w : Fin n} (hw : w ∈ W)
    {t : Nat} (ht1 : 1 ≤ t) (hmem : addMod n w t ∈ W) : gapW W w ≤ t := by
  by_cases hle : gapW W w ≤ t
  · exact hle
  · exfalso
    exact (gapW_spec hw).2.2.2 t ht1 (by omega) hmem

/-- The sum of all clockwise gaps `gapW W w` over `w ∈ W` equals `n`. -/
theorem sum_gapW_eq_n {n : Nat} {W : List (Fin n)} (hnd : W.Nodup) (hne : W ≠ []) :
    (W.map (gapW W)).sum = n := by
  -- Biject `Fin n` with `pairs = W.flatMap (fun w => (List.range (gapW W w)).map (fun t => (w, t)))`
  let pairs := W.flatMap (fun w => (List.range (gapW W w)).map (fun t => (w, t)))
  have hpairs_len : pairs.length = (W.map (gapW W)).sum := by
    have hgen : ∀ L : List (Fin n),
        (L.flatMap (fun w => (List.range (gapW W w)).map (fun t => (w, t)))).length =
        (L.map (gapW W)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp [List.flatMap_cons, List.length_append, List.length_map, List.length_range, ih]
    exact hgen W
  -- Evaluate (w, t) ↦ addMod n w t
  have heval_inj : ∀ p1 ∈ pairs, ∀ p2 ∈ pairs,
      addMod n p1.1 p1.2 = addMod n p2.1 p2.2 → p1 = p2 := by
    intro ⟨w1, t1⟩ hp1 ⟨w2, t2⟩ hp2 heq
    rw [List.mem_flatMap] at hp1 hp2
    rcases hp1 with ⟨w1', hw1', ht1⟩
    rcases hp2 with ⟨w2', hw2', ht2⟩
    rw [List.mem_map] at ht1 ht2
    rcases ht1 with ⟨t1', ht1', he1⟩
    rcases ht2 with ⟨t2', ht2', he2⟩
    cases he1; cases he2
    rw [List.mem_range] at ht1' ht2'
    -- If w1 = w2, then t1 = t2 since t1, t2 < gapW ≤ n
    by_cases hw : w1 = w2
    · subst hw
      have hsm := congrArg (fun z => subMod n z w1) heq
      simp only [subMod_addMod_self] at hsm
      have hg := (gapW_spec hw1').2.1
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm
      rw [hsm]
    · exfalso
      -- Suppose t1 ≤ t2 (WLOG by symmetry); then w2 + (t2 - t1) = w1 ∈ W with 1 ≤ t2 - t1 < gapW W w2!
      by_cases hle : t1 ≤ t2
      · have hpos : 1 ≤ t2 - t1 := by
          by_cases h0 : t2 - t1 = 0
          · have hteq : t1 = t2 := by omega
            subst hteq
            exact absurd (addMod_inj t1 heq) hw
          · omega
        have hmem : addMod n w2 (t2 - t1) = w1 := by
          apply addMod_inj t1
          rw [addMod_add]
          have : t2 - t1 + t1 = t2 := by omega
          rw [this]; exact heq.symm
        exact (gapW_spec hw2').2.2.2 (t2 - t1) hpos (by omega) (hmem ▸ hw1')
      · have hpos : 1 ≤ t1 - t2 := by omega
        have hmem : addMod n w1 (t1 - t2) = w2 := by
          apply addMod_inj t2
          rw [addMod_add]
          have : t1 - t2 + t2 = t1 := by omega
          rw [this]; exact heq
        exact (gapW_spec hw1').2.2.2 (t1 - t2) hpos (by omega) (hmem ▸ hw2')
  have hpairs_nd : pairs.Nodup := by
    have hgen : ∀ L : List (Fin n), L.Nodup →
        (L.flatMap (fun w => (List.range (gapW W w)).map (fun t => (w, t)))).Nodup := by
      intro L hL
      induction L with
      | nil => simp
      | cons a as ih =>
        have ha : a ∉ as := (List.nodup_cons.mp hL).1
        have has : as.Nodup := (List.nodup_cons.mp hL).2
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih has, ?_⟩
        · -- (range (gapW W a)).map (a, ·) is Nodup
          have hnd_r := List.nodup_range (n := gapW W a)
          clear ih ha has hL
          generalize List.range (gapW W a) = Lr at hnd_r ⊢
          induction Lr with
          | nil => simp
          | cons r rs ihr =>
            have hr : r ∉ rs := (List.nodup_cons.mp hnd_r).1
            have hrs : rs.Nodup := (List.nodup_cons.mp hnd_r).2
            rw [List.map_cons, List.nodup_cons]
            refine ⟨?_, ihr hrs⟩
            intro hm
            rcases List.mem_map.mp hm with ⟨r', hr', heq⟩
            cases heq; exact hr hr'
        · intro p1 hp1 p2 hp2 heq
          rcases List.mem_map.mp hp1 with ⟨t1, _, rfl⟩
          rw [List.mem_flatMap] at hp2
          rcases hp2 with ⟨b, hb, hbp⟩
          rcases List.mem_map.mp hbp with ⟨t2, _, rfl⟩
          cases heq
          exact ha hb
    exact hgen W hnd
  have hle1 : pairs.length ≤ n := by
    have h := length_le_of_inj pairs (List.finRange n) (fun p => addMod n p.1 p.2) hpairs_nd
    rw [List.length_finRange] at h
    apply h
    · intro _ _; exact List.mem_finRange _
    · exact heval_inj
  -- Surjectivity: every x : Fin n is addMod n w t for some (w, t) ∈ pairs
  have hsurj : ∀ x : Fin n, ∃ p ∈ pairs, addMod n p.1 p.2 = x := by
    intro x
    -- Find w ∈ W minimizing subMod n x w
    have hmin_ex : ∃ w ∈ W, ∀ u ∈ W, subMod n x w ≤ subMod n x u := by
      have hgen : ∀ L : List (Fin n), L ≠ [] → ∃ w ∈ L, ∀ u ∈ L, subMod n x w ≤ subMod n x u := by
        intro L hL
        induction L with
        | nil => exact absurd rfl hL
        | cons a as ih =>
          cases as with
          | nil =>
            refine ⟨a, List.mem_cons_self .., ?_⟩
            intro u hu
            have : u = a := by simpa using hu
            rw [this]; exact Nat.le_refl _
          | cons b bs =>
            rcases ih (by simp) with ⟨w0, hw0, hmin0⟩
            by_cases ha : subMod n x a ≤ subMod n x w0
            · refine ⟨a, List.mem_cons_self .., ?_⟩
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · exact Nat.le_refl _
              · exact Nat.le_trans ha (hmin0 u hu')
            · refine ⟨w0, List.mem_cons_of_mem a hw0, ?_⟩
              intro u hu
              rcases List.mem_cons.mp hu with rfl | hu'
              · omega
              · exact hmin0 u hu'
      exact hgen W hne
    rcases hmin_ex with ⟨w, hw, hmin⟩
    have hlt_gap : subMod n x w < gapW W w := by
      by_cases hge : gapW W w ≤ subMod n x w
      · exfalso
        let w' := addMod n w (gapW W w)
        have hw' : w' ∈ W := (gapW_spec hw).2.2.1
        have hg_pos : 1 ≤ gapW W w := (gapW_spec hw).1
        have hsm_lt : subMod n x w < n := subMod_lt x w
        have hsm' : subMod n x w' = subMod n x w - gapW W w := by
          have hx_eq : x = addMod n w' (subMod n x w - gapW W w) := by
            unfold w'; rw [addMod_add]
            have : gapW W w + (subMod n x w - gapW W w) = subMod n x w := by omega
            rw [this, addMod_subMod]
          calc subMod n x w'
              = subMod n (addMod n w' (subMod n x w - gapW W w)) w' := congrArg (fun z => subMod n z w') hx_eq
            _ = (subMod n x w - gapW W w) % n := subMod_addMod_self ..
            _ = subMod n x w - gapW W w := Nat.mod_eq_of_lt (by omega)
        have := hmin w' hw'
        omega
      · omega
    refine ⟨(w, subMod n x w), ?_, addMod_subMod x w⟩
    rw [List.mem_flatMap]
    refine ⟨w, hw, List.mem_map.mpr ⟨subMod n x w, List.mem_range.mpr hlt_gap, rfl⟩⟩
  have hle2 : n ≤ pairs.length := by
    let pickP : Fin n → Fin n × Nat := fun x =>
      match pairs.filter (fun p => decide (addMod n p.1 p.2 = x)) with
      | p :: _ => p
      | [] => (x, 0)
    have hpick : ∀ x : Fin n, pickP x ∈ pairs ∧ addMod n (pickP x).1 (pickP x).2 = x := by
      intro x
      rcases hsurj x with ⟨p0, hp0, he0⟩
      have hmf : p0 ∈ pairs.filter (fun p => decide (addMod n p.1 p.2 = x)) :=
        List.mem_filter.mpr ⟨hp0, decide_eq_true he0⟩
      cases hf : pairs.filter (fun p => decide (addMod n p.1 p.2 = x)) with
      | nil => rw [hf] at hmf; exact absurd hmf List.not_mem_nil
      | cons p ps =>
        have hp_f : p ∈ pairs.filter (fun p => decide (addMod n p.1 p.2 = x)) := by
          rw [hf]; exact List.mem_cons_self ..
        have hpp := List.mem_filter.mp hp_f
        have hpeq : pickP x = p := by unfold pickP; rw [hf]
        rw [hpeq]; exact ⟨hpp.1, of_decide_eq_true hpp.2⟩
    have h := length_le_of_inj (List.finRange n) pairs pickP (List.nodup_finRange n)
      (fun x _ => (hpick x).1)
      (fun x _ y _ heq => by rw [← (hpick x).2, ← (hpick y).2, heq])
    rwa [List.length_finRange] at h
  omega

/-! ### Main theorem for `n = 2k + 4` (`k ≥ 6`) -/

/-- For `k ≥ 6` and `n = 2k + 4`, every resolving set satisfies `2k ≤ 3(|W| - 2)`. -/
theorem bound_2k_plus_4 {k n : Nat} (hk : 6 ≤ k) (hn : n = 2 * k + 4)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    2 * k ≤ 3 * (W.length - 2) := by
  have hne := resolving_nonempty (by omega) hW
  have hq : jumpHalfCount n k = 1 := by
    unfold jumpHalfCount
    have hge := Nat.div_pos (by omega : k ≤ n / 2 - 1) (by omega : 0 < k)
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : n / 2 - 1 < 2 * k)
    omega
  -- Exact jump characterization for n = 2k + 4: w + k and w + k + 3
  have hjump_w : ∀ w x : Fin n, isJump n k w x = true ↔
      x = addMod n w k ∨ x = addMod n w (k + 3) := by
    intro w x
    rw [isJump_iff (by omega) (by omega) w x, hq]
    constructor
    · rintro (⟨j, hj1, hjq, hseq⟩ | ⟨j, hj1, hjq, hseq⟩)
      · left
        have hj : j = 1 := by omega
        subst hj; rw [Nat.one_mul] at hseq
        rw [← hseq, addMod_subMod]
      · right
        have hj : j = 1 := by omega
        subst hj; rw [Nat.one_mul] at hseq
        have hseq' : subMod n x w = k + 3 := by omega
        rw [← hseq', addMod_subMod]
    · rintro (rfl | rfl)
      · left; refine ⟨1, by omega, by omega, ?_⟩
        rw [subMod_addMod_self, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
      · right; refine ⟨1, by omega, by omega, ?_⟩
        rw [subMod_addMod_self, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]; omega
  -- Distance-2 characterization: distCK n k x w = 2 ↔ subMod n x w ∈ {k+1, k+2, k+3}
  have hdist2_iff : ∀ w x : Fin n, distCK n k x w = 2 ↔
      k + 1 ≤ subMod n x w ∧ subMod n x w ≤ k + 3 := by
    intro w x
    have hcd_le := circDist_le_half x w
    constructor
    · intro h
      have hcd_ge : k + 1 ≤ circDist n x w := by
        unfold distCK at h
        have := Nat.mul_div_le (circDist n x w + k - 1) k
        rw [h] at this; omega
      have hne' : x ≠ w := fun heq => by rw [heq, circDist_self] at hcd_ge; omega
      have hsum := subMod_add_subMod_symm x w hne'
      unfold circDist at hcd_ge
      omega
    · rintro ⟨hlo, hhi⟩
      have hne' : x ≠ w := fun heq => by rw [heq, subMod_self] at hlo; omega
      have hsum := subMod_add_subMod_symm x w hne'
      have hcd : k + 1 ≤ circDist n x w ∧ circDist n x w ≤ k + 2 := by unfold circDist; omega
      unfold distCK
      have hge : 2 ≤ (circDist n x w + k - 1) / k := by
        have h1 := Nat.div_le_div_right (c := k) (by omega : 2 * k ≤ circDist n x w + k - 1)
        rw [Nat.mul_div_cancel _ (by omega)] at h1; exact h1
      have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n x w + k - 1 < 3 * k)
      omega
  -- Covered predicate U(x) := ∃ w ∈ W, distCK n k x w = 2
  let isCov : Fin n → Bool := fun x => W.any (fun w => decide (distCK n k x w = 2))
  -- Fact A: At most one vertex x ∉ W has isCov x = false
  have huncov_out_uniq : ∀ x y : Fin n, x ∉ W → y ∉ W →
      isCov x = false → isCov y = false → x = y := by
    intro x y hx hy hcx hcy
    apply hW.2 x y
    intro w hw
    have hdist1 : ∀ u : Fin n, u ∉ W → isCov u = false → distCK n k u w = 1 := by
      intro u hu hcu
      have hne' : u ≠ w := fun h => hu (h ▸ hw)
      have h0 : circDist n u w ≠ 0 := fun h => hne' ((circDist_eq_zero_iff u w).mp h)
      have hle := circDist_le_half u w
      have hnot2 : distCK n k u w ≠ 2 := by
        intro h2
        have : isCov u = true := by
          unfold isCov; rw [List.any_eq_true]; exact ⟨w, hw, decide_eq_true h2⟩
        rw [this] at hcu; cases hcu
      unfold distCK at hnot2 ⊢
      have hcd_le : circDist n u w ≤ k := by
        by_cases hgt : k + 1 ≤ circDist n u w
        · exfalso; apply hnot2
          have hge : 2 ≤ (circDist n u w + k - 1) / k := by
            have h1 := Nat.div_le_div_right (c := k) (by omega : 2 * k ≤ circDist n u w + k - 1)
            rw [Nat.mul_div_cancel _ (by omega)] at h1; exact h1
          have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n u w + k - 1 < 3 * k)
          omega
        · omega
      have hge := Nat.div_pos (by omega : k ≤ circDist n u w + k - 1) (by omega : 0 < k)
      have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr (by omega : circDist n u w + k - 1 < 2 * k)
      omega
    rw [hdist1 x hx hcx, hdist1 y hy hcy]
  -- Gap counts m1, m2, m3, m4
  let m1 := (W.filter (fun w => decide (gapW W w = 1))).length
  let m2 := (W.filter (fun w => decide (gapW W w = 2))).length
  let m3 := (W.filter (fun w => decide (gapW W w = 3))).length
  let m4 := (W.filter (fun w => decide (4 ≤ gapW W w))).length
  have hm_sum : m1 + m2 + m3 + m4 = W.length := by
    have hgen : ∀ L : List (Fin n),
        (L.filter (fun w => decide (gapW W w = 1))).length +
        (L.filter (fun w => decide (gapW W w = 2))).length +
        (L.filter (fun w => decide (gapW W w = 3))).length +
        (L.filter (fun w => decide (4 ≤ gapW W w))).length = L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        by_cases haW : a ∈ W
        · have hg1 := (gapW_spec haW).1
          simp only [List.filter_cons, List.length_cons]
          by_cases h1 : gapW W a = 1
          · simp [h1]; omega
          · by_cases h2 : gapW W a = 2
            · simp [h2]; omega
            · by_cases h3 : gapW W a = 3
              · simp [h3]; omega
              · have h4 : 4 ≤ gapW W a := by omega
                simp [h1, h2, h3, h4]; omega
        · -- Never needed when L = W; prove for sublist ∀ a ∈ L, a ∈ W instead
          simp only [List.filter_cons, List.length_cons]
          by_cases h0 : gapW W a = 0
          · exfalso; unfold gapW at h0; omega
          · by_cases h1 : gapW W a = 1
            · simp [h1]; omega
            · by_cases h2 : gapW W a = 2
              · simp [h2]; omega
              · by_cases h3 : gapW W a = 3
                · simp [h3]; omega
                · have h4 : 4 ≤ gapW W a := by omega
                  simp [h1, h2, h3, h4]; omega
    exact hgen W
  -- Collision bound: |E_W| ≤ 2 * W.length - m3
  let pL : Fin n → Bool := fun x => W.any (fun w => decide (x = addMod n w k))
  let pR : Fin n → Bool := fun x => W.any (fun w => decide (x = addMod n w (k + 3)))
  have hE_eq_or : ((List.finRange n).filter (isJumpSet n k W)).length =
      ((List.finRange n).filter (fun x => pL x || pR x)).length := by
    congr 1
    apply List.filter_congr
    intro x _
    cases h1 : isJumpSet n k W x <;> cases h2 : (pL x || pR x)
    · rfl
    · exfalso
      rcases Bool.or_eq_true _ _ |>.mp h2 with hL | hR
      · rcases List.any_eq_true.mp hL with ⟨w, hw, heq⟩
        have : isJumpSet n k W x = true := by
          unfold isJumpSet; rw [List.any_eq_true]
          exact ⟨w, hw, (hjump_w w x).mpr (Or.inl (of_decide_eq_true heq))⟩
        rw [this] at h1; cases h1
      · rcases List.any_eq_true.mp hR with ⟨w, hw, heq⟩
        have : isJumpSet n k W x = true := by
          unfold isJumpSet; rw [List.any_eq_true]
          exact ⟨w, hw, (hjump_w w x).mpr (Or.inr (of_decide_eq_true heq))⟩
        rw [this] at h1; cases h1
    · exfalso
      rcases List.any_eq_true.mp h1 with ⟨w, hw, hjw⟩
      have hlr : (pL x || pR x) = true := by
        rw [Bool.or_eq_true]
        rcases (hjump_w w x).mp hjw with hL | hR
        · left; unfold pL; rw [List.any_eq_true]
          exact ⟨w, hw, decide_eq_true hL⟩
        · right; unfold pR; rw [List.any_eq_true]
          exact ⟨w, hw, decide_eq_true hR⟩
      rw [hlr] at h2; cases h2
    · rfl
  have hpL_len : ((List.finRange n).filter pL).length = W.length := by
    have h1 : W.length ≤ ((List.finRange n).filter pL).length := by
      apply length_le_of_inj W _ (fun w => addMod n w k) hW.1
      · intro w hw; rw [List.mem_filter]; refine ⟨List.mem_finRange _, ?_⟩
        unfold pL; rw [List.any_eq_true]; exact ⟨w, hw, decide_eq_true rfl⟩
      · intro w1 _ w2 _ h; exact addMod_inj k h
    have h2 : ((List.finRange n).filter pL).length ≤ W.length := by
      apply length_le_of_inj _ W (fun x => addMod n x ((n - k % n) % n))
        (List.Pairwise.filter _ (List.nodup_finRange n))
      · intro x hx; rw [List.mem_filter] at hx
        rcases List.any_eq_true.mp hx.2 with ⟨w, hw, heq⟩
        have hx_eq : x = addMod n w k := of_decide_eq_true heq
        rw [hx_eq, addMod_add, Nat.add_comm k, ← addMod_add, addMod_cancel]; exact hw
      · intro x _ y _ h; exact addMod_inj _ h
    omega
  have hpR_len : ((List.finRange n).filter pR).length = W.length := by
    have h1 : W.length ≤ ((List.finRange n).filter pR).length := by
      apply length_le_of_inj W _ (fun w => addMod n w (k + 3)) hW.1
      · intro w hw; rw [List.mem_filter]; refine ⟨List.mem_finRange _, ?_⟩
        unfold pR; rw [List.any_eq_true]; exact ⟨w, hw, decide_eq_true rfl⟩
      · intro w1 _ w2 _ h; exact addMod_inj (k + 3) h
    have h2 : ((List.finRange n).filter pR).length ≤ W.length := by
      apply length_le_of_inj _ W (fun x => addMod n x ((n - (k + 3) % n) % n))
        (List.Pairwise.filter _ (List.nodup_finRange n))
      · intro x hx; rw [List.mem_filter] at hx
        rcases List.any_eq_true.mp hx.2 with ⟨w, hw, heq⟩
        have hx_eq : x = addMod n w (k + 3) := of_decide_eq_true heq
        rw [hx_eq, addMod_add, Nat.add_comm (k + 3), ← addMod_add, addMod_cancel]; exact hw
      · intro x _ y _ h; exact addMod_inj _ h
    omega
  have hm3_le_coll : m3 ≤ ((List.finRange n).filter (fun x => pL x && pR x)).length := by
    apply length_le_of_inj _ _ (fun w => addMod n w (k + 3)) (List.Pairwise.filter _ hW.1)
    · intro w hw
      rw [List.mem_filter] at hw ⊢
      have hg3 : gapW W w = 3 := of_decide_eq_true hw.2
      have hw3 : addMod n w 3 ∈ W := hg3 ▸ (gapW_spec hw.1).2.2.1
      refine ⟨List.mem_finRange _, ?_⟩
      rw [Bool.and_eq_true]
      constructor
      · unfold pL; rw [List.any_eq_true]
        refine ⟨addMod n w 3, hw3, decide_eq_true ?_⟩
        rw [addMod_add]; congr 1; omega
      · unfold pR; rw [List.any_eq_true]
        exact ⟨w, hw.1, decide_eq_true rfl⟩
    · intro w1 _ w2 _ h; exact addMod_inj (k + 3) h
  have hE_le_m3 : ((List.finRange n).filter (isJumpSet n k W)).length + m3 ≤ 2 * W.length := by
    have hor := length_filter_or_add_and (List.finRange n) pL pR
    omega
  -- Sum of gaps decomposition: n = m1 + 2*m2 + 3*m3 + 3*m4 + B_sum
  let B_sum := ((W.filter (fun w => decide (4 ≤ gapW W w))).map (fun w => gapW W w - 3)).sum
  have hn_decomp : n = m1 + 2 * m2 + 3 * m3 + 3 * m4 + B_sum := by
    rw [← sum_gapW_eq_n hW.1 hne]
    have hgen : ∀ L : List (Fin n),
        (L.map (gapW W)).sum =
        (L.filter (fun w => decide (gapW W w = 1))).length +
        2 * (L.filter (fun w => decide (gapW W w = 2))).length +
        3 * (L.filter (fun w => decide (gapW W w = 3))).length +
        3 * (L.filter (fun w => decide (4 ≤ gapW W w))).length +
        ((L.filter (fun w => decide (4 ≤ gapW W w))).map (fun w => gapW W w - 3)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        have hpos : 1 ≤ gapW W a := by unfold gapW; omega
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        by_cases h1 : gapW W a = 1
        · simp [h1]; omega
        · by_cases h2 : gapW W a = 2
          · simp [h2]; omega
          · by_cases h3 : gapW W a = 3
            · simp [h3]; omega
            · have h4 : 4 ≤ gapW W a := by omega
              simp [h1, h2, h3, h4]; omega
    exact hgen W
  -- Case 1: m4 = 0
  by_cases hm4_zero : m4 = 0
  · have hB0 : B_sum = 0 := by
      have hnil : W.filter (fun w => decide (4 ≤ gapW W w)) = [] := by
        cases hf : W.filter (fun w => decide (4 ≤ gapW W w)) with
        | nil => rfl
        | cons _ _ => change (W.filter (fun w => decide (4 ≤ gapW W w))).length = 0 at hm4_zero
                      rw [hf] at hm4_zero; simp at hm4_zero
      show ((W.filter (fun w => decide (4 ≤ gapW W w))).map (fun w => gapW W w - 3)).sum = 0
      rw [hnil]; simp
    have hE_ge := outside_le_jumpSet (by omega) (by omega) hW
    -- 3n ≤ 8|W| and n = 2k + 4, k ≥ 6 => 2k ≤ 3(|W| - 2)
    omega
  · -- Case 2: m4 ≥ 1
    have hm4_pos : 1 ≤ m4 := by omega
    -- Every x = w + k + 4 + i (0 ≤ i < gapW W w - 3) for gapW W w ≥ 4 has isCov x = false!
    have huncov_gap : ∀ w ∈ W, 4 ≤ gapW W w →
        ∀ t : Nat, 4 ≤ t → t ≤ gapW W w → isCov (addMod n w (k + t)) = false := by
      intro w hw hg4 t ht4 htg
      cases hc : isCov (addMod n w (k + t))
      · rfl
      · exfalso
        rcases List.any_eq_true.mp hc with ⟨u, huW, hdu⟩
        have hsm := (hdist2_iff u (addMod n w (k + t))).mp (of_decide_eq_true hdu)
        -- subMod n (w + k + t) u ∈ {k + 1, k + 2, k + 3} => u = w + (k + t - s) where s ∈ {k+1,k+2,k+3}
        let s := subMod n (addMod n w (k + t)) u
        have hs1 : k + 1 ≤ s := hsm.1
        have hs2 : s ≤ k + 3 := hsm.2
        have hstep_pos : 1 ≤ k + t - s := by omega
        have hstep_lt : k + t - s < gapW W w := by omega
        have hu_eq : u = addMod n w (k + t - s) := by
          apply addMod_inj s
          rw [addMod_add]
          have h1 : k + t - s + s = k + t := by omega
          rw [h1]
          exact addMod_subMod (addMod n w (k + t)) u
        exact (gapW_spec hw).2.2.2 (k + t - s) hstep_pos hstep_lt (hu_eq ▸ huW)
    -- For every w ∈ W with gapW W w ≥ 4, any x ∉ W with firstJump x = w + k + gapW W w satisfies isCov x = false!
    have hfj_empty_uncov : ∀ w ∈ W, 4 ≤ gapW W w →
        ∀ x : Fin n, x ∉ W → firstJump n k W x = addMod n w (k + gapW W w) →
        isCov x = false := by
      intro w hw hg4 x hx_not hfj
      have hg_le : gapW W w ≤ n := (gapW_spec hw).2.1
      have ha_jump : isJumpSet n k W (addMod n w (k + 3)) = true := by
        unfold isJumpSet; rw [List.any_eq_true]
        exact ⟨w, hw, (hjump_w w _).mpr (Or.inr rfl)⟩
      -- Let s = subMod n x (w + k + 3). Show 1 ≤ s ≤ gapW W w - 3!
      let a := addMod n w (k + 3)
      let s := subMod n x a
      have hs_lt : s < n := subMod_lt x a
      have hx_eq : x = addMod n a s := (addMod_subMod x a).symm
      have hs_pos : 1 ≤ s := by
        by_cases hs0 : s = 0
        · exfalso
          have hxa : x = a := by rw [hx_eq, hs0, addMod_zero]
          have hstep0 : findJumpStep n k W a n ≤ 0 :=
            findJumpStep_le_of_jump W n a 0 (by omega) (by rw [addMod_zero]; exact ha_jump)
          have hfja : firstJump n k W x = a := by
            rw [hxa]; unfold firstJump
            have h0 : findJumpStep n k W a n = 0 := by omega
            rw [h0, addMod_zero]
          rw [hfja] at hfj
          have hsm := congrArg (fun z => subMod n z w) hfj
          change subMod n (addMod n w (k + 3)) w = subMod n (addMod n w (k + gapW W w)) w at hsm
          rw [subMod_addMod_self, subMod_addMod_self] at hsm
          have hlt1 : k + 3 < n := by omega
          rw [Nat.mod_eq_of_lt hlt1] at hsm
          by_cases hlt2 : k + gapW W w < n
          · rw [Nat.mod_eq_of_lt hlt2] at hsm; omega
          · have hsub2 : (k + gapW W w) % n = k + gapW W w - n := by
              have hlt' : k + gapW W w - n < n := by omega
              have heq' : k + gapW W w = (k + gapW W w - n) + n := by omega
              calc (k + gapW W w) % n = ((k + gapW W w - n) + n) % n := congrArg (· % n) heq'
                _ = (k + gapW W w - n) % n := Nat.add_mod_right ..
                _ = k + gapW W w - n := Nat.mod_eq_of_lt hlt'
            rw [hsub2] at hsm
            -- k + 3 = k + gapW W w - n => gapW W w = n + 3 > n, impossible!
            omega
        · omega
      have hs_le : s ≤ gapW W w - 3 := by
        by_cases hgt : gapW W w - 3 < s
        · exfalso
          -- Walking from x = a + s to a takes n - s steps, and a is a jump!
          have hstep_le : findJumpStep n k W x n ≤ n - s := by
            apply findJumpStep_le_of_jump W n x (n - s) (by omega)
            rw [hx_eq, addMod_add]
            have : s + (n - s) = n := by omega
            rw [this, addMod_n]; exact ha_jump
          let t := findJumpStep n k W x n
          have hsm_fj : subMod n (firstJump n k W x) a = (s + t) % n := by
            show subMod n (addMod n x t) a = (s + t) % n
            rw [subMod_addMod_left]
          have hsm_rhs : subMod n (addMod n w (k + gapW W w)) a = gapW W w - 3 := by
            have heq_rhs : addMod n w (k + gapW W w) = addMod n a (gapW W w - 3) := by
              unfold a; rw [addMod_add]; congr 1; omega
            rw [heq_rhs, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
          rw [hfj, hsm_rhs] at hsm_fj
          by_cases hst : s + t < n
          · rw [Nat.mod_eq_of_lt hst] at hsm_fj; omega
          · have hst_eq : s + t = n := by omega
            rw [hst_eq, Nat.mod_self] at hsm_fj; omega
        · omega
      have hx_w : x = addMod n w (k + (3 + s)) := by
        rw [hx_eq]; unfold a; rw [addMod_add]; congr 1; omega
      rw [hx_w]
      exact huncov_gap w hw hg4 (3 + s) (by omega) (by omega)
    -- At most 1 of the m4 jumps `w + k + gapW W w` (for gapW W w ≥ 4) is hit by `firstJump` on `Fin n \ W`!
    -- Therefore: n - W.length + (m4 - 1) ≤ |E_W|!
    have hE_ge_m4 : n - W.length + (m4 - 1) ≤ ((List.finRange n).filter (isJumpSet n k W)).length := by
      let out := (List.finRange n).filter (fun x => !decide (x ∈ W))
      let E := (List.finRange n).filter (isJumpSet n k W)
      let bigW := W.filter (fun w => decide (4 ≤ gapW W w))
      let emptyJumps := bigW.map (fun w => addMod n w (k + gapW W w))
      -- emptyJumps is Nodup (since w ↦ addMod n w (gapW W w) is injective on W!)
      have hempty_inj : ∀ w1 ∈ bigW, ∀ w2 ∈ bigW,
          addMod n w1 (k + gapW W w1) = addMod n w2 (k + gapW W w2) → w1 = w2 := by
        intro w1 hw1 w2 hw2 heq
        rw [List.mem_filter] at hw1 hw2
        have h1 : addMod n (addMod n w1 (gapW W w1)) k = addMod n (addMod n w2 (gapW W w2)) k := by
          rw [addMod_add, addMod_add, Nat.add_comm _ k, Nat.add_comm _ k]; exact heq
        have hnext_eq : addMod n w1 (gapW W w1) = addMod n w2 (gapW W w2) := addMod_inj k h1
        -- Distinct w1, w2 ∈ W cannot have the same next element in W!
        by_cases hweq : w1 = w2
        · exact hweq
        · exfalso
          let u := addMod n w1 (gapW W w1)
          have huW : u ∈ W := (gapW_spec hw1.1).2.2.1
          -- If gapW W w1 < gapW W w2, then w1 lies strictly between w2 and u, contradicting gapW_spec w2!
          have hg1_pos := (gapW_spec hw1.1).1
          have hg2_pos := (gapW_spec hw2.1).1
          have hg1_le := (gapW_spec hw1.1).2.1
          have hg2_le := (gapW_spec hw2.1).2.1
          by_cases hlt : gapW W w1 < gapW W w2
          · have hw1_eq : w1 = addMod n w2 (gapW W w2 - gapW W w1) := by
              apply addMod_inj (gapW W w1)
              rw [addMod_add]
              have : gapW W w2 - gapW W w1 + gapW W w1 = gapW W w2 := by omega
              rw [this]; exact hnext_eq
            exact (gapW_spec hw2.1).2.2.2 (gapW W w2 - gapW W w1) (by omega) (by omega) (hw1_eq ▸ hw1.1)
          · by_cases hgt : gapW W w2 < gapW W w1
            · have hw2_eq : w2 = addMod n w1 (gapW W w1 - gapW W w2) := by
                apply addMod_inj (gapW W w2)
                rw [addMod_add]
                have : gapW W w1 - gapW W w2 + gapW W w2 = gapW W w1 := by omega
                rw [this]; exact hnext_eq.symm
              exact (gapW_spec hw1.1).2.2.2 (gapW W w1 - gapW W w2) (by omega) (by omega) (hw2_eq ▸ hw2.1)
            · have hgeq : gapW W w1 = gapW W w2 := by omega
              rw [hgeq] at hnext_eq
              exact hweq (addMod_inj (gapW W w2) hnext_eq)
      -- Split E into hit-by-out and unhit; unhit contains at least m4 - 1 elements of emptyJumps!
      let isHit : Fin n → Bool := fun e => out.any (fun x => decide (firstJump n k W x = e))
      have hhit_ge : out.length ≤ (E.filter isHit).length := by
        apply length_le_of_inj out (E.filter isHit) (firstJump n k W)
          (List.Pairwise.filter _ (List.nodup_finRange n))
        · intro x hx
          rw [List.mem_filter, List.mem_filter]
          refine ⟨⟨List.mem_finRange _, (firstJump_mem_and_clippedDist (by omega) (by omega) hne x).1⟩, ?_⟩
          unfold isHit; rw [List.any_eq_true]
          exact ⟨x, hx, decide_eq_true rfl⟩
        · intro x hx y hy hfj
          rw [List.mem_filter] at hx hy
          have hx_not : x ∉ W := fun hm => by simp [hm] at hx
          have hy_not : y ∉ W := fun hm => by simp [hm] at hy
          apply hW.2 x y
          intro w hw
          have hxne : x ≠ w := fun h => hx_not (h ▸ hw)
          have hyne : y ≠ w := fun h => hy_not (h ▸ hw)
          rw [← clippedDist_eq_distCK_of_ne (by omega) hxne,
              ← clippedDist_eq_distCK_of_ne (by omega) hyne,
              (firstJump_mem_and_clippedDist (by omega) (by omega) hne x).2 w hw,
              (firstJump_mem_and_clippedDist (by omega) (by omega) hne y).2 w hw, hfj]
      -- At most 1 w ∈ bigW has isHit (w + k + gapW W w) = true!
      have hbig_hit_le1 : (bigW.filter (fun w => isHit (addMod n w (k + gapW W w)))).length ≤ 1 := by
        have hle : (bigW.filter (fun w => isHit (addMod n w (k + gapW W w)))).length ≤ [()].length := by
          apply length_le_of_inj _ _ (fun _ => ())
            (List.Pairwise.filter _ (List.Pairwise.filter _ hW.1))
          · intro _ _; exact List.mem_cons_self ..
          · intro w1 hw1 w2 hw2 _
            rw [List.mem_filter] at hw1 hw2
            rcases List.any_eq_true.mp hw1.2 with ⟨x1, hx1, hfj1⟩
            rcases List.any_eq_true.mp hw2.2 with ⟨x2, hx2, hfj2⟩
            have hx1_not : x1 ∉ W := fun hm => by
              have := (List.mem_filter.mp hx1).2; simp [hm] at this
            have hx2_not : x2 ∉ W := fun hm => by
              have := (List.mem_filter.mp hx2).2; simp [hm] at this
            have hw1p := List.mem_filter.mp hw1.1
            have hw2p := List.mem_filter.mp hw2.1
            have hc1 := hfj_empty_uncov w1 hw1p.1 (of_decide_eq_true hw1p.2) x1 hx1_not (of_decide_eq_true hfj1)
            have hc2 := hfj_empty_uncov w2 hw2p.1 (of_decide_eq_true hw2p.2) x2 hx2_not (of_decide_eq_true hfj2)
            have hx_eq : x1 = x2 := huncov_out_uniq x1 x2 hx1_not hx2_not hc1 hc2
            subst hx_eq
            exact hempty_inj w1 hw1.1 w2 hw2.1 ((of_decide_eq_true hfj1).symm.trans (of_decide_eq_true hfj2))
        simpa using hle
      -- Every w ∈ bigW with !isHit (w + k + gapW W w) maps injectively into E.filter (!isHit)
      have hunhit_ge : (bigW.filter (fun w => !isHit (addMod n w (k + gapW W w)))).length ≤
          (E.filter (fun e => !isHit e)).length := by
        apply length_le_of_inj _ _ (fun w => addMod n w (k + gapW W w))
          (List.Pairwise.filter _ (List.Pairwise.filter _ hW.1))
        · intro w hw
          rw [List.mem_filter] at hw
          have hwp := List.mem_filter.mp hw.1
          rw [List.mem_filter, List.mem_filter]
          refine ⟨⟨List.mem_finRange _, ?_⟩, hw.2⟩
          unfold isJumpSet; rw [List.any_eq_true]
          refine ⟨addMod n w (gapW W w), (gapW_spec hwp.1).2.2.1, (hjump_w _ _).mpr (Or.inl ?_)⟩
          rw [addMod_add, Nat.add_comm (gapW W w) k]
        · intro w1 hw1 w2 hw2 heq
          exact hempty_inj w1 (List.mem_filter.mp hw1).1 w2 (List.mem_filter.mp hw2).1 heq
      have hbig_split := length_filter_add_not bigW (fun w => isHit (addMod n w (k + gapW W w)))
      have hE_split := length_filter_add_not E isHit
      have hout_len : out.length = n - W.length := length_finRange_filter_not_mem W hW.1
      have hbig_m4 : bigW.length = m4 := rfl
      have hE_len : E.length = ((List.finRange n).filter (isJumpSet n k W)).length := rfl
      omega
    -- Hence 3 * W.length ≥ n + m3 + m4 - 1 = 2 * k + 3 + m3 + m4!
    by_cases hm34_ge3 : 3 ≤ m3 + m4
    · omega
    · -- Now m3 + m4 ≤ 2 (and m4 ≥ 1). Prove m1 ≥ B_sum - m4 - 2 via interior uncovered vertices!
      let bigW := W.filter (fun w => decide (4 ≤ gapW W w))
      let B_int := bigW.flatMap (fun w =>
        (List.range (gapW W w - 4)).map (fun i => addMod n w (k + 4 + i)))
      have hB_int_len : B_int.length + m4 = B_sum := by
        have hgen : ∀ L : List (Fin n), (∀ w ∈ L, 4 ≤ gapW W w) →
            (L.flatMap (fun w => (List.range (gapW W w - 4)).map (fun i => addMod n w (k + 4 + i)))).length +
            L.length = (L.map (fun w => gapW W w - 3)).sum := by
          intro L hL
          induction L with
          | nil => simp
          | cons a as ih =>
            have ha := hL a (List.mem_cons_self ..)
            have ihas := ih (fun u hu => hL u (List.mem_cons_of_mem a hu))
            simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
                       List.length_cons, List.map_cons, List.sum_cons]
            omega
        exact hgen bigW (fun w hw => of_decide_eq_true (List.mem_filter.mp hw).2)
      -- B_int is Nodup (each element has unique (w, i) since it lies in (w, w+gapW) shifted by k!)
      have hB_int_nd : B_int.Nodup := by
        -- Prove injectivity of (w, i) ↦ addMod n w (k + 4 + i) on bigW × [0, gapW - 4)
        have hgen : ∀ L : List (Fin n), L.Nodup → (∀ w ∈ L, w ∈ W ∧ 4 ≤ gapW W w) →
            (L.flatMap (fun w => (List.range (gapW W w - 4)).map (fun i => addMod n w (k + 4 + i)))).Nodup := by
          intro L hLnd hL
          induction L with
          | nil => simp
          | cons a as ih =>
            have ha_not : a ∉ as := (List.nodup_cons.mp hLnd).1
            have has_nd : as.Nodup := (List.nodup_cons.mp hLnd).2
            have ha_p := hL a (List.mem_cons_self ..)
            rw [List.flatMap_cons, List.nodup_append]
            refine ⟨?_, ih has_nd (fun u hu => hL u (List.mem_cons_of_mem a hu)), ?_⟩
            · -- Single interval is Nodup
              have hga_le := (gapW_spec ha_p.1).2.1
              have hnd_r := List.nodup_range (n := gapW W a - 4)
              -- Show injectivity on range (gapW W a - 4)
              have hinj_r : ∀ i ∈ List.range (gapW W a - 4), ∀ j ∈ List.range (gapW W a - 4),
                  addMod n a (k + 4 + i) = addMod n a (k + 4 + j) → i = j := by
                intro i hi j hj heq
                rw [List.mem_range] at hi hj
                have h1 : addMod n (addMod n a i) (k + 4) = addMod n (addMod n a j) (k + 4) := by
                  rw [addMod_add, addMod_add, Nat.add_comm i, Nat.add_comm j]; exact heq
                have h2 := addMod_inj (k + 4) h1
                have hsm := congrArg (fun z => subMod n z a) h2
                simp only [subMod_addMod_self] at hsm
                rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm
                exact hsm
              -- Convert hinj_r to Nodup of map
              clear ih ha_not has_nd hLnd hL
              generalize List.range (gapW W a - 4) = Lr at hnd_r hinj_r ⊢
              induction Lr with
              | nil => simp
              | cons r rs ihr =>
                have hr : r ∉ rs := (List.nodup_cons.mp hnd_r).1
                have hrs : rs.Nodup := (List.nodup_cons.mp hnd_r).2
                rw [List.map_cons, List.nodup_cons]
                refine ⟨?_, ihr hrs (fun i hi j hj => hinj_r i (List.mem_cons_of_mem r hi) j (List.mem_cons_of_mem r hj))⟩
                intro hm
                rcases List.mem_map.mp hm with ⟨r', hr', heq⟩
                have hrr' := hinj_r r' (List.mem_cons_of_mem r hr') r (List.mem_cons_self ..) heq
                exact hr (hrr' ▸ hr')
            · intro x hx y hy heq
              subst heq
              rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
              rw [List.mem_flatMap] at hy
              rcases hy with ⟨b, hb, hby⟩
              rcases List.mem_map.mp hby with ⟨j, hj, heq⟩
              rw [List.mem_range] at hi hj
              have hb_p := hL b (List.mem_cons_of_mem a hb)
              have hne_ab : a ≠ b := fun h => ha_not (h ▸ hb)
              have h1 : addMod n (addMod n b (4 + j)) k = addMod n (addMod n a (4 + i)) k := by
                rw [addMod_add, addMod_add]
                have h1' : 4 + j + k = k + 4 + j := by omega
                have h2' : 4 + i + k = k + 4 + i := by omega
                rw [h1', h2']; exact heq
              have h2 := addMod_inj k h1
              -- Now b + (4 + j) = a + (4 + i) with 4+j < gapW W b and 4+i < gapW W a!
              by_cases hij : i ≤ j
              · have hlt_pos : 1 ≤ j - i := by
                  by_cases h0 : j - i = 0
                  · have : 4 + j = 4 + i := by omega
                    rw [this] at h2; exact absurd (addMod_inj (4 + i) h2).symm hne_ab
                  · omega
                have ha_eq : a = addMod n b (j - i) := by
                  apply addMod_inj (4 + i)
                  rw [addMod_add]
                  have : j - i + (4 + i) = 4 + j := by omega
                  rw [this]; exact h2.symm
                exact (gapW_spec hb_p.1).2.2.2 (j - i) hlt_pos (by omega) (ha_eq ▸ ha_p.1)
              · have hlt_pos : 1 ≤ i - j := by omega
                have hb_eq : b = addMod n a (i - j) := by
                  apply addMod_inj (4 + j)
                  rw [addMod_add]
                  have : i - j + (4 + j) = 4 + i := by omega
                  rw [this]; exact h2
                exact (gapW_spec ha_p.1).2.2.2 (i - j) hlt_pos (by omega) (hb_eq ▸ hb_p.1)
        exact hgen bigW (List.Pairwise.filter _ hW.1)
          (fun w hw => let hp := List.mem_filter.mp hw; ⟨hp.1, of_decide_eq_true hp.2⟩)
      -- Every x ∈ B_int has isCov x = false AND isCov (nextFin n x) = false
      have hB_int_uncov : ∀ x ∈ B_int, isCov x = false ∧ isCov (nextFin n x) = false := by
        intro x hx
        rw [List.mem_flatMap] at hx
        rcases hx with ⟨w, hw, hwx⟩
        rcases List.mem_map.mp hwx with ⟨i, hi, rfl⟩
        rw [List.mem_filter] at hw
        rw [List.mem_range] at hi
        have hg4 : 4 ≤ gapW W w := of_decide_eq_true hw.2
        refine ⟨?_, ?_⟩
        · have heq : addMod n w (k + 4 + i) = addMod n w (k + (4 + i)) := by congr 1; omega
          rw [heq]; exact huncov_gap w hw.1 hg4 (4 + i) (by omega) (by omega)
        · have heq : nextFin n (addMod n w (k + 4 + i)) = addMod n w (k + (5 + i)) := by
            rw [nextFin_eq_addMod, addMod_add]; congr 1; omega
          rw [heq]; exact huncov_gap w hw.1 hg4 (5 + i) (by omega) (by omega)
      -- At most 1 element of B_int has x ∉ W, and at most 1 has nextFin n x ∉ W
      have hbad1 : (B_int.filter (fun x => !decide (x ∈ W))).length ≤ 1 := by
        have hle : (B_int.filter (fun x => !decide (x ∈ W))).length ≤ [()].length := by
          apply length_le_of_inj _ _ (fun _ => ()) (List.Pairwise.filter _ hB_int_nd)
          · intro _ _; exact List.mem_cons_self ..
          · intro x hx y hy _
            rw [List.mem_filter] at hx hy
            have hx_not : x ∉ W := fun hm => by simp [hm] at hx
            have hy_not : y ∉ W := fun hm => by simp [hm] at hy
            exact huncov_out_uniq x y hx_not hy_not (hB_int_uncov x hx.1).1 (hB_int_uncov y hy.1).1
        simpa using hle
      have hbad2 : (B_int.filter (fun x => !decide (nextFin n x ∈ W))).length ≤ 1 := by
        have hle : (B_int.filter (fun x => !decide (nextFin n x ∈ W))).length ≤ [()].length := by
          apply length_le_of_inj _ _ (fun _ => ()) (List.Pairwise.filter _ hB_int_nd)
          · intro _ _; exact List.mem_cons_self ..
          · intro x hx y hy _
            rw [List.mem_filter] at hx hy
            have hx_not : nextFin n x ∉ W := fun hm => by simp [hm] at hx
            have hy_not : nextFin n y ∉ W := fun hm => by simp [hm] at hy
            have hnx := huncov_out_uniq (nextFin n x) (nextFin n y) hx_not hy_not
              (hB_int_uncov x hx.1).2 (hB_int_uncov y hy.1).2
            exact addMod_inj 1 hnx
        simpa using hle
      -- Every x ∈ B_int with x ∈ W ∧ nextFin n x ∈ W has gapW W x = 1!
      have hgood_le_m1 : (B_int.filter (fun x => decide (x ∈ W) && decide (nextFin n x ∈ W))).length ≤ m1 := by
        apply length_le_of_inj _ _ id (List.Pairwise.filter _ hB_int_nd)
        · intro x hx
          rw [List.mem_filter] at hx
          have hmemW : x ∈ W := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hx.2).1
          have hmemN : nextFin n x ∈ W := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hx.2).2
          rw [List.mem_filter]
          refine ⟨hmemW, decide_eq_true ?_⟩
          have hg1 := (gapW_spec hmemW).1
          have hle1 := gapW_le_of_mem hmemW (t := 1) (by omega) hmemN
          show gapW W x = 1
          omega
        · intro x _ y _ h; exact h
      have hB_int_part : B_int.length ≤
          (B_int.filter (fun x => decide (x ∈ W) && decide (nextFin n x ∈ W))).length +
          (B_int.filter (fun x => !decide (x ∈ W))).length +
          (B_int.filter (fun x => !decide (nextFin n x ∈ W))).length := by
        have h1 := length_filter_add_not B_int (fun x => decide (x ∈ W) && decide (nextFin n x ∈ W))
        have h2 := length_filter_or_le B_int (fun x => !decide (x ∈ W)) (fun x => !decide (nextFin n x ∈ W))
        have h3 : (B_int.filter (fun x => !(decide (x ∈ W) && decide (nextFin n x ∈ W)))).length ≤
            (B_int.filter (fun x => !decide (x ∈ W) || !decide (nextFin n x ∈ W))).length := by
          apply length_filter_mono
          intro x _ hx
          cases h1' : decide (x ∈ W) <;> cases h2' : decide (nextFin n x ∈ W) <;> simp_all
        omega
      -- Now we have: m1 ≥ B_sum - m4 - 2, hence 2 * W.length ≥ n - m3 - 2 * m4 - 2!
      by_cases hdone : 2 * k ≤ 3 * (W.length - 2)
      · exact hdone
      · exfalso
        -- The ONLY surviving parameters are k = 8, n = 20, W.length = 7, m3 = 0, m4 = 2!
        have h3w : n + m3 + m4 - 1 ≤ 3 * W.length := by omega
        have h2w : n - m3 - 2 * m4 - 2 ≤ 2 * W.length := by omega
        have hparams : k = 8 ∧ n = 20 ∧ W.length = 7 ∧ m3 = 0 ∧ m4 = 2 := by
          have hcore : ∀ (k' n' w' a b : Nat),
              6 ≤ k' → n' = 2 * k' + 4 → 1 ≤ b → ¬(3 ≤ a + b) →
              ¬(2 * k' ≤ 3 * (w' - 2)) →
              n' + a + b - 1 ≤ 3 * w' →
              n' - a - 2 * b - 2 ≤ 2 * w' →
              k' = 8 ∧ n' = 20 ∧ w' = 7 ∧ a = 0 ∧ b = 2 := by
            intro k' n' w' a b _ _ _ _ _ _ _
            have hab : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
            rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · omega
            · omega
            · have hk_cases : k' = 6 ∨ k' = 7 ∨ k' = 8 := by omega
              rcases hk_cases with rfl | rfl | rfl
              · omega
              · omega
              · refine ⟨rfl, by omega, by omega, rfl, rfl⟩
          exact hcore k n W.length m3 m4 hk hn hm4_pos hm34_ge3 hdone h3w h2w
        rcases hparams with ⟨hk8, hn20, hW7, hm3_0, hm4_2⟩
        have hE_14 : ((List.finRange n).filter (isJumpSet n k W)).length = 14 := by omega
        -- Since |E_W| = 14 = 2 * W.length, no two vertices of W have subMod = 3!
        have hno_dist3 : ∀ u ∈ W, ∀ v ∈ W, subMod n u v ≠ 3 := by
          intro u hu v hv hsm3
          have hcoll_pos : 1 ≤ ((List.finRange n).filter (fun x => pL x && pR x)).length := by
            have hmem : addMod n v (k + 3) ∈ (List.finRange n).filter (fun x => pL x && pR x) := by
              rw [List.mem_filter]
              refine ⟨List.mem_finRange _, Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩⟩
              · unfold pL; rw [List.any_eq_true]
                refine ⟨u, hu, decide_eq_true ?_⟩
                have hu_eq : u = addMod n v 3 := by rw [← hsm3, addMod_subMod]
                rw [hu_eq, addMod_add]; congr 1; omega
              · unfold pR; rw [List.any_eq_true]
                exact ⟨v, hv, decide_eq_true rfl⟩
            exact List.length_pos_of_mem hmem
          have hor := length_filter_or_add_and (List.finRange n) pL pR
          omega
        -- Also extract the two elements w1, w2 of bigW (since m4 = bigW.length = 2)
        have hbig_len : bigW.length = 2 := hm4_2
        cases hbig : bigW with
        | nil => rw [hbig] at hbig_len; simp at hbig_len
        | cons w1 rest =>
          cases rest with
          | nil => rw [hbig] at hbig_len; simp at hbig_len
          | cons w2 rest2 =>
            cases rest2 with
            | cons _ _ => rw [hbig] at hbig_len; simp at hbig_len
            | nil =>
              have hbig_nd : bigW.Nodup := List.Pairwise.filter _ hW.1
              rw [hbig] at hbig_nd
              have hw12_ne : w1 ≠ w2 := by
                have := (List.nodup_cons.mp hbig_nd).1
                intro heq; apply this; rw [heq]; exact List.mem_cons_self ..
              have hw1_mem : w1 ∈ bigW := by rw [hbig]; exact List.mem_cons_self ..
              have hw2_mem : w2 ∈ bigW := by rw [hbig]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
              have hw1W : w1 ∈ W := (List.mem_filter.mp hw1_mem).1
              have hw2W : w2 ∈ W := (List.mem_filter.mp hw2_mem).1
              have hg1_ge4 : 4 ≤ gapW W w1 := of_decide_eq_true (List.mem_filter.mp hw1_mem).2
              have hg2_ge4 : 4 ≤ gapW W w2 := of_decide_eq_true (List.mem_filter.mp hw2_mem).2
              have hB_eq : B_sum = (gapW W w1 - 3) + (gapW W w2 - 3) := by
                show (bigW.map (fun w => gapW W w - 3)).sum = _
                rw [hbig]; simp
              -- Helper: no element of bigW can have gapW ≥ 7 (i.e. L = gapW - 3 ≥ 4)!
              have hgap_le6 : ∀ w ∈ bigW, gapW W w ≤ 6 := by
                intro w hw
                by_cases hge7 : 7 ≤ gapW W w
                · exfalso
                  -- Let w_other be the other element of bigW
                  have hwp := List.mem_filter.mp hw
                  -- In w's uncovered interval, x0 = w + k + 4 and x3 = w + k + 7 cannot both be in W!
                  let x0 := addMod n w (k + 4)
                  let x1 := addMod n w (k + 5)
                  let x2 := addMod n w (k + 6)
                  let x3 := addMod n w (k + 7)
                  have hx_not_both : x0 ∉ W ∨ x3 ∉ W := by
                    by_cases h0 : x0 ∈ W
                    · by_cases h3 : x3 ∈ W
                      · exfalso
                        apply hno_dist3 x3 h3 x0 h0
                        unfold x3 x0
                        have heq : addMod n w (k + 7) = addMod n (addMod n w (k + 4)) 3 := by
                          rw [addMod_add]
                        rw [heq, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
                      · exact Or.inr h3
                    · exact Or.inl h0
                  -- Also x0, x1, x2, x3 all have isCov = false!
                  have hc0 : isCov x0 = false := huncov_gap w hwp.1 (by omega) 4 (by omega) (by omega)
                  have hc1 : isCov x1 = false := huncov_gap w hwp.1 (by omega) 5 (by omega) (by omega)
                  have hc2 : isCov x2 = false := huncov_gap w hwp.1 (by omega) 6 (by omega) (by omega)
                  have hc3 : isCov x3 = false := huncov_gap w hwp.1 (by omega) 7 (by omega) (by omega)
                  -- So the unique non-W vertex with isCov = false is either x0 or x3!
                  -- Hence x1, x2 ∈ W, AND either (x0 ∉ W ∧ x3 ∈ W) or (x3 ∉ W ∧ x0 ∈ W),
                  -- which means ONE of x0, x3 is NOT in B_int's interior... wait:
                  -- In fact, x0 ∉ W means x0 is the unique bad1 vertex, AND x0 ≠ nextFin n x for ALL x ∈ B_int
                  -- (because x0 is the FIRST vertex of w's interval, so x0 is NOT in B_int's nextFin image!)
                  -- Wait: if x0 ∉ W, then x0 is NOT nextFin n y for any y ∈ B_int!
                  -- Let's check: if x3 ∉ W, then x3 is NOT in B_int when gapW = 7, OR if gapW ≥ 8 then x1, x4 also can't both be in W!
                  by_cases hge8 : 8 ≤ gapW W w
                  · -- x0, x3 can't both be in W, AND x1, x4 can't both be in W!
                    let x4 := addMod n w (k + 8)
                    have hc4 : isCov x4 = false := huncov_gap w hwp.1 (by omega) 8 (by omega) (by omega)
                    have h14 : x1 ∉ W ∨ x4 ∉ W := by
                      by_cases h1 : x1 ∈ W
                      · by_cases h4 : x4 ∈ W
                        · exfalso; apply hno_dist3 x4 h4 x1 h1
                          have heq : x4 = addMod n x1 3 := by unfold x4 x1; rw [addMod_add]
                          rw [heq, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
                        · exact Or.inr h4
                      · exact Or.inl h1
                    rcases hx_not_both with h0 | h3 <;> rcases h14 with h1 | h4
                    · have := huncov_out_uniq x0 x1 h0 h1 hc0 hc1
                      have hsm := congrArg (fun z => subMod n z w) this
                      change subMod n (addMod n w (k + 4)) w = subMod n (addMod n w (k + 5)) w at hsm
                      rw [subMod_addMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                    · have := huncov_out_uniq x0 x4 h0 h4 hc0 hc4
                      have hsm := congrArg (fun z => subMod n z w) this
                      change subMod n (addMod n w (k + 4)) w = subMod n (addMod n w (k + 8)) w at hsm
                      rw [subMod_addMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                    · have := huncov_out_uniq x3 x1 h3 h1 hc3 hc1
                      have hsm := congrArg (fun z => subMod n z w) this
                      change subMod n (addMod n w (k + 7)) w = subMod n (addMod n w (k + 5)) w at hsm
                      rw [subMod_addMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                    · have := huncov_out_uniq x3 x4 h3 h4 hc3 hc4
                      have hsm := congrArg (fun z => subMod n z w) this
                      change subMod n (addMod n w (k + 7)) w = subMod n (addMod n w (k + 8)) w at hsm
                      rw [subMod_addMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                  · -- gapW W w = 7! Then either x0 ∉ W (so hbad2 = 0!) or x3 ∉ W (so hbad1 = 0!)
                    -- Either way, hbad1 + hbad2 ≤ 1, forcing m1 ≥ B_int.length - 1 = B_sum - 3 = m1 + 1, contradiction!
                    have hgw7 : gapW W w = 7 := by omega
                    rcases hx_not_both with h0 | h3
                    · -- x0 ∉ W, so for EVERY y ∈ B_int, nextFin n y ∈ W! (Because nextFin n y ≠ x0!)
                      have hbad2_0 : (B_int.filter (fun x => !decide (nextFin n x ∈ W))).length = 0 := by
                        cases hf : B_int.filter (fun x => !decide (nextFin n x ∈ W)) with
                        | nil => rfl
                        | cons y ys =>
                          exfalso
                          have hy : y ∈ B_int.filter (fun x => !decide (nextFin n x ∈ W)) := by
                            rw [hf]; exact List.mem_cons_self ..
                          rw [List.mem_filter] at hy
                          have hny_not : nextFin n y ∉ W := fun hm => by simp [hm] at hy
                          have hny_eq : nextFin n y = x0 :=
                            huncov_out_uniq (nextFin n y) x0 hny_not h0 (hB_int_uncov y hy.1).2 hc0
                          -- Show nextFin n y ∈ B_int_shifted cannot equal x0 = w + k + 4!
                          rw [List.mem_flatMap] at hy
                          rcases hy.1 with ⟨u, hu, huy⟩
                          rcases List.mem_map.mp huy with ⟨i, hi, hy_eq⟩
                          rw [List.mem_range] at hi
                          have hup := List.mem_filter.mp hu
                          have hny_u : addMod n u (k + 5 + i) = addMod n w (k + 4) := by
                            calc addMod n u (k + 5 + i)
                                = nextFin n (addMod n u (k + 4 + i)) := by rw [nextFin_eq_addMod, addMod_add]; congr 1; omega
                              _ = nextFin n y := by rw [hy_eq]
                              _ = x0 := hny_eq
                          have h1 : addMod n (addMod n u (5 + i)) k = addMod n (addMod n w 4) k := by
                            rw [addMod_add, addMod_add]
                            have ha : 5 + i + k = k + 5 + i := by omega
                            have hb : 4 + k = k + 4 := by omega
                            rw [ha, hb]; exact hny_u
                          have h2 := addMod_inj k h1
                          have hw_eq : w = addMod n u (1 + i) := by
                            apply addMod_inj 4
                            rw [addMod_add]
                            have : 1 + i + 4 = 5 + i := by omega
                            rw [this]; exact h2.symm
                          exact (gapW_spec hup.1).2.2.2 (1 + i) (by omega) (by omega) (hw_eq ▸ hwp.1)
                      omega
                    · -- x3 ∉ W, so for EVERY y ∈ B_int, y ∈ W! (Because y ≠ x3 since x3 = w + k + 7 is the END of w's interval!)
                      have hbad1_0 : (B_int.filter (fun x => !decide (x ∈ W))).length = 0 := by
                        cases hf : B_int.filter (fun x => !decide (x ∈ W)) with
                        | nil => rfl
                        | cons y ys =>
                          exfalso
                          have hy : y ∈ B_int.filter (fun x => !decide (x ∈ W)) := by
                            rw [hf]; exact List.mem_cons_self ..
                          rw [List.mem_filter] at hy
                          have hy_not : y ∉ W := fun hm => by simp [hm] at hy
                          have hy_eq_x3 : y = x3 :=
                            huncov_out_uniq y x3 hy_not h3 (hB_int_uncov y hy.1).1 hc3
                          rw [List.mem_flatMap] at hy
                          rcases hy.1 with ⟨u, hu, huy⟩
                          rcases List.mem_map.mp huy with ⟨i, hi, hy_u⟩
                          rw [List.mem_range] at hi
                          have hup := List.mem_filter.mp hu
                          have huw : addMod n u (k + 4 + i) = addMod n w (k + 7) := hy_u.trans hy_eq_x3
                          have h1 : addMod n (addMod n u (4 + i)) k = addMod n (addMod n w 7) k := by
                            rw [addMod_add, addMod_add]
                            have ha : 4 + i + k = k + 4 + i := by omega
                            have hb : 7 + k = k + 7 := by omega
                            rw [ha, hb]; exact huw
                          have h2 := addMod_inj k h1
                          by_cases hu_eq_w : u = w
                          · subst hu_eq_w
                            have hsm := congrArg (fun z => subMod n z u) h2
                            simp only [subMod_addMod_self] at hsm
                            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                          · -- u ≠ w: if 4 + i < 7 then u = w + (3 - i) ∈ W with 1 ≤ 3 - i < 7 = gapW W w!
                            -- if 7 < 4 + i then w = u + (i - 3) ∈ W with 1 ≤ i - 3 < gapW W u!
                            by_cases hilt : 4 + i < 7
                            · have hu_w : u = addMod n w (7 - (4 + i)) := by
                                apply addMod_inj (4 + i)
                                rw [addMod_add]
                                have : 7 - (4 + i) + (4 + i) = 7 := by omega
                                rw [this]; exact h2
                              exact (gapW_spec hwp.1).2.2.2 (7 - (4 + i)) (by omega) (by omega) (hu_w ▸ hup.1)
                            · have higt : 7 < 4 + i := by
                                by_cases heq' : 4 + i = 7
                                · rw [heq'] at h2; exact absurd (addMod_inj 7 h2) hu_eq_w
                                · omega
                              have hw_u : w = addMod n u (4 + i - 7) := by
                                apply addMod_inj 7
                                rw [addMod_add]
                                have : 4 + i - 7 + 7 = 4 + i := by omega
                                rw [this]; exact h2.symm
                              exact (gapW_spec hup.1).2.2.2 (4 + i - 7) (by omega) (by omega) (hw_u ▸ hwp.1)
                      omega
                · omega
              have hg1_le6 : gapW W w1 ≤ 6 := hgap_le6 w1 hw1_mem
              have hg2_le6 : gapW W w2 ≤ 6 := hgap_le6 w2 hw2_mem
              -- Also neither gapW W w1 = 5 nor gapW W w2 = 5 when the other is 5 (that's (2,2) => m1 = 0, impossible!)
              -- In fact, m1 = B_sum - 4 = gapW W w1 + gapW W w2 - 10, so gapW W w1 + gapW W w2 ≥ 10!
              -- And every gapW W w ∈ {1, 2, 4, 5, 6}, with m1 ≤ 2!
              -- Crucial helper: no 1-gap can be adjacent to a 2-gap (would give subMod = 3)!
              have hno_12 : ∀ u ∈ W, gapW W u = 1 → gapW W (addMod n u 1) ≠ 2 := by
                intro u hu hg1 hg2
                have hu1 : addMod n u 1 ∈ W := hg1 ▸ (gapW_spec hu).2.2.1
                have hu3 : addMod n u 3 ∈ W := by
                  have h := hg2 ▸ (gapW_spec hu1).2.2.1
                  rw [addMod_add] at h; exact h
                apply hno_dist3 (addMod n u 3) hu3 u hu
                rw [subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
              have hno_21 : ∀ u ∈ W, gapW W u = 2 → gapW W (addMod n u 2) ≠ 1 := by
                intro u hu hg2 hg1
                have hu2 : addMod n u 2 ∈ W := hg2 ▸ (gapW_spec hu).2.2.1
                have hu3 : addMod n u 3 ∈ W := by
                  have h := hg1 ▸ (gapW_spec hu2).2.2.1
                  rw [addMod_add] at h; exact h
                apply hno_dist3 (addMod n u 3) hu3 u hu
                rw [subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
              have hno_111 : ∀ u ∈ W, gapW W u = 1 → gapW W (addMod n u 1) = 1 →
                  gapW W (addMod n u 2) ≠ 1 := by
                intro u hu hg1 hg2 hg3
                have hu1 : addMod n u 1 ∈ W := hg1 ▸ (gapW_spec hu).2.2.1
                have hu2 : addMod n u 2 ∈ W := by
                  have h := hg2 ▸ (gapW_spec hu1).2.2.1; rw [addMod_add] at h; exact h
                have hu3 : addMod n u 3 ∈ W := by
                  have h := hg3 ▸ (gapW_spec hu2).2.2.1; rw [addMod_add] at h; exact h
                apply hno_dist3 (addMod n u 3) hu3 u hu
                rw [subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
              -- Also: every vertex u ∈ W has gapW W u ∈ {1, 2} or u ∈ {w1, w2}!
              have hgap_cases : ∀ u ∈ W, gapW W u = 1 ∨ gapW W u = 2 ∨ u = w1 ∨ u = w2 := by
                intro u hu
                by_cases h1 : gapW W u = 1
                · exact Or.inl h1
                · by_cases h2 : gapW W u = 2
                  · exact Or.inr (Or.inl h2)
                  · by_cases h3 : gapW W u = 3
                    · exfalso
                      have hm : u ∈ W.filter (fun w => decide (gapW W w = 3)) :=
                        List.mem_filter.mpr ⟨hu, decide_eq_true h3⟩
                      have hpos := List.length_pos_of_mem hm
                      change m3 = 0 at hm3_0; omega
                    · have h4 : 4 ≤ gapW W u := by have := (gapW_spec hu).1; omega
                      have hmb : u ∈ bigW := List.mem_filter.mpr ⟨hu, decide_eq_true h4⟩
                      rw [hbig] at hmb
                      rcases List.mem_cons.mp hmb with rfl | hmb'
                      · exact Or.inr (Or.inr (Or.inl rfl))
                      · have : u = w2 := by simpa using hmb'
                        exact Or.inr (Or.inr (Or.inr this))
              -- Now split on m1 ∈ {0, 1, 2}!
              -- Case A: m1 = 0 (so (gapW w1, gapW w2) ∈ {(5,5), (6,4), (4,6)})
              by_cases hm1_0 : m1 = 0
              · -- First rule out (5, 5): B has {w1+12, w1+13} and {w2+12, w2+13}; at least one pair is both in W => m1 ≥ 1!
                by_cases h55 : gapW W w1 = 5 ∧ gapW W w2 = 5
                · have h12_1 : isCov (addMod n w1 12) = false := by
                    have h := huncov_gap w1 hw1W (by omega) 4 (by omega) (by omega); rwa [hk8] at h
                  have h13_1 : isCov (addMod n w1 13) = false := by
                    have h := huncov_gap w1 hw1W (by omega) 5 (by omega) (by omega); rwa [hk8] at h
                  have h12_2 : isCov (addMod n w2 12) = false := by
                    have h := huncov_gap w2 hw2W (by omega) 4 (by omega) (by omega); rwa [hk8] at h
                  have h13_2 : isCov (addMod n w2 13) = false := by
                    have h := huncov_gap w2 hw2W (by omega) 5 (by omega) (by omega); rwa [hk8] at h
                  have hpair1 : addMod n w1 12 ∉ W ∨ addMod n w1 13 ∉ W := by
                    by_cases ha : addMod n w1 12 ∈ W
                    · by_cases hb : addMod n w1 13 ∈ W
                      · exfalso
                        have hg1 : gapW W (addMod n w1 12) = 1 := by
                          have h1 := (gapW_spec ha).1
                          have h2 := gapW_le_of_mem ha (t := 1) (by omega) (by rw [addMod_add]; exact hb)
                          omega
                        have hm : addMod n w1 12 ∈ W.filter (fun w => decide (gapW W w = 1)) :=
                          List.mem_filter.mpr ⟨ha, decide_eq_true hg1⟩
                        have hpos := List.length_pos_of_mem hm
                        change m1 = 0 at hm1_0; omega
                      · exact Or.inr hb
                    · exact Or.inl ha
                  have hpair2 : addMod n w2 12 ∉ W ∨ addMod n w2 13 ∉ W := by
                    by_cases ha : addMod n w2 12 ∈ W
                    · by_cases hb : addMod n w2 13 ∈ W
                      · exfalso
                        have hg1 : gapW W (addMod n w2 12) = 1 := by
                          have h1 := (gapW_spec ha).1
                          have h2 := gapW_le_of_mem ha (t := 1) (by omega) (by rw [addMod_add]; exact hb)
                          omega
                        have hm : addMod n w2 12 ∈ W.filter (fun w => decide (gapW W w = 1)) :=
                          List.mem_filter.mpr ⟨ha, decide_eq_true hg1⟩
                        have hpos := List.length_pos_of_mem hm
                        change m1 = 0 at hm1_0; omega
                      · exact Or.inr hb
                    · exact Or.inl ha
                  -- Two distinct non-W vertices with isCov = false!
                  -- Check that {w1+12, w1+13} and {w2+12, w2+13} are disjoint (since w1 ≠ w2 and neither has gap 1!)
                  have hdisj_12 : ∀ a b : Nat, a ∈ [12, 13] → b ∈ [12, 13] →
                      addMod n w1 a ≠ addMod n w2 b := by
                    intro a b ha hb heq
                    have hne1 : ∀ u ∈ W, gapW W u ≠ 1 := by
                      intro u hu hg1
                      have hm : u ∈ W.filter (fun w => decide (gapW W w = 1)) :=
                        List.mem_filter.mpr ⟨hu, decide_eq_true hg1⟩
                      have hpos := List.length_pos_of_mem hm
                      change m1 = 0 at hm1_0; omega
                    rcases List.mem_cons.mp ha with rfl | ha' <;>
                    rcases List.mem_cons.mp hb with rfl | hb'
                    · exact hw12_ne (addMod_inj 12 heq)
                    · have hb13 : b = 13 := by simpa using hb'
                      subst hb13
                      have hw1_eq : w1 = addMod n w2 1 := by
                        apply addMod_inj 12; rw [addMod_add]; exact heq
                      exact hne1 w2 hw2W (by
                        have h1 := (gapW_spec hw2W).1
                        have h2 := gapW_le_of_mem hw2W (t := 1) (by omega) (hw1_eq ▸ hw1W); omega)
                    · have ha13 : a = 13 := by simpa using ha'
                      subst ha13
                      have hw2_eq : w2 = addMod n w1 1 := by
                        apply addMod_inj 12; rw [addMod_add]; exact heq.symm
                      exact hne1 w1 hw1W (by
                        have h1 := (gapW_spec hw1W).1
                        have h2 := gapW_le_of_mem hw1W (t := 1) (by omega) (hw2_eq ▸ hw2W); omega)
                    · have ha13 : a = 13 := by simpa using ha'
                      have hb13 : b = 13 := by simpa using hb'
                      subst ha13; subst hb13
                      exact hw12_ne (addMod_inj 13 heq)
                  rcases hpair1 with h1 | h1 <;> rcases hpair2 with h2 | h2
                  · exact hdisj_12 12 12 (by simp) (by simp) (huncov_out_uniq _ _ h1 h2 h12_1 h12_2)
                  · exact hdisj_12 12 13 (by simp) (by simp) (huncov_out_uniq _ _ h1 h2 h12_1 h13_2)
                  · exact hdisj_12 13 12 (by simp) (by simp) (huncov_out_uniq _ _ h1 h2 h13_1 h12_2)
                  · exact hdisj_12 13 13 (by simp) (by simp) (huncov_out_uniq _ _ h1 h2 h13_1 h13_2)
                · -- Now (gapW w1, gapW w2) ∈ {(6, 4), (4, 6)}! Let u6 have gap 6, u4 have gap 4.
                  -- Every vertex of W has even gap (2, 4, or 6), so all vertices of W have the SAME parity!
                  have hall_even_gap : ∀ u ∈ W, gapW W u % 2 = 0 := by
                    intro u hu
                    rcases hgap_cases u hu with h1 | h2 | rfl | rfl
                    · exfalso
                      have hm : u ∈ W.filter (fun w => decide (gapW W w = 1)) :=
                        List.mem_filter.mpr ⟨hu, decide_eq_true h1⟩
                      have hpos := List.length_pos_of_mem hm
                      change m1 = 0 at hm1_0; omega
                    · omega
                    · omega
                    · omega
                  -- Obtain u6, u4 with gap 6 and gap 4
                  have hex64 : ∃ u6 ∈ W, ∃ u4 ∈ W, gapW W u6 = 6 ∧ gapW W u4 = 4 := by
                    by_cases hg16 : gapW W w1 = 6
                    · exact ⟨w1, hw1W, w2, hw2W, hg16, by omega⟩
                    · exact ⟨w2, hw2W, w1, hw1W, by omega, by omega⟩
                  rcases hex64 with ⟨u6, hu6W, u4, hu4W, hgu6, hgu4⟩
                  -- All vertices of W have the same parity as u6!
                  -- Proof: starting from u6, walking step-by-step by gapW visits every vertex of W (or simpler:
                  -- for any v ∈ W, subMod 20 v u6 is a sum of gaps, wait: even simpler, prove by strong induction
                  -- on subMod 20 v u6 that subMod 20 v u6 % 2 = 0!)
                  have hsame_parity : ∀ v ∈ W, subMod n v u6 % 2 = 0 := by
                    intro v hv
                    suffices ∀ d : Nat, ∀ x : Fin n, x ∈ W → subMod n x u6 = d → d % 2 = 0 by
                      exact this (subMod n v u6) v hv rfl
                    intro d
                    induction d using Nat.strongRecOn with
                    | ind d ih =>
                      intro x hx hd
                      by_cases hd0 : d = 0
                      · omega
                      · -- Find the previous element of W before x? Or start from u6:
                        -- Since u6 ∈ W and x = addMod n u6 d ∈ W, either d = gapW W u6 or there is a vertex
                        -- strictly between u6 and x? Better: prove ∀ d, addMod n u6 d ∈ W → d < 20 → d % 2 = 0
                        -- by induction on d: if d = 0 done; else take largest d' < d with addMod n u6 d' ∈ W;
                        -- then gapW W (addMod n u6 d') = d - d', which is even!
                        -- Let's find the largest d' < d with addMod n u6 d' ∈ W!
                        have hex_prev : ∃ d', d' < d ∧ addMod n u6 d' ∈ W ∧
                            ∀ e, d' < e → e < d → addMod n u6 e ∉ W := by
                          -- Since 0 < d and addMod n u6 0 = u6 ∈ W, take max of {e < d : addMod n u6 e ∈ W}
                          let S := (List.range d).filter (fun e => decide (addMod n u6 e ∈ W))
                          have h0_mem : 0 ∈ S := by
                            rw [List.mem_filter, List.mem_range]
                            exact ⟨by omega, decide_eq_true (by rw [addMod_zero]; exact hu6W)⟩
                          -- Find max element of S
                          have hmax_ex : ∀ L : List Nat, L ≠ [] → ∃ m ∈ L, ∀ y ∈ L, y ≤ m := by
                            intro L hL
                            induction L with
                            | nil => exact absurd rfl hL
                            | cons a as iha =>
                              cases as with
                              | nil =>
                                refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
                                have hya : y = a := by simpa using hy
                                omega
                              | cons b bs =>
                                rcases iha (by simp) with ⟨m0, hm0, hmax0⟩
                                by_cases ha : m0 ≤ a
                                · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
                                  rcases List.mem_cons.mp hy with rfl | hy'
                                  · exact Nat.le_refl _
                                  · exact Nat.le_trans (hmax0 y hy') ha
                                · refine ⟨m0, List.mem_cons_of_mem a hm0, fun y hy => ?_⟩
                                  rcases List.mem_cons.mp hy with rfl | hy'
                                  · omega
                                  · exact hmax0 y hy'
                          have hS_ne : S ≠ [] := fun h => by rw [h] at h0_mem; exact absurd h0_mem List.not_mem_nil
                          rcases hmax_ex S hS_ne with ⟨d', hd'S, hd'max⟩
                          rw [List.mem_filter, List.mem_range] at hd'S
                          refine ⟨d', hd'S.1, of_decide_eq_true hd'S.2, ?_⟩
                          intro e h1 h2 heW
                          have heS : e ∈ S := List.mem_filter.mpr ⟨List.mem_range.mpr h2, decide_eq_true heW⟩
                          have := hd'max e heS; omega
                        rcases hex_prev with ⟨d', hd'lt, hd'W, hno_between⟩
                        have hd'_even : d' % 2 = 0 := by
                          have hlt_n : d' < n := by have := subMod_lt x u6; omega
                          exact ih d' hd'lt (addMod n u6 d') hd'W
                            (by rw [subMod_addMod_self, Nat.mod_eq_of_lt hlt_n])
                        have hgap_eq : gapW W (addMod n u6 d') = d - d' := by
                          have hmem_x : addMod n (addMod n u6 d') (d - d') ∈ W := by
                            rw [addMod_add]
                            have : d' + (d - d') = d := by omega
                            rw [this, ← hd, addMod_subMod]; exact hx
                          have hle := gapW_le_of_mem hd'W (t := d - d') (by omega) hmem_x
                          by_cases hlt : gapW W (addMod n u6 d') < d - d'
                          · exfalso
                            have hm := (gapW_spec hd'W).2.2.1
                            rw [addMod_add] at hm
                            exact hno_between (d' + gapW W (addMod n u6 d')) (by have := (gapW_spec hd'W).1; omega) (by omega) hm
                          · omega
                        have hge := hall_even_gap (addMod n u6 d') hd'W
                        omega
                  -- Every odd offset from u6 is NOT in W!
                  have hodd_notW : ∀ s : Nat, s % 2 = 1 → addMod n u6 s ∉ W := by
                    intro s hs hm
                    have hp := hsame_parity _ hm
                    rw [subMod_addMod_self, hn20] at hp
                    omega
                  -- Key fact for any u ∈ W with gapW W u ≥ 4:
                  -- (i) u + 10 ∉ E_W (since u + 2 ∉ W and u - 1 ∉ W), so u + 10 ∈ W (since u + 11 ∉ W)!
                  -- (ii) u - 2 ∈ W (else u + 9 ∉ E_W, so firstJump(u+9) = firstJump(u+11) with both ∉ W)!
                  have hbig_props : ∀ u ∈ W, 4 ≤ gapW W u →
                      addMod n u 10 ∈ W ∧ addMod n u 18 ∈ W := by
                    intro u hu hgu
                    have hu_even : subMod n u u6 % 2 = 0 := hsame_parity u hu
                    have hodd_u : ∀ s : Nat, s % 2 = 1 → addMod n u s ∉ W := by
                      intro s hs hm
                      have hp := hsame_parity _ hm
                      rw [subMod_addMod_left] at hp
                      have hmod : (subMod n u u6 + s) % n = (subMod n u u6 + s) % 20 :=
                        congrArg ((subMod n u u6 + s) % ·) hn20
                      rw [hmod] at hp
                      omega
                    -- Show u + 10 ∉ E_W
                    have h10_notE : isJumpSet n k W (addMod n u 10) = false := by
                      cases hj : isJumpSet n k W (addMod n u 10)
                      · rfl
                      · exfalso
                        rcases List.any_eq_true.mp hj with ⟨v, hvW, hjv⟩
                        rcases (hjump_w v _).mp hjv with hL | hR
                        · -- u + 10 = v + 8 => v = u + 2 ∈ W, contradicting gapW W u ≥ 4!
                          have hv_eq : v = addMod n u 2 := by
                            apply addMod_inj 8; rw [addMod_add]; rw [hk8] at hL; exact hL.symm
                          exact (gapW_spec hu).2.2.2 2 (by omega) (by omega) (hv_eq ▸ hvW)
                        · -- u + 10 = v + 11 => v = u + 19 (odd offset!), contradicting hodd_u!
                          have hv_eq : v = addMod n u 19 := by
                            apply addMod_inj 11
                            rw [addMod_add]
                            have h1 : addMod n u (19 + 11) = addMod n u 10 := by
                              rw [← addMod_mod, ← addMod_mod u 10]; congr 1; rw [hn20]
                            rw [h1]; rw [hk8] at hR; exact hR.symm
                          exact hodd_u 19 (by omega) (hv_eq ▸ hvW)

                    have h10_inW : addMod n u 10 ∈ W := by
                      by_cases h10 : addMod n u 10 ∈ W
                      · exact h10
                      · exfalso
                        have h11 : addMod n u 11 ∉ W := hodd_u 11 (by omega)
                        have heq : addMod n u 10 = addMod n u 11 := by
                          apply hW.2
                          intro w hw
                          have hne10 : addMod n u 10 ≠ w := fun h => h10 (h ▸ hw)
                          have hne11 : addMod n u 11 ≠ w := fun h => h11 (h ▸ hw)
                          rw [← clippedDist_eq_distCK_of_ne (by omega) hne10,
                              ← clippedDist_eq_distCK_of_ne (by omega) hne11]
                          have hnj : isJump n k w (addMod n u 10) = false := by
                            cases hjw : isJump n k w (addMod n u 10)
                            · rfl
                            · exfalso
                              have : isJumpSet n k W (addMod n u 10) = true := by
                                unfold isJumpSet; rw [List.any_eq_true]; exact ⟨w, hw, hjw⟩
                              rw [this] at h10_notE; cases h10_notE
                          have hstep : clippedDist n k (addMod n u 10) w =
                              clippedDist n k (nextFin n (addMod n u 10)) w :=
                            Classical.not_not.mp (of_decide_eq_false hnj)
                          rw [nextFin_eq_addMod, addMod_add] at hstep
                          exact hstep
                        have hsm := congrArg (fun z => subMod n z u) heq
                        simp only [subMod_addMod_self] at hsm
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                    have h18_inW : addMod n u 18 ∈ W := by
                      by_cases h18 : addMod n u 18 ∈ W
                      · exact h18
                      · exfalso
                        -- Then u + 9 ∉ E_W too!
                        have h9_notE : isJumpSet n k W (addMod n u 9) = false := by
                          cases hj : isJumpSet n k W (addMod n u 9)
                          · rfl
                          · exfalso
                            rcases List.any_eq_true.mp hj with ⟨v, hvW, hjv⟩
                            rcases (hjump_w v _).mp hjv with hL | hR
                            · have hv_eq : v = addMod n u 1 := by
                                apply addMod_inj 8; rw [addMod_add]; rw [hk8] at hL; exact hL.symm
                              exact (gapW_spec hu).2.2.2 1 (by omega) (by omega) (hv_eq ▸ hvW)
                            · have hv_eq : v = addMod n u 18 := by
                                apply addMod_inj 11
                                rw [addMod_add]
                                have h1 : addMod n u (18 + 11) = addMod n u 9 := by
                                  rw [← addMod_mod, ← addMod_mod u 9]; congr 1; rw [hn20]
                                rw [h1]; rw [hk8] at hR; exact hR.symm
                              exact h18 (hv_eq ▸ hvW)
                        -- Now u + 9 ∉ W and u + 11 ∉ W both have the same clippedDist (hence distCK!) to all w ∈ W!
                        have h9 : addMod n u 9 ∉ W := hodd_u 9 (by omega)
                        have h11 : addMod n u 11 ∉ W := hodd_u 11 (by omega)
                        have heq : addMod n u 9 = addMod n u 11 := by
                          apply hW.2
                          intro w hw
                          have hne9 : addMod n u 9 ≠ w := fun h => h9 (h ▸ hw)
                          have hne11 : addMod n u 11 ≠ w := fun h => h11 (h ▸ hw)
                          rw [← clippedDist_eq_distCK_of_ne (by omega) hne9,
                              ← clippedDist_eq_distCK_of_ne (by omega) hne11]
                          have hnj9 : isJump n k w (addMod n u 9) = false := by
                            cases hjw : isJump n k w (addMod n u 9)
                            · rfl
                            · exfalso
                              have : isJumpSet n k W (addMod n u 9) = true := by
                                unfold isJumpSet; rw [List.any_eq_true]; exact ⟨w, hw, hjw⟩
                              rw [this] at h9_notE; cases h9_notE
                          have hnj10 : isJump n k w (addMod n u 10) = false := by
                            cases hjw : isJump n k w (addMod n u 10)
                            · rfl
                            · exfalso
                              have : isJumpSet n k W (addMod n u 10) = true := by
                                unfold isJumpSet; rw [List.any_eq_true]; exact ⟨w, hw, hjw⟩
                              rw [this] at h10_notE; cases h10_notE
                          have hstep9 : clippedDist n k (addMod n u 9) w =
                              clippedDist n k (addMod n u 10) w := by
                            have h := Classical.not_not.mp (of_decide_eq_false hnj9)
                            rwa [nextFin_eq_addMod, addMod_add] at h
                          have hstep10 : clippedDist n k (addMod n u 10) w =
                              clippedDist n k (addMod n u 11) w := by
                            have h := Classical.not_not.mp (of_decide_eq_false hnj10)
                            rwa [nextFin_eq_addMod, addMod_add] at h
                          exact hstep9.trans hstep10
                        have hsm := congrArg (fun z => subMod n z u) heq
                        simp only [subMod_addMod_self] at hsm
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                    exact ⟨h10_inW, h18_inW⟩
                  -- Apply hbig_props to u6 (gap 6) and u4 (gap 4)!
                  rcases hbig_props u6 hu6W (by omega) with ⟨hu6_10, hu6_18⟩
                  rcases hbig_props u4 hu4W (by omega) with ⟨hu4_10, hu4_18⟩
                  have hu6_6 : addMod n u6 6 ∈ W := hgu6 ▸ (gapW_spec hu6W).2.2.1
                  -- Since u6 + 13 ∉ W (odd) has isCov = false, both u6 + 12 and u6 + 14 must be in W!
                  have hc13 : isCov (addMod n u6 13) = false := by
                    have h := huncov_gap u6 hu6W (by omega) 5 (by omega) (by omega); rwa [hk8] at h
                  have h13_not : addMod n u6 13 ∉ W := hodd_notW 13 (by omega)
                  have hu6_12 : addMod n u6 12 ∈ W := by
                    by_cases h12 : addMod n u6 12 ∈ W
                    · exact h12
                    · exfalso
                      have hc12 : isCov (addMod n u6 12) = false := by
                        have h := huncov_gap u6 hu6W (by omega) 4 (by omega) (by omega); rwa [hk8] at h
                      have heq := huncov_out_uniq _ _ h12 h13_not hc12 hc13
                      have hsm := congrArg (fun z => subMod n z u6) heq
                      simp only [subMod_addMod_self] at hsm
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                  have hu6_14 : addMod n u6 14 ∈ W := by
                    by_cases h14 : addMod n u6 14 ∈ W
                    · exact h14
                    · exfalso
                      have hc14 : isCov (addMod n u6 14) = false := by
                        have h := huncov_gap u6 hu6W (by omega) 6 (by omega) (by omega); rwa [hk8] at h
                      have heq := huncov_out_uniq _ _ h14 h13_not hc14 hc13
                      have hsm := congrArg (fun z => subMod n z u6) heq
                      simp only [subMod_addMod_self] at hsm
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                  -- Now u6 + {0, 6, 10, 12, 14, 18} are 6 distinct elements of W!
                  -- What is u4 = addMod n u6 d? d ∈ {0, 6, 8, 10, 12, 14, 16, 18} (since u4 ∈ W is even and 2,4 ∉ W)!
                  let d4 := subMod n u4 u6
                  have hd4_lt : d4 < 20 := by have := subMod_lt u4 u6; omega
                  have hd4_even : d4 % 2 = 0 := hsame_parity u4 hu4W
                  have hu4_eq : u4 = addMod n u6 d4 := (addMod_subMod u4 u6).symm
                  have hd4_ne0 : d4 ≠ 0 := by
                    intro h
                    have heq : u4 = u6 := by rw [hu4_eq, h, addMod_zero]
                    rw [heq] at hgu4; omega
                  have hd4_ne2 : d4 ≠ 2 := fun h => (gapW_spec hu6W).2.2.2 2 (by omega) (by omega) (by rw [← h, ← hu4_eq]; exact hu4W)
                  have hd4_ne4 : d4 ≠ 4 := fun h => (gapW_spec hu6W).2.2.2 4 (by omega) (by omega) (by rw [← h, ← hu4_eq]; exact hu4W)
                  -- d4 cannot be 6 (else u4 + 18 = u6 + 4 ∈ W, contradicting gapW W u6 = 6!)
                  have hd4_ne6 : d4 ≠ 6 := by
                    intro h
                    have h4W : addMod n u6 4 ∈ W := by
                      rw [hu4_eq, h, addMod_add] at hu4_18
                      have heq : addMod n u6 (6 + 18) = addMod n u6 4 := by
                        rw [← addMod_mod, ← addMod_mod u6 4]; congr 1; rw [hn20]
                      rwa [heq] at hu4_18
                    exact (gapW_spec hu6W).2.2.2 4 (by omega) (by omega) h4W
                  -- d4 cannot be 8 (else addMod u4 2 = u6 + 10 ∈ W, contradicting gapW W u4 = 4!)
                  have hd4_ne8 : d4 ≠ 8 := by
                    intro h
                    have h2W : addMod n u4 2 ∈ W := by
                      rw [hu4_eq, h, addMod_add]; exact hu6_10
                    exact (gapW_spec hu4W).2.2.2 2 (by omega) (by omega) h2W
                  -- d4 cannot be 10 (else u4 + 2 = u6 + 12 ∈ W!)
                  have hd4_ne10 : d4 ≠ 10 := by
                    intro h
                    have h2W : addMod n u4 2 ∈ W := by rw [hu4_eq, h, addMod_add]; exact hu6_12
                    exact (gapW_spec hu4W).2.2.2 2 (by omega) (by omega) h2W
                  -- d4 cannot be 12 (else u4 + 2 = u6 + 14 ∈ W!)
                  have hd4_ne12 : d4 ≠ 12 := by
                    intro h
                    have h2W : addMod n u4 2 ∈ W := by rw [hu4_eq, h, addMod_add]; exact hu6_14
                    exact (gapW_spec hu4W).2.2.2 2 (by omega) (by omega) h2W
                  -- d4 cannot be 14 (else u4 + 10 = u6 + 4 ∈ W!)
                  have hd4_ne14 : d4 ≠ 14 := by
                    intro h
                    have h4W : addMod n u6 4 ∈ W := by
                      rw [hu4_eq, h, addMod_add] at hu4_10
                      have heq : addMod n u6 (14 + 10) = addMod n u6 4 := by
                        rw [← addMod_mod, ← addMod_mod u6 4]; congr 1; rw [hn20]
                      rwa [heq] at hu4_10
                    exact (gapW_spec hu6W).2.2.2 4 (by omega) (by omega) h4W
                  -- d4 cannot be 16 (else u4 + 2 = u6 + 18 ∈ W!)
                  have hd4_ne16 : d4 ≠ 16 := by
                    intro h
                    have h2W : addMod n u4 2 ∈ W := by rw [hu4_eq, h, addMod_add]; exact hu6_18
                    exact (gapW_spec hu4W).2.2.2 2 (by omega) (by omega) h2W
                  -- d4 cannot be 18 (else u4 + 2 = u6 ∈ W!)
                  have hd4_ne18 : d4 ≠ 18 := by
                    intro h
                    have h2W : addMod n u4 2 ∈ W := by
                      rw [hu4_eq, h, addMod_add]
                      have heq : addMod n u6 (18 + 2) = u6 := by
                        have h20 : 18 + 2 = n := by omega
                        rw [h20, addMod_n]
                      rw [heq]; exact hu6W
                    exact (gapW_spec hu4W).2.2.2 2 (by omega) (by omega) h2W
                  omega
              · -- Case B: m1 ∈ {1, 2}!
                -- Pick a vertex u1 ∈ W with gapW W u1 = 1
                have hex_u1 : ∃ u1 ∈ W, gapW W u1 = 1 := by
                  cases hf : W.filter (fun w => decide (gapW W w = 1)) with
                  | nil => change (W.filter (fun w => decide (gapW W w = 1))).length ≠ 0 at hm1_0
                           rw [hf] at hm1_0; exact absurd rfl hm1_0
                  | cons u1 _ =>
                    have hm : u1 ∈ W.filter (fun w => decide (gapW W w = 1)) := by
                      rw [hf]; exact List.mem_cons_self ..
                    have hp := List.mem_filter.mp hm
                    exact ⟨u1, hp.1, of_decide_eq_true hp.2⟩
                rcases hex_u1 with ⟨u1, hu1W, hgu1⟩
                by_cases hm1_1 : m1 = 1
                · -- Case B1: m1 = 1, m2 = 4, gaps {6, 5, 2, 2, 2, 2, 1}!
                  -- The unique 1-gap u1 → u1+1 must have:
                  -- gapW W (u1 + 1) ≥ 4 (cannot be 1 since m1 = 1, cannot be 2 by hno_12, cannot be 3 since m3 = 0)
                  -- AND the previous vertex before u1 has gap ≥ 4 (cannot be 1 since m1 = 1, cannot be 2 by hno_21, cannot be 3)!
                  have hu1_1 : addMod n u1 1 ∈ W := hgu1 ▸ (gapW_spec hu1W).2.2.1
                  have hnext_big : 4 ≤ gapW W (addMod n u1 1) := by
                    rcases hgap_cases (addMod n u1 1) hu1_1 with h1 | h2 | h3 | h4
                    · exfalso
                      -- u1 and u1 + 1 are two distinct vertices with gap 1, contradicting m1 = 1!
                      have hne_u : u1 ≠ addMod n u1 1 := by
                        intro heq
                        have hsm := congrArg (fun z => subMod n z u1) heq
                        rw [subMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
                      have h2le : 2 ≤ m1 := by
                        have hle : [u1, addMod n u1 1].length ≤
                            (W.filter (fun w => decide (gapW W w = 1))).length := by
                          apply length_le_of_inj _ _ id (by simp [hne_u])
                          · intro x hx
                            rcases List.mem_cons.mp hx with rfl | hx'
                            · exact List.mem_filter.mpr ⟨hu1W, decide_eq_true hgu1⟩
                            · have : x = addMod n u1 1 := by simpa using hx'
                              rw [this]; exact List.mem_filter.mpr ⟨hu1_1, decide_eq_true h1⟩
                          · intro x _ y _ h; exact h
                        simpa using hle
                      omega
                    · exact absurd h2 (hno_12 u1 hu1W hgu1)
                    · rw [h3]; exact hg1_ge4
                    · rw [h4]; exact hg2_ge4
                  -- Find which of w1, w2 is addMod n u1 1, and the other is the predecessor of u1!
                  -- Let u_next = addMod n u1 1 (one of w1, w2) and u_prev = the other of w1, w2.
                  -- First show u_prev + gapW W u_prev = u1 (because every vertex v with v + gapW W v = u1 must have gap ≥ 4)!
                  have hpred_ex : ∃ u_prev ∈ bigW, addMod n u_prev (gapW W u_prev) = u1 := by
                    -- There exists some v ∈ W with addMod n v (gapW W v) = u1 (take v maximizing subMod u1 v, i.e. minimizing subMod v u1? No, minimizing subMod u1 v > 0!)
                    have hex_v : ∃ v ∈ W, addMod n v (gapW W v) = u1 := by
                      -- Use the fact that u1 = addMod n v (gapW W v) where v is the vertex of W maximizing subMod n v u1!
                      let W_ne := W.filter (fun v => decide (v ≠ u1))
                      have hWne_ne : W_ne ≠ [] := by
                        intro hemp
                        have hm : addMod n u1 1 ∈ W_ne := by
                          rw [List.mem_filter]
                          refine ⟨hu1_1, decide_eq_true ?_⟩
                          intro heq
                          have hsm := congrArg (fun z => subMod n z u1) heq
                          rw [subMod_addMod_self, subMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
                        rw [hemp] at hm; exact absurd hm List.not_mem_nil
                      have hmin_ex : ∀ L : List (Fin n), L ≠ [] →
                          ∃ v ∈ L, ∀ y ∈ L, subMod n u1 v ≤ subMod n u1 y := by
                        intro L hL
                        induction L with
                        | nil => exact absurd rfl hL
                        | cons a as iha =>
                          cases as with
                          | nil =>
                            refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
                            have hya : y = a := by simpa using hy
                            rw [hya]; exact Nat.le_refl _
                          | cons b bs =>
                            rcases iha (by simp) with ⟨v0, hv0, hmin0⟩
                            by_cases ha : subMod n u1 a ≤ subMod n u1 v0
                            · refine ⟨a, List.mem_cons_self .., fun y hy => ?_⟩
                              rcases List.mem_cons.mp hy with rfl | hy'
                              · exact Nat.le_refl _
                              · exact Nat.le_trans ha (hmin0 y hy')
                            · refine ⟨v0, List.mem_cons_of_mem a hv0, fun y hy => ?_⟩
                              rcases List.mem_cons.mp hy with rfl | hy'
                              · omega
                              · exact hmin0 y hy'
                      rcases hmin_ex W_ne hWne_ne with ⟨v, hv_ne, hv_min⟩
                      have hvW : v ∈ W := (List.mem_filter.mp hv_ne).1
                      have hv_neq : v ≠ u1 := of_decide_eq_true (List.mem_filter.mp hv_ne).2
                      have hsm_pos : 1 ≤ subMod n u1 v := by
                        by_cases h0 : subMod n u1 v = 0
                        · exact absurd ((subMod_eq_zero_iff u1 v).mp h0).symm hv_neq
                        · omega
                      refine ⟨v, hvW, ?_⟩
                      have hgap_eq : gapW W v = subMod n u1 v := by
                        have hle := gapW_le_of_mem hvW hsm_pos (by rw [addMod_subMod]; exact hu1W)
                        by_cases hlt : gapW W v < subMod n u1 v
                        · exfalso
                          let v' := addMod n v (gapW W v)
                          have hv'W : v' ∈ W := (gapW_spec hvW).2.2.1
                          have hv'_neq : v' ≠ u1 := by
                            intro heq
                            have hsm := congrArg (fun z => subMod n z v) heq
                            rw [subMod_addMod_self, Nat.mod_eq_of_lt (by have := (gapW_spec hvW).2.1; have := subMod_lt u1 v; omega)] at hsm
                            omega
                          have hv'_mem : v' ∈ W_ne := List.mem_filter.mpr ⟨hv'W, decide_eq_true hv'_neq⟩
                          have hsm' : subMod n u1 v' = subMod n u1 v - gapW W v := by
                            have hu_eq : u1 = addMod n v' (subMod n u1 v - gapW W v) := by
                              unfold v'; rw [addMod_add]
                              have : gapW W v + (subMod n u1 v - gapW W v) = subMod n u1 v := by omega
                              rw [this, addMod_subMod]
                            calc subMod n u1 v'
                                = subMod n (addMod n v' (subMod n u1 v - gapW W v)) v' := congrArg (fun z => subMod n z v') hu_eq
                              _ = (subMod n u1 v - gapW W v) % n := subMod_addMod_self ..
                              _ = subMod n u1 v - gapW W v := Nat.mod_eq_of_lt (by have := subMod_lt u1 v; omega)
                          have := hv_min v' hv'_mem
                          have := (gapW_spec hvW).1
                          omega
                        · omega
                      rw [hgap_eq, addMod_subMod]
                    rcases hex_v with ⟨v, hvW, hv_next⟩
                    refine ⟨v, List.mem_filter.mpr ⟨hvW, decide_eq_true ?_⟩, hv_next⟩
                    rcases hgap_cases v hvW with h1 | h2 | rfl | rfl
                    · exfalso
                      have hne_vu : v ≠ u1 := by
                        intro heq; subst heq; rw [h1] at hv_next
                        have hsm := congrArg (fun z => subMod n z v) hv_next
                        rw [subMod_addMod_self, subMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
                      have h2le : 2 ≤ m1 := by
                        have hle : [v, u1].length ≤ (W.filter (fun w => decide (gapW W w = 1))).length := by
                          apply length_le_of_inj _ _ id (by simp [hne_vu])
                          · intro x hx
                            rcases List.mem_cons.mp hx with rfl | hx'
                            · exact List.mem_filter.mpr ⟨hvW, decide_eq_true h1⟩
                            · have hxu : x = u1 := by simpa using hx'
                              rw [hxu]
                              exact List.mem_filter.mpr ⟨hu1W, decide_eq_true hgu1⟩
                          · intro x _ y _ h; exact h
                        simpa using hle
                      omega
                    · exfalso
                      rw [h2] at hv_next
                      exact hno_21 v hvW h2 (hv_next.symm ▸ hgu1)
                    · exact hg1_ge4
                    · exact hg2_ge4
                  rcases hpred_ex with ⟨u_prev, hu_prev_big, hu_prev_next⟩
                  -- Now u_prev and u_next = addMod n u1 1 are the TWO elements of bigW, with gaps 6 and 5!
                  -- Their sum of gaps is 11, so starting from u_prev:
                  -- u_prev + g_prev = u1, u1 + 1 = u_next, u_next + g_next = u_prev + 12!
                  -- And the remaining 4 gaps are ALL 2, so the 4 remaining vertices of W are
                  -- u_prev + 12, u_prev + 14, u_prev + 16, u_prev + 18!
                  have hu_prev_W : u_prev ∈ W := (List.mem_filter.mp hu_prev_big).1
                  have hu_next_big : addMod n u1 1 ∈ bigW := List.mem_filter.mpr ⟨hu1_1, decide_eq_true hnext_big⟩
                  have hne_pn : u_prev ≠ addMod n u1 1 := by
                    intro heq
                    -- Then u_prev = u1 + 1, so gapW W (u1+1) = 19, impossible since ≤ 6!
                    have hsum1 : addMod n u1 (1 + gapW W u_prev) = u1 := by
                      rw [← addMod_add, ← heq]; exact hu_prev_next
                    have hsm := congrArg (fun z => subMod n z u1) hsum1
                    rw [subMod_addMod_self, subMod_self] at hsm
                    have hgp_le : gapW W u_prev ≤ 6 := hgap_le6 u_prev hu_prev_big
                    have hgp_ge : 4 ≤ gapW W u_prev := of_decide_eq_true (List.mem_filter.mp hu_prev_big).2
                    rw [Nat.mod_eq_of_lt (by omega)] at hsm; omega
                  have hg_sum11 : gapW W u_prev + gapW W (addMod n u1 1) = 11 := by
                    rw [hbig] at hu_prev_big hu_next_big
                    rcases List.mem_cons.mp hu_prev_big with rfl | hp' <;>
                    rcases List.mem_cons.mp hu_next_big with hq' | hq'
                    · exact absurd hq'.symm hne_pn
                    · have hq'' : addMod n u1 1 = w2 := by simpa using hq'
                      rw [hq'']; omega
                    · have hp'' : u_prev = w2 := by simpa using hp'
                      rw [hp'', hq']; omega
                    · have hp'' : u_prev = w2 := by simpa using hp'
                      have hq'' : addMod n u1 1 = w2 := by simpa using hq'
                      exact absurd (hp''.trans hq''.symm) hne_pn
                  -- Now check u_prev + 13 ∉ W AND u_prev + 19 ∉ W BOTH have isCov = false!!
                  -- Wait: u_prev + 12 = u_next + g_next ∈ W! And u_prev + 13 ∉ W because gapW(u_prev + 12) = 2!
                  -- And u_prev + 19 ∉ W because u_prev + 18 + 2 = u_prev (or simply u_prev + 19 is in u_next's uncovered interval)!
                  -- Check u_prev + 13 ∈ u_prev's uncovered interval (offset 13 = k + 5 ≤ k + gapW u_prev since gapW ≥ 5!):
                  have hgp_ge5 : 5 ≤ gapW W u_prev := by
                    have := hgap_le6 (addMod n u1 1) hu_next_big; omega
                  have hgn_ge5 : 5 ≤ gapW W (addMod n u1 1) := by
                    have := hgap_le6 u_prev hu_prev_big; omega
                  have hc_13 : isCov (addMod n u_prev 13) = false := by
                    have h := huncov_gap u_prev hu_prev_W (by omega) 5 (by omega) (by omega)
                    rwa [hk8] at h
                  have hc_19 : isCov (addMod n (addMod n u1 1) (8 + gapW W (addMod n u1 1))) = false := by
                    have h := huncov_gap (addMod n u1 1) hu1_1 (by omega) (gapW W (addMod n u1 1)) (by omega) (by omega)
                    rwa [hk8] at h
                  -- Notice addMod n (addMod n u1 1) (8 + g_next) = addMod n u_prev (g_prev + 1 + 8 + g_next) = addMod n u_prev 20 = u_prev ∈ W!
                  -- Oops! Take 8 + g_next - 1 = 7 + g_next, which equals u_prev + 19!
                  have hc_19' : isCov (addMod n u_prev 19) = false := by
                    have h := huncov_gap (addMod n u1 1) hu1_1 (by omega) (gapW W (addMod n u1 1) - 1) (by omega) (by omega)
                    rw [hk8] at h
                    have heq : addMod n (addMod n u1 1) (8 + (gapW W (addMod n u1 1) - 1)) = addMod n u_prev 19 := by
                      have hstep : addMod n u1 1 = addMod n u_prev (gapW W u_prev + 1) := by
                        rw [← hu_prev_next, addMod_add]
                      calc addMod n (addMod n u1 1) (8 + (gapW W (addMod n u1 1) - 1))
                          = addMod n (addMod n u_prev (gapW W u_prev + 1)) (8 + (gapW W (addMod n u1 1) - 1)) := by rw [hstep]
                        _ = addMod n u_prev (gapW W u_prev + 1 + (8 + (gapW W (addMod n u1 1) - 1))) := addMod_add ..
                        _ = addMod n u_prev 19 := by congr 1; omega
                    rwa [heq] at h
                  -- Show u_prev + 13 ∉ W: u_prev + 12 = (u1 + 1) + g_next ∈ W, and its gap is 2 (since ≠ u1, ≠ u_prev, ≠ u1+1)!
                  have hu12_W : addMod n u_prev 12 ∈ W := by
                    have hm := (gapW_spec hu1_1).2.2.1
                    have heq : addMod n (addMod n u1 1) (gapW W (addMod n u1 1)) = addMod n u_prev 12 := by
                      have hstep : addMod n u1 1 = addMod n u_prev (gapW W u_prev + 1) := by
                        rw [← hu_prev_next, addMod_add]
                      calc addMod n (addMod n u1 1) (gapW W (addMod n u1 1))
                          = addMod n (addMod n u_prev (gapW W u_prev + 1)) (gapW W (addMod n u1 1)) := by rw [hstep]
                        _ = addMod n u_prev (gapW W u_prev + 1 + gapW W (addMod n u1 1)) := addMod_add ..
                        _ = addMod n u_prev 12 := by congr 1; omega
                    rwa [heq] at hm
                  have hu12_gap2 : gapW W (addMod n u_prev 12) = 2 := by
                    rcases hgap_cases (addMod n u_prev 12) hu12_W with h1 | h2 | h3 | h4
                    · exfalso
                      -- Cannot be u1 (since subMod (u_prev+12) u_prev = 12 ≠ gapW u_prev ≤ 6)
                      have hne1 : addMod n u_prev 12 ≠ u1 := by
                        intro heq
                        rw [← hu_prev_next] at heq
                        have hsm := congrArg (fun z => subMod n z u_prev) heq
                        simp only [subMod_addMod_self] at hsm
                        have := hgap_le6 u_prev hu_prev_big
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                      have h2le : 2 ≤ m1 := by
                        have hle : [addMod n u_prev 12, u1].length ≤
                            (W.filter (fun w => decide (gapW W w = 1))).length := by
                          apply length_le_of_inj _ _ id (by simp [hne1])
                          · intro x hx
                            rcases List.mem_cons.mp hx with rfl | hx'
                            · exact List.mem_filter.mpr ⟨hu12_W, decide_eq_true h1⟩
                            · have hxu : x = u1 := by simpa using hx'
                              rw [hxu]
                              exact List.mem_filter.mpr ⟨hu1W, decide_eq_true hgu1⟩
                          · intro x _ y _ h; exact h
                        simpa using hle
                      omega
                    · exact h2
                    · exfalso
                      have hgp6 := hgap_le6 u_prev hu_prev_big
                      have hne_p : addMod n u_prev 12 ≠ u_prev := by
                        intro h; have hsm := congrArg (fun z => subMod n z u_prev) h
                        rw [subMod_addMod_self, subMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
                      have hne_n : addMod n u_prev 12 ≠ addMod n u1 1 := by
                        intro h; rw [← hu_prev_next, addMod_add] at h
                        have hsm := congrArg (fun z => subMod n z u_prev) h
                        simp only [subMod_addMod_self] at hsm
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                      rw [hbig] at hu_prev_big hu_next_big
                      rcases List.mem_cons.mp hu_prev_big with hp | hp <;>
                      rcases List.mem_cons.mp hu_next_big with hq | hq
                      · exact hne_pn (hp.trans hq.symm)
                      · exact hne_p (h3.trans hp.symm)
                      · exact hne_n (h3.trans hq.symm)
                      · have hp' : u_prev = w2 := by simpa using hp
                        have hq' : addMod n u1 1 = w2 := by simpa using hq
                        exact hne_pn (hp'.trans hq'.symm)
                    · exfalso
                      have hne_p : addMod n u_prev 12 ≠ u_prev := by
                        intro h; have hsm := congrArg (fun z => subMod n z u_prev) h
                        rw [subMod_addMod_self, subMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
                      have hne_n : addMod n u_prev 12 ≠ addMod n u1 1 := by
                        intro h; rw [← hu_prev_next, addMod_add] at h
                        have hsm := congrArg (fun z => subMod n z u_prev) h
                        simp only [subMod_addMod_self] at hsm
                        have := hgap_le6 u_prev hu_prev_big
                        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                      rw [hbig] at hu_prev_big hu_next_big
                      rcases List.mem_cons.mp hu_prev_big with hp | hp <;>
                      rcases List.mem_cons.mp hu_next_big with hq | hq
                      · exact hne_pn (hp.trans hq.symm)
                      · have hq' : addMod n u1 1 = w2 := by simpa using hq
                        exact hne_n (h4.trans hq'.symm)
                      · have hp' : u_prev = w2 := by simpa using hp
                        exact hne_p (h4.trans hp'.symm)
                      · have hp' : u_prev = w2 := by simpa using hp
                        have hq' : addMod n u1 1 = w2 := by simpa using hq
                        exact hne_pn (hp'.trans hq'.symm)
                  have h13_notW : addMod n u_prev 13 ∉ W := by
                    have h := (gapW_spec hu12_W).2.2.2 1 (by omega) (by omega)
                    rwa [addMod_add] at h
                  -- Show u_prev + 19 ∉ W (else gapW W (u_prev + 19) = 1, contradicting m1 = 1 since u_prev + 19 ≠ u1!)
                  have h19_notW : addMod n u_prev 19 ∉ W := by
                    intro h19W
                    have hg19 : gapW W (addMod n u_prev 19) = 1 := by
                      have h1 := (gapW_spec h19W).1
                      have h2 := gapW_le_of_mem h19W (t := 1) (by omega) (by
                        rw [addMod_add]
                        have heq20 : addMod n u_prev (19 + 1) = u_prev := by
                          have h20 : 19 + 1 = n := by omega
                          rw [h20, addMod_n]
                        rw [heq20]; exact hu_prev_W)
                      omega
                    have hne1 : addMod n u_prev 19 ≠ u1 := by
                      intro heq; rw [← hu_prev_next] at heq
                      have hsm := congrArg (fun z => subMod n z u_prev) heq
                      simp only [subMod_addMod_self] at hsm
                      have := hgap_le6 u_prev hu_prev_big
                      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                    have h2le : 2 ≤ m1 := by
                      have hle : [addMod n u_prev 19, u1].length ≤
                          (W.filter (fun w => decide (gapW W w = 1))).length := by
                        apply length_le_of_inj _ _ id (by simp [hne1])
                        · intro x hx
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact List.mem_filter.mpr ⟨h19W, decide_eq_true hg19⟩
                          · have hxu : x = u1 := by simpa using hx'
                            rw [hxu]
                            exact List.mem_filter.mpr ⟨hu1W, decide_eq_true hgu1⟩
                        · intro x _ y _ h; exact h
                      simpa using hle
                    omega
                  have heq_13_19 := huncov_out_uniq _ _ h13_notW h19_notW hc_13 hc_19'
                  have hsm := congrArg (fun z => subMod n z u_prev) heq_13_19
                  simp only [subMod_addMod_self] at hsm
                  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                · -- Case B2: m1 = 2, m2 = 3, gaps {6, 6, 2, 2, 2, 1, 1}!
                  -- Both w1 and w2 have gap 6!
                  have hg1_6 : gapW W w1 = 6 := by omega
                  have hg2_6 : gapW W w2 = 6 := by omega
                  -- Notice B_int has length B_sum - 2 = 6 - 2 = 4, and m1 = 2!
                  -- Let u1, u2 be the two elements of W with gap 1!
                  -- Since u1 + 1 ∈ W cannot have gap 2 (hno_12) and cannot have gap 3 (m3 = 0),
                  -- either u1 + 1 has gap 1 (so u1, u1+1 are consecutive 1-gaps, and u1+2 ∈ bigW!)
                  -- or u1 + 1 ∈ bigW (and then u2 + 1 ∈ bigW too? Wait: if BOTH u1+1 and u2+1 are in bigW,
                  -- then the gaps before u1 and u2 must ALSO be in bigW, so the cycle is (6, 1, 6, 1) of length 14 < 20, impossible!)
                  -- Even simpler: look at u1 + 1!
                  -- Either (a) gapW W (u1 + 1) = 1, or (b) u1 + 1 ∈ bigW.
                  -- In fact, in BOTH cases, let's just observe: for EVERY w ∈ bigW (gap 6),
                  -- its uncovered interval is {w + 12, w + 13, w + 14}, and at most 1 of the 6 vertices in
                  -- {w1+12, w1+13, w1+14} ∪ {w2+12, w2+13, w2+14} is outside W!
                  -- Wait: if w1 + 12, w1 + 13, w1 + 14 are ALL in W, then w1 + 12 and w1 + 13 are BOTH 1-gaps!
                  -- And if w2 + 12, w2 + 13, w2 + 14 has at most 1 outside W, it has at least 2 in W —
                  -- wait: if w2 + 13 ∉ W, then w2 + 12 and w2 + 14 are in W (a 2-gap!), so w1+12, w1+13 are the ONLY 1-gaps!
                  -- Then u_start = w1 + 12 has gap 1, u_start + 1 = w1 + 13 has gap 1, so w1 + 14 ∈ bigW (gap 6!),
                  -- AND the predecessor of w1 + 12 must ALSO be in bigW (gap 6!), i.e. w1 + 6 ∈ bigW (since gap = 6)!
                  -- Wait: w1 + 6 has gap 6 → w1 + 12, w1 + 12 has gap 1 → w1 + 13, w1 + 13 has gap 1 → w1 + 14,
                  -- w1 + 14 has gap 6 → w1! That's 6 + 1 + 1 + 6 = 14 ≠ 20, contradiction!
                  -- OH!! THAT'S EVEN CLEANER! Check that!
                  -- Since m1 = 2, at least ONE of w1, w2 (call it wa) has ALL THREE of wa+12, wa+13, wa+14 ∈ W!
                  have hex_all3 : ∃ wa ∈ bigW,
                      addMod n wa 12 ∈ W ∧ addMod n wa 13 ∈ W ∧ addMod n wa 14 ∈ W := by
                    by_cases h1 : addMod n w1 12 ∈ W ∧ addMod n w1 13 ∈ W ∧ addMod n w1 14 ∈ W
                    · exact ⟨w1, hw1_mem, h1⟩
                    · refine ⟨w2, hw2_mem, ?_⟩
                      -- Since some x ∈ {w1+12, w1+13, w1+14} is ∉ W, it is the unique non-W vertex with isCov = false!
                      -- First check {w1+12,w1+13,w1+14} and {w2+12,w2+13,w2+14} are disjoint!
                      -- (Because w1 ≠ w2 and both have gap 6, so subMod w1 w2 ≥ 6 and subMod w2 w1 ≥ 6!)
                      have hdist_12 : 6 ≤ subMod n w2 w1 ∧ 6 ≤ subMod n w1 w2 := by
                        have hsm1 : gapW W w1 ≤ subMod n w2 w1 :=
                          gapW_le_of_mem hw1W (by
                            by_cases h0 : subMod n w2 w1 = 0
                            · exact absurd ((subMod_eq_zero_iff w2 w1).mp h0).symm hw12_ne
                            · omega) (by rw [addMod_subMod]; exact hw2W)
                        have hsm2 : gapW W w2 ≤ subMod n w1 w2 :=
                          gapW_le_of_mem hw2W (by
                            by_cases h0 : subMod n w1 w2 = 0
                            · exact absurd ((subMod_eq_zero_iff w1 w2).mp h0) hw12_ne
                            · omega) (by rw [addMod_subMod]; exact hw1W)
                        omega
                      have hdisj_3 : ∀ a b : Nat, 12 ≤ a → a ≤ 14 → 12 ≤ b → b ≤ 14 →
                          addMod n w1 a ≠ addMod n w2 b := by
                        intro a b ha1 ha2 hb1 hb2 heq
                        have hsm := congrArg (fun z => subMod n z w1) heq
                        rw [subMod_addMod_self, subMod_addMod_left, Nat.mod_eq_of_lt (by omega)] at hsm
                        have hmod : (subMod n w2 w1 + b) % n = (subMod n w2 w1 + b) % 20 :=
                          congrArg ((subMod n w2 w1 + b) % ·) hn20
                        rw [hmod] at hsm
                        have hlt := subMod_lt w2 w1
                        have hsum := subMod_add_subMod_symm w2 w1 hw12_ne.symm
                        omega
                      have hex_not1 : ∃ a, 12 ≤ a ∧ a ≤ 14 ∧ addMod n w1 a ∉ W := by
                        by_cases ha : addMod n w1 12 ∈ W
                        · by_cases hb : addMod n w1 13 ∈ W
                          · by_cases hc : addMod n w1 14 ∈ W
                            · exact absurd ⟨ha, hb, hc⟩ h1
                            · exact ⟨14, by omega, by omega, hc⟩
                          · exact ⟨13, by omega, by omega, hb⟩
                        · exact ⟨12, by omega, by omega, ha⟩
                      rcases hex_not1 with ⟨a, ha1, ha2, ha_not⟩
                      have hca : isCov (addMod n w1 a) = false := by
                        have h := huncov_gap w1 hw1W (by omega) (a - 8) (by omega) (by omega)
                        rw [hk8] at h
                        have heq : 8 + (a - 8) = a := by omega
                        rwa [heq] at h
                      have hall2 : ∀ b, 12 ≤ b → b ≤ 14 → addMod n w2 b ∈ W := by
                        intro b hb1 hb2
                        by_cases hb : addMod n w2 b ∈ W
                        · exact hb
                        · exfalso
                          have hcb : isCov (addMod n w2 b) = false := by
                            have h := huncov_gap w2 hw2W (by omega) (b - 8) (by omega) (by omega)
                            rw [hk8] at h
                            have heq : 8 + (b - 8) = b := by omega
                            rwa [heq] at h
                          exact hdisj_3 a b ha1 ha2 hb1 hb2 (huncov_out_uniq _ _ ha_not hb hca hcb)
                      exact ⟨hall2 12 (by omega) (by omega), hall2 13 (by omega) (by omega), hall2 14 (by omega) (by omega)⟩
                  rcases hex_all3 with ⟨wa, hwa_big, h12, h13, h14⟩
                  have hwaW : wa ∈ W := (List.mem_filter.mp hwa_big).1
                  have hgwa : gapW W wa = 6 := by
                    rw [hbig] at hwa_big
                    rcases List.mem_cons.mp hwa_big with rfl | h'
                    · exact hg1_6
                    · have hw2 : wa = w2 := by simpa using h'
                      rw [hw2]; exact hg2_6
                  -- Then wa + 12 and wa + 13 are BOTH 1-gaps!
                  have hg12 : gapW W (addMod n wa 12) = 1 := by
                    have h1 := (gapW_spec h12).1
                    have h2 := gapW_le_of_mem h12 (t := 1) (by omega) (by rw [addMod_add]; exact h13)
                    omega
                  have hg13 : gapW W (addMod n wa 13) = 1 := by
                    have h1 := (gapW_spec h13).1
                    have h2 := gapW_le_of_mem h13 (t := 1) (by omega) (by rw [addMod_add]; exact h14)
                    omega
                  -- So wa + 14 MUST be in bigW (cannot have gap 1 by hno_111, cannot have gap 2 by hno_12)!
                  have h14_big : addMod n wa 14 ∈ bigW := by
                    refine List.mem_filter.mpr ⟨h14, decide_eq_true ?_⟩
                    rcases hgap_cases (addMod n wa 14) h14 with h1 | h2 | h3 | h4
                    · exfalso
                      have h := hno_111 (addMod n wa 12) h12 hg12 (by rw [addMod_add]; exact hg13)
                      rw [addMod_add] at h; exact h h1
                    · exfalso
                      have h := hno_12 (addMod n wa 13) h13 hg13
                      rw [addMod_add] at h; exact h h2
                    · rw [h3]; exact hg1_ge4
                    · rw [h4]; exact hg2_ge4
                  -- Since wa + 14 ≠ wa, the two elements of bigW are {wa, wa + 14}!
                  have hwa14_ne : addMod n wa 14 ≠ wa := by
                    intro h; have hsm := congrArg (fun z => subMod n z wa) h
                    rw [subMod_addMod_self, subMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
                  -- Therefore wa + 14 has gap 6, so wa + 20 = wa is its next vertex, AND wa + 15, ..., wa + 19 ∉ W!
                  -- AND wa has gap 6, so wa + 6 ∈ W!
                  -- Now look at wa + 6: what is the gap before wa + 12?
                  -- If wa + 10 ∈ W, then wa + 10 → wa + 12 is a 2-gap followed by 1-gap wa + 12 → wa + 13, contradicting hno_21!
                  -- If wa + 11 ∈ W, then wa + 11, wa + 12, wa + 13 are THREE 1-gaps, contradicting hno_111!
                  -- Wait: EVERY vertex v ∈ W with v + gapW W v = wa + 12 must have gap ≥ 4, so v ∈ {wa, wa + 14}!
                  -- Neither wa (gap 6 → wa + 6) nor wa + 14 (gap 6 → wa) has next vertex wa + 12! CONTRADICTION!!
                  -- Let's check directly: wa + 6 ∈ W, wa + 12 ∈ W, so wa + 6 → wa + 12 has distance 6!
                  -- Since wa + 11 ∉ W (by hno_111) and wa + 10 ∉ W (by hno_21), and wa + 9 ∉ W (since subMod (wa+12) (wa+9) = 3!),
                  -- any vertex of W in {wa+6, wa+7, wa+8} has gap ≥ 4 to wa+12 (or to something in {wa+7,wa+8}),
                  -- wait: we can just rule out wa+11, wa+10, wa+9 directly, and then gapW of the last vertex in {wa+6, wa+7, wa+8} is ≥ 4,
                  -- so it must be in {wa, wa + 14}, IMPOSSIBLE since 6, 7, 8 ∉ {0, 14}!!
                  have h11_notW : addMod n wa 11 ∉ W := by
                    intro h11
                    have hg11 : gapW W (addMod n wa 11) = 1 := by
                      have h1 := (gapW_spec h11).1
                      have h2 := gapW_le_of_mem h11 (t := 1) (by omega) (by rw [addMod_add]; exact h12)
                      omega
                    have h := hno_111 (addMod n wa 11) h11 hg11 (by rw [addMod_add]; exact hg12)
                    rw [addMod_add] at h; exact h hg13
                  have h10_notW : addMod n wa 10 ∉ W := by
                    intro h10
                    have hg10 : gapW W (addMod n wa 10) = 2 := by
                      have h1 := gapW_le_of_mem h10 (t := 2) (by omega) (by rw [addMod_add]; exact h12)
                      have hne1 : gapW W (addMod n wa 10) ≠ 1 := by
                        intro hg1
                        have h := hg1 ▸ (gapW_spec h10).2.2.1
                        rw [addMod_add] at h; exact h11_notW h
                      have hge1 := (gapW_spec h10).1; omega
                    have h := hno_21 (addMod n wa 10) h10 hg10
                    rw [addMod_add] at h; exact h hg12
                  have h9_notW : addMod n wa 9 ∉ W := by
                    intro h9
                    apply hno_dist3 (addMod n wa 12) h12 (addMod n wa 9) h9
                    have heq : addMod n wa 12 = addMod n (addMod n wa 9) 3 := by rw [addMod_add]
                    rw [heq, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
                  have h6_W : addMod n wa 6 ∈ W := hgwa ▸ (gapW_spec hwaW).2.2.1
                  -- Pick the largest d ∈ {6, 7, 8} with addMod n wa d ∈ W!
                  have hex_big_mid : ∃ d, 6 ≤ d ∧ d ≤ 8 ∧ addMod n wa d ∈ W ∧ 4 ≤ gapW W (addMod n wa d) := by
                    by_cases h8 : addMod n wa 8 ∈ W
                    · refine ⟨8, by omega, by omega, h8, ?_⟩
                      by_cases hlt : gapW W (addMod n wa 8) < 4
                      · exfalso
                        have hm := (gapW_spec h8).2.2.1
                        rw [addMod_add] at hm
                        have hg1 := (gapW_spec h8).1
                        have hcases : 8 + gapW W (addMod n wa 8) = 9 ∨ 8 + gapW W (addMod n wa 8) = 10 ∨ 8 + gapW W (addMod n wa 8) = 11 := by omega
                        rcases hcases with hc | hc | hc
                        · rw [hc] at hm; exact h9_notW hm
                        · rw [hc] at hm; exact h10_notW hm
                        · rw [hc] at hm; exact h11_notW hm
                      · omega
                    · by_cases h7 : addMod n wa 7 ∈ W
                      · refine ⟨7, by omega, by omega, h7, ?_⟩
                        by_cases hlt : gapW W (addMod n wa 7) < 4
                        · exfalso
                          have hm := (gapW_spec h7).2.2.1
                          rw [addMod_add] at hm
                          have hg1 := (gapW_spec h7).1
                          have hcases : 7 + gapW W (addMod n wa 7) = 8 ∨ 7 + gapW W (addMod n wa 7) = 9 ∨ 7 + gapW W (addMod n wa 7) = 10 := by omega
                          rcases hcases with hc | hc | hc
                          · rw [hc] at hm; exact h8 hm
                          · rw [hc] at hm; exact h9_notW hm
                          · rw [hc] at hm; exact h10_notW hm
                        · omega
                      · refine ⟨6, by omega, by omega, h6_W, ?_⟩
                        by_cases hlt : gapW W (addMod n wa 6) < 4
                        · exfalso
                          have hm := (gapW_spec h6_W).2.2.1
                          rw [addMod_add] at hm
                          have hg1 := (gapW_spec h6_W).1
                          have hcases : 6 + gapW W (addMod n wa 6) = 7 ∨ 6 + gapW W (addMod n wa 6) = 8 ∨ 6 + gapW W (addMod n wa 6) = 9 := by omega
                          rcases hcases with hc | hc | hc
                          · rw [hc] at hm; exact h7 hm
                          · rw [hc] at hm; exact h8 hm
                          · rw [hc] at hm; exact h9_notW hm
                        · omega
                  rcases hex_big_mid with ⟨d, hd6, hd8, hdW, hdg4⟩
                  have hd_big : addMod n wa d ∈ bigW := List.mem_filter.mpr ⟨hdW, decide_eq_true hdg4⟩
                  -- Now wa, wa + 14, wa + d are THREE distinct elements of bigW, contradicting bigW.length = 2!
                  have hne_da : addMod n wa d ≠ wa := by
                    intro h; have hsm := congrArg (fun z => subMod n z wa) h
                    rw [subMod_addMod_self, subMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
                  have hne_d14 : addMod n wa d ≠ addMod n wa 14 := by
                    intro h; have hsm := congrArg (fun z => subMod n z wa) h
                    simp only [subMod_addMod_self] at hsm
                    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
                  rw [hbig] at hwa_big h14_big hd_big
                  rcases List.mem_cons.mp hwa_big with hwa1 | hwa2 <;>
                  rcases List.mem_cons.mp h14_big with h141 | h142 <;>
                  rcases List.mem_cons.mp hd_big with hd1 | hd2
                  · exact hwa14_ne (h141.trans hwa1.symm)
                  · exact hwa14_ne (h141.trans hwa1.symm)
                  · exact hne_da (hd1.trans hwa1.symm)
                  · have h142' : addMod n wa 14 = w2 := by simpa using h142
                    have hd2' : addMod n wa d = w2 := by simpa using hd2
                    exact hne_d14 (hd2'.trans h142'.symm)
                  · exact hne_d14 (hd1.trans h141.symm)
                  · have hwa2' : wa = w2 := by simpa using hwa2
                    have hd2' : addMod n wa d = w2 := by simpa using hd2
                    exact hne_da (hd2'.trans hwa2'.symm)
                  · have hwa2' : wa = w2 := by simpa using hwa2
                    have h142' : addMod n wa 14 = w2 := by simpa using h142
                    exact hwa14_ne (h142'.trans hwa2'.symm)
                  · have hwa2' : wa = w2 := by simpa using hwa2
                    have h142' : addMod n wa 14 = w2 := by simpa using h142
                    exact hwa14_ne (h142'.trans hwa2'.symm)

end CirculantMetricDim
