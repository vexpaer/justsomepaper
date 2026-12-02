/-
Copyright (c) 2026. All rights reserved.
Tight-arc identity and parity obstructions for `n = 2k + 5` and `n = 4k + 3`.
-/

import CirculantMetricDim.JumpBound

namespace CirculantMetricDim

/-! ### Tight-arc identity when `n - |W| = |E_W|` -/

/-- If `l1.Nodup`, `l2.Nodup`, `l1.length = l2.length`, and `f : l1 → l2` is injective,
    then `f` is surjective onto `l2`. -/
theorem surj_of_inj_eq_length {α β : Type} [DecidableEq α] [DecidableEq β]
    (l1 : List α) (l2 : List β) (f : α → β)
    (hnd1 : l1.Nodup)
    (hlen : l1.length = l2.length)
    (hmem : ∀ x ∈ l1, f x ∈ l2)
    (hinj : ∀ x ∈ l1, ∀ y ∈ l1, f x = f y → x = y) :
    ∀ b ∈ l2, ∃ a ∈ l1, f a = b := by
  intro b hb
  by_cases hex : ∃ a ∈ l1, f a = b
  · exact hex
  · exfalso
    -- Then f injects l1 into l2.erase b, which has length l2.length - 1
    have hle : l1.length ≤ (l2.erase b).length := by
      apply length_le_of_inj l1 (l2.erase b) f hnd1
      · intro x hx
        have hne : f x ≠ b := fun h => hex ⟨x, hx, h⟩
        exact (List.mem_erase_of_ne hne).mpr (hmem x hx)
      · exact hinj
    have hlt : 0 < l2.length := List.length_pos_of_mem hb
    rw [List.length_erase_of_mem hb] at hle
    omega

/-- Auxiliary lemma: `findJumpStep` returns the smallest `t` with `isJumpSet (addMod x t) = true`. -/
theorem findJumpStep_le_of_jump {n k : Nat} (W : List (Fin n)) :
    ∀ (fuel : Nat) (x : Fin n) (t : Nat),
      t < fuel → isJumpSet n k W (addMod n x t) = true →
      findJumpStep n k W x fuel ≤ t := by
  intro fuel
  induction fuel with
  | zero => intro _ _ ht _; omega
  | succ f ih =>
    intro x t ht hjt
    unfold findJumpStep
    by_cases hj0 : isJumpSet n k W x = true
    · simp [hj0]
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte]
      have ht_pos : 1 ≤ t := by
        by_cases h0 : t = 0
        · subst h0; rw [addMod_zero] at hjt; exact absurd hjt hj0
        · omega
      have hjt' : isJumpSet n k W (addMod n (nextFin n x) (t - 1)) = true := by
        rw [nextFin_eq_addMod, addMod_add]
        have : 1 + (t - 1) = t := by omega
        rw [this]; exact hjt
      have hle := ih (nextFin n x) (t - 1) (by omega) hjt'
      omega

/-- Tight-arc identity: when `n - |W| = |E_W|`, any arc `{a + 1, ..., a + L}` (`1 ≤ L < n`)
    whose endpoints `a` and `a + L` both belong to `E_W` satisfies
    `|{1 ≤ i ≤ L : a + i ∈ W}| + |{1 ≤ i ≤ L - 1 : a + i ∈ E_W}| = L - 1`. -/
theorem tight_arc_identity {n k : Nat} (hk : 1 ≤ k) (hn : 2 * k + 2 ≤ n)
    {W : List (Fin n)} (hW : IsResolvingSet n k W)
    (htight : n - W.length = ((List.finRange n).filter (isJumpSet n k W)).length)
    (a : Fin n) (L : Nat) (hL1 : 1 ≤ L) (hLn : L < n)
    (ha : isJumpSet n k W a = true)
    (haL : isJumpSet n k W (addMod n a L) = true) :
    ((List.range L).filter (fun i => decide (addMod n a (i + 1) ∈ W))).length +
    ((List.range (L - 1)).filter (fun i => isJumpSet n k W (addMod n a (i + 1)))).length =
    L - 1 := by
  have hne := resolving_nonempty (by omega) hW
  let out := (List.finRange n).filter (fun x => !decide (x ∈ W))
  let E := (List.finRange n).filter (isJumpSet n k W)
  have hout_nd : out.Nodup := List.Pairwise.filter _ (List.nodup_finRange n)
  have hlen : out.length = E.length := by
    rw [length_finRange_filter_not_mem W hW.1]; exact htight
  have hf_mem : ∀ x ∈ out, firstJump n k W x ∈ E := by
    intro x _
    rw [List.mem_filter]
    exact ⟨List.mem_finRange _, (firstJump_mem_and_clippedDist hk hn hne x).1⟩
  have hf_inj : ∀ x ∈ out, ∀ y ∈ out, firstJump n k W x = firstJump n k W y → x = y := by
    intro x hx y hy hfj
    rw [List.mem_filter] at hx hy
    have hx_not : x ∉ W := fun hm => by simp [hm] at hx
    have hy_not : y ∉ W := fun hm => by simp [hm] at hy
    apply hW.2 x y
    intro w hw
    have hxne : x ≠ w := fun h => hx_not (h ▸ hw)
    have hyne : y ≠ w := fun h => hy_not (h ▸ hw)
    rw [← clippedDist_eq_distCK_of_ne hk hxne, ← clippedDist_eq_distCK_of_ne hk hyne]
    rw [(firstJump_mem_and_clippedDist hk hn hne x).2 w hw,
        (firstJump_mem_and_clippedDist hk hn hne y).2 w hw, hfj]
  have hf_surj := surj_of_inj_eq_length out E (firstJump n k W) hout_nd hlen hf_mem hf_inj
  -- Arc indices 0..L-1 correspond to vertices addMod n a (i + 1)
  let arcOut := (List.range L).filter (fun i => !decide (addMod n a (i + 1) ∈ W))
  let arcE := (List.range L).filter (fun i => isJumpSet n k W (addMod n a (i + 1)))
  -- Step 1: arcOut.length ≤ arcE.length via i ↦ subMod n (firstJump (a + i + 1)) a - 1
  have hle1 : arcOut.length ≤ arcE.length := by
    apply length_le_of_inj arcOut arcE (fun i => subMod n (firstJump n k W (addMod n a (i + 1))) a - 1)
      (List.Pairwise.filter _ List.nodup_range)
    · intro i hi
      rw [List.mem_filter, List.mem_range] at hi
      have hstep_le : findJumpStep n k W (addMod n a (i + 1)) n ≤ L - (i + 1) := by
        apply findJumpStep_le_of_jump W n (addMod n a (i + 1)) (L - (i + 1)) (by omega)
        rw [addMod_add]
        have hsum : i + 1 + (L - (i + 1)) = L := by omega
        rw [hsum]; exact haL
      let t := findJumpStep n k W (addMod n a (i + 1)) n
      have hfj_eq : firstJump n k W (addMod n a (i + 1)) = addMod n a (i + 1 + t) := by
        unfold firstJump; rw [addMod_add]
      have hsm : subMod n (firstJump n k W (addMod n a (i + 1))) a = i + 1 + t := by
        rw [hfj_eq, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
      rw [List.mem_filter, List.mem_range, hsm]
      refine ⟨by omega, ?_⟩
      have h1 : i + 1 + t - 1 + 1 = i + 1 + t := by omega
      rw [h1, ← hfj_eq]
      exact (firstJump_mem_and_clippedDist hk hn hne (addMod n a (i + 1))).1
    · intro i hi j hj heq
      rw [List.mem_filter, List.mem_range] at hi hj
      have hstep_i : findJumpStep n k W (addMod n a (i + 1)) n ≤ L - (i + 1) := by
        apply findJumpStep_le_of_jump W n (addMod n a (i + 1)) (L - (i + 1)) (by omega)
        rw [addMod_add]
        have hsum : i + 1 + (L - (i + 1)) = L := by omega
        rw [hsum]; exact haL
      have hstep_j : findJumpStep n k W (addMod n a (j + 1)) n ≤ L - (j + 1) := by
        apply findJumpStep_le_of_jump W n (addMod n a (j + 1)) (L - (j + 1)) (by omega)
        rw [addMod_add]
        have hsum : j + 1 + (L - (j + 1)) = L := by omega
        rw [hsum]; exact haL
      have hsmi : subMod n (firstJump n k W (addMod n a (i + 1))) a =
          i + 1 + findJumpStep n k W (addMod n a (i + 1)) n := by
        unfold firstJump; rw [addMod_add, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
      have hsmj : subMod n (firstJump n k W (addMod n a (j + 1))) a =
          j + 1 + findJumpStep n k W (addMod n a (j + 1)) n := by
        unfold firstJump; rw [addMod_add, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
      have hsm_eq : subMod n (firstJump n k W (addMod n a (i + 1))) a =
          subMod n (firstJump n k W (addMod n a (j + 1))) a := by omega
      have hfj_eq : firstJump n k W (addMod n a (i + 1)) =
          firstJump n k W (addMod n a (j + 1)) := by
        rw [← addMod_subMod (firstJump n k W (addMod n a (i + 1))) a,
            ← addMod_subMod (firstJump n k W (addMod n a (j + 1))) a, hsm_eq]
      have hmem_i : addMod n a (i + 1) ∈ out :=
        List.mem_filter.mpr ⟨List.mem_finRange _, hi.2⟩
      have hmem_j : addMod n a (j + 1) ∈ out :=
        List.mem_filter.mpr ⟨List.mem_finRange _, hj.2⟩
      have hveq := hf_inj _ hmem_i _ hmem_j hfj_eq
      have hsm_v := congrArg (fun z => subMod n z a) hveq
      simp only [subMod_addMod_self] at hsm_v
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm_v
      omega
  -- Step 2: arcE.length ≤ arcOut.length via surjectivity of firstJump
  have hle2 : arcE.length ≤ arcOut.length := by
    -- For each j ∈ arcE, find the unique y ∈ out with firstJump y = a + j + 1
    -- Show subMod n y a ∈ {1, ..., L}
    let preIdx : Nat → Nat := fun j =>
      match out.filter (fun y => decide (firstJump n k W y = addMod n a (j + 1))) with
      | y :: _ => subMod n y a - 1
      | [] => 0
    have hpre_spec : ∀ j ∈ arcE, ∃ y ∈ out,
        firstJump n k W y = addMod n a (j + 1) ∧ preIdx j = subMod n y a - 1 := by
      intro j hj
      rw [List.mem_filter, List.mem_range] at hj
      have he_mem : addMod n a (j + 1) ∈ E :=
        List.mem_filter.mpr ⟨List.mem_finRange _, hj.2⟩
      rcases hf_surj _ he_mem with ⟨y0, hy0, hfj0⟩
      have hmem_f : y0 ∈ out.filter (fun y => decide (firstJump n k W y = addMod n a (j + 1))) :=
        List.mem_filter.mpr ⟨hy0, decide_eq_true hfj0⟩
      cases hf : out.filter (fun y => decide (firstJump n k W y = addMod n a (j + 1))) with
      | nil => rw [hf] at hmem_f; exact absurd hmem_f List.not_mem_nil
      | cons y ys =>
        have hy_f : y ∈ out.filter (fun y => decide (firstJump n k W y = addMod n a (j + 1))) := by
          rw [hf]; exact List.mem_cons_self ..
        rw [List.mem_filter] at hy_f
        refine ⟨y, hy_f.1, of_decide_eq_true hy_f.2, ?_⟩
        unfold preIdx; rw [hf]
    apply length_le_of_inj arcE arcOut preIdx (List.Pairwise.filter _ List.nodup_range)
    · intro j hj
      rcases hpre_spec j hj with ⟨y, hy_out, hfj_y, hpre_eq⟩
      rw [List.mem_filter, List.mem_range] at hj
      -- Show 1 ≤ subMod n y a ≤ j + 1 ≤ L
      let s := subMod n y a
      have hs_lt : s < n := subMod_lt y a
      have hy_eq : y = addMod n a s := (addMod_subMod y a).symm
      have hs_pos : 1 ≤ s := by
        by_cases hs0 : s = 0
        · exfalso
          have hya : y = a := by rw [hy_eq, hs0, addMod_zero]
          have hfja : firstJump n k W y = a := by
            rw [hya]; unfold firstJump
            have hstep0 : findJumpStep n k W a n ≤ 0 :=
              findJumpStep_le_of_jump W n a 0 (by omega) (by rw [addMod_zero]; exact ha)
            have h0 : findJumpStep n k W a n = 0 := by omega
            rw [h0, addMod_zero]
          rw [hfja] at hfj_y
          have hsm := congrArg (fun z => subMod n z a) hfj_y
          rw [subMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)] at hsm
          omega
        · omega
      have hs_le : s ≤ j + 1 := by
        by_cases hgt : j + 1 < s
        · exfalso
          -- Walking from y = a + s to a takes n - s steps, and a is a jump!
          have hstep_le : findJumpStep n k W y n ≤ n - s := by
            apply findJumpStep_le_of_jump W n y (n - s) (by omega)
            rw [hy_eq, addMod_add]
            have : s + (n - s) = n := by omega
            rw [this, addMod_n]; exact ha
          let t := findJumpStep n k W y n
          have hsm_fj : subMod n (firstJump n k W y) a = (s + t) % n := by
            show subMod n (addMod n y t) a = (s + t) % n
            rw [subMod_addMod_left]
          rw [hfj_y, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)] at hsm_fj
          by_cases hst : s + t < n
          · rw [Nat.mod_eq_of_lt hst] at hsm_fj; omega
          · have hst_eq : s + t = n := by omega
            rw [hst_eq, Nat.mod_self] at hsm_fj; omega
        · omega
      rw [List.mem_filter, List.mem_range, hpre_eq]
      refine ⟨by omega, ?_⟩
      have hadd : addMod n a (s - 1 + 1) = y := by
        have : s - 1 + 1 = s := by omega
        rw [this, ← hy_eq]
      rw [hadd]
      exact (List.mem_filter.mp hy_out).2
    · intro j1 hj1 j2 hj2 heq
      rcases hpre_spec j1 hj1 with ⟨y1, hy1, hfj1, hpre1⟩
      rcases hpre_spec j2 hj2 with ⟨y2, hy2, hfj2, hpre2⟩
      rw [List.mem_filter, List.mem_range] at hj1 hj2
      -- Both subMod n y1 a ≥ 1 and subMod n y2 a ≥ 1 (otherwise firstJump = a ≠ a + j + 1)
      have hs1_pos : 1 ≤ subMod n y1 a := by
        by_cases h0 : subMod n y1 a = 0
        · exfalso
          have hya : y1 = a := (subMod_eq_zero_iff y1 a).mp h0
          have hfja : firstJump n k W y1 = a := by
            rw [hya]; unfold firstJump
            have hstep0 : findJumpStep n k W a n ≤ 0 :=
              findJumpStep_le_of_jump W n a 0 (by omega) (by rw [addMod_zero]; exact ha)
            have h0 : findJumpStep n k W a n = 0 := by omega
            rw [h0, addMod_zero]
          rw [hfja] at hfj1
          have hsm := congrArg (fun z => subMod n z a) hfj1
          rw [subMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
        · omega
      have hs2_pos : 1 ≤ subMod n y2 a := by
        by_cases h0 : subMod n y2 a = 0
        · exfalso
          have hya : y2 = a := (subMod_eq_zero_iff y2 a).mp h0
          have hfja : firstJump n k W y2 = a := by
            rw [hya]; unfold firstJump
            have hstep0 : findJumpStep n k W a n ≤ 0 :=
              findJumpStep_le_of_jump W n a 0 (by omega) (by rw [addMod_zero]; exact ha)
            have h0 : findJumpStep n k W a n = 0 := by omega
            rw [h0, addMod_zero]
          rw [hfja] at hfj2
          have hsm := congrArg (fun z => subMod n z a) hfj2
          rw [subMod_self, subMod_addMod_self, Nat.mod_eq_of_lt (by omega)] at hsm; omega
        · omega
      have hsm_eq : subMod n y1 a = subMod n y2 a := by omega
      have hy_eq : y1 = y2 := by
        rw [← addMod_subMod y1 a, ← addMod_subMod y2 a, hsm_eq]
      subst hy_eq
      have hfj_eq : addMod n a (j1 + 1) = addMod n a (j2 + 1) := hfj1.symm.trans hfj2
      have hsm := congrArg (fun z => subMod n z a) hfj_eq
      simp only [subMod_addMod_self] at hsm
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm
      omega
  -- Step 3: Relate arcOut.length and arcE.length to the desired identity
  have hcomp : ((List.range L).filter (fun i => decide (addMod n a (i + 1) ∈ W))).length + arcOut.length = L := by
    have h := length_filter_add_not (List.range L) (fun i => decide (addMod n a (i + 1) ∈ W))
    rw [List.length_range] at h; exact h
  have harcE_split : arcE.length =
      ((List.range (L - 1)).filter (fun i => isJumpSet n k W (addMod n a (i + 1)))).length + 1 := by
    have hrange_eq : List.range L = List.range (L - 1) ++ [L - 1] := by
      have hL_eq : L = (L - 1) + 1 := by omega
      calc List.range L = List.range ((L - 1) + 1) := congrArg List.range hL_eq
        _ = List.range (L - 1) ++ [L - 1] := List.range_succ
    show ((List.range L).filter (fun i => isJumpSet n k W (addMod n a (i + 1)))).length = _
    rw [hrange_eq, List.filter_append, List.length_append]
    have hlast : ([L - 1].filter (fun i => isJumpSet n k W (addMod n a (i + 1)))).length = 1 := by
      have : L - 1 + 1 = L := by omega
      simp [this, haL]
    rw [hlast]
  omega

/-! ### Helper for disjoint union of jumps when `|E_W| = 2q |W|` -/

/-- If the union of `W.map f` has size `W.length * m` while each `f w` has size `m`,
    then the jump predicates `p w` are pairwise disjoint on `Fin n`. -/
theorem disjoint_of_tight_any {n : Nat} (W : List (Fin n)) (p : Fin n → Fin n → Bool) (m : Nat)
    (hsingle : ∀ w ∈ W, ((List.finRange n).filter (p w)).length = m)
    (htight : ((List.finRange n).filter (fun x => W.any (fun w => p w x))).length = m * W.length) :
    ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → ∀ x : Fin n, ¬(p w1 x = true ∧ p w2 x = true) := by
  induction W with
  | nil => intro _ hw1; exact absurd hw1 List.not_mem_nil
  | cons a t ih =>
    have ha_len : ((List.finRange n).filter (p a)).length = m := hsingle a (List.mem_cons_self ..)
    have ht_le : ((List.finRange n).filter (fun x => t.any (fun w => p w x))).length ≤ m * t.length := by
      have h1 := length_filter_any_le (List.finRange n) t p
      have hsum : ∀ L : List (Fin n),
          (∀ w ∈ L, ((List.finRange n).filter (p w)).length = m) →
          (L.map (fun w => ((List.finRange n).filter (p w)).length)).sum = m * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons w ws ihL =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          rw [hL w (List.mem_cons_self ..), ihL (fun u hu => hL u (List.mem_cons_of_mem w hu)), Nat.mul_succ]
          omega
      rw [hsum t (fun w hw => hsingle w (List.mem_cons_of_mem a hw))] at h1
      exact h1
    have hor := length_filter_or_add_and (List.finRange n) (p a) (fun x => t.any (fun w => p w x))
    simp only [List.any_cons, List.length_cons, Nat.mul_succ] at htight
    have hand_zero : ((List.finRange n).filter (fun x => p a x && t.any (fun w => p w x))).length = 0 := by
      omega
    have ht_tight : ((List.finRange n).filter (fun x => t.any (fun w => p w x))).length = m * t.length := by
      omega
    have hdisj_a : ∀ w ∈ t, ∀ x : Fin n, ¬(p a x = true ∧ p w x = true) := by
      intro w hw x ⟨hpa, hpw⟩
      have hmem : x ∈ (List.finRange n).filter (fun x => p a x && t.any (fun w => p w x)) := by
        rw [List.mem_filter]
        refine ⟨List.mem_finRange x, ?_⟩
        simp only [hpa, Bool.true_and, List.any_eq_true]
        exact ⟨w, hw, hpw⟩
      have hpos := List.length_pos_of_mem hmem
      omega
    have iht := ih (fun w hw => hsingle w (List.mem_cons_of_mem a hw)) ht_tight
    intro w1 hw1 w2 hw2 hne x
    rcases List.mem_cons.mp hw1 with rfl | hw1'
    · rcases List.mem_cons.mp hw2 with rfl | hw2'
      · exact absurd rfl hne
      · exact hdisj_a w2 hw2' x
    · rcases List.mem_cons.mp hw2 with rfl | hw2'
      · intro ⟨h1, h2⟩; exact hdisj_a w1 hw1' x ⟨h2, h1⟩
      · exact iht w1 hw1' w2 hw2' hne x

/-! ### Parity obstruction for `n = 2k + 5` -/

/-- For `k ≥ 6` and `n = 2k + 5`, every resolving set satisfies `3 |W| ≥ 2k + 6`. -/
theorem parity_2k_plus_5 {k n : Nat} (hk : 6 ≤ k) (hn : n = 2 * k + 5)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    2 * k + 6 ≤ 3 * W.length := by
  have hq : jumpHalfCount n k = 1 := by
    unfold jumpHalfCount
    have hlo : k ≤ n / 2 - 1 := by omega
    have hhi : n / 2 - 1 < 2 * k := by omega
    have hge := Nat.div_pos hlo (by omega : 0 < k)
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hhi
    omega
  have hub := universal_arc_bound (by omega) (by omega) hW
  rw [hq] at hub
  by_cases hgt : 2 * k + 6 ≤ 3 * W.length
  · exact hgt
  · exfalso
    have heq3w : 3 * W.length = 2 * k + 5 := by omega
    have hE_ge := outside_le_jumpSet (by omega) (by omega) hW
    have hE_le := jump_set_le (k := k) (by omega) (by omega) W
    rw [hq] at hE_le
    have hE_le' : ((List.finRange n).filter (isJumpSet n k W)).length ≤ 2 * W.length := by
      have hmul : 2 * 1 * W.length = 2 * W.length := by omega
      omega
    have hE_eq : ((List.finRange n).filter (isJumpSet n k W)).length = 2 * W.length := by omega
    have htight : n - W.length = ((List.finRange n).filter (isJumpSet n k W)).length := by omega
    have hsingle : ∀ w ∈ W, ((List.finRange n).filter (isJump n k w)).length = 2 := by
      intro w _
      rw [jump_count_single_eq (by omega) (by omega) w, hq]
    have hdisj := disjoint_of_tight_any W (isJump n k) 2 hsingle hE_eq
    -- Exact jump positions of w for n = 2k + 5: w + k and w + k + 4
    have hjump_w : ∀ w x : Fin n, isJump n k w x = true ↔
        x = addMod n w k ∨ x = addMod n w (k + 4) := by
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
          have hseq' : subMod n x w = k + 4 := by omega
          rw [← hseq', addMod_subMod]
      · rintro (rfl | rfl)
        · left; refine ⟨1, by omega, by omega, ?_⟩
          rw [subMod_addMod_self, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        · right; refine ⟨1, by omega, by omega, ?_⟩
          rw [subMod_addMod_self, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]; omega
    -- For each w ∈ W, apply tight_arc_identity to a = w + k, L = 4
    let R_d2 : Fin n → Fin n → Bool := fun w u => decide (distCK n k u w = 2)
    let R_c3 : Fin n → Fin n → Bool := fun w u => decide (1 ≤ circDist n u w ∧ circDist n u w ≤ 3)
    have hper_w : ∀ w ∈ W,
        (W.filter (R_d2 w)).length + (W.filter (R_c3 w)).length = 3 := by
      intro w hw
      have ha : isJumpSet n k W (addMod n w k) = true := by
        unfold isJumpSet; rw [List.any_eq_true]
        exact ⟨w, hw, (hjump_w w _).mpr (Or.inl rfl)⟩
      have ha4 : isJumpSet n k W (addMod n (addMod n w k) 4) = true := by
        unfold isJumpSet; rw [List.any_eq_true]
        refine ⟨w, hw, (hjump_w w _).mpr (Or.inr ?_)⟩
        rw [addMod_add]
      have hid := tight_arc_identity (by omega) (by omega) hW htight (addMod n w k) 4
        (by omega) (by omega) ha ha4
      change ((List.range 4).filter (fun i => decide (addMod n (addMod n w k) (i + 1) ∈ W))).length +
          ((List.range 3).filter (fun i => isJumpSet n k W (addMod n (addMod n w k) (i + 1)))).length = 3 at hid
      -- Part A: |{0 ≤ i < 4 : w + k + i + 1 ∈ W}| = (W.filter (R_d2 w)).length
      have hA : ((List.range 4).filter (fun i => decide (addMod n (addMod n w k) (i + 1) ∈ W))).length =
          (W.filter (R_d2 w)).length := by
        have hleA1 : ((List.range 4).filter (fun i => decide (addMod n (addMod n w k) (i + 1) ∈ W))).length ≤
            (W.filter (R_d2 w)).length := by
          apply length_le_of_inj _ _ (fun i => addMod n (addMod n w k) (i + 1))
            (List.Pairwise.filter _ List.nodup_range)
          · intro i hi
            rw [List.mem_filter, List.mem_range] at hi
            rw [List.mem_filter]
            refine ⟨of_decide_eq_true hi.2, ?_⟩
            unfold R_d2 distCK; rw [decide_eq_true_eq, addMod_add, circDist_addMod_self w _ (by omega)]
            have hm : min (k + (i + 1)) (n - (k + (i + 1))) = min (k + i + 1) (k + 4 - i) := by omega
            have hcd_lo : k + 1 ≤ min (k + (i + 1)) (n - (k + (i + 1))) := by omega
            have hcd_hi : min (k + (i + 1)) (n - (k + (i + 1))) ≤ k + 2 := by omega
            have hge : 2 ≤ (min (k + (i + 1)) (n - (k + (i + 1))) + k - 1) / k := by
              have hlo : 2 * k ≤ min (k + (i + 1)) (n - (k + (i + 1))) + k - 1 := by omega
              have h1 := Nat.div_le_div_right (c := k) hlo
              rw [Nat.mul_div_cancel _ (by omega)] at h1; exact h1
            have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr
              (by omega : min (k + (i + 1)) (n - (k + (i + 1))) + k - 1 < 3 * k)
            omega
          · intro i hi j hj heq
            rw [List.mem_filter, List.mem_range] at hi hj
            rw [addMod_add, addMod_add] at heq
            have hsm := congrArg (fun z => subMod n z w) heq
            simp only [subMod_addMod_self] at hsm
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm
            omega
        have hleA2 : (W.filter (R_d2 w)).length ≤
            ((List.range 4).filter (fun i => decide (addMod n (addMod n w k) (i + 1) ∈ W))).length := by
          apply length_le_of_inj _ _ (fun u => subMod n u w - (k + 1))
            (List.Pairwise.filter _ hW.1)
          · intro u hu
            rw [List.mem_filter] at hu
            have hd2 : distCK n k u w = 2 := of_decide_eq_true hu.2
            have hcd_ge : k + 1 ≤ circDist n u w := by
              unfold distCK at hd2
              have h1 := Nat.mul_div_le (circDist n u w + k - 1) k
              rw [hd2] at h1; omega
            have hcd_le := circDist_le_half u w
            have hne' : u ≠ w := fun h => by rw [h, circDist_self] at hcd_ge; omega
            have hsum := subMod_add_subMod_symm u w hne'
            unfold circDist at hcd_ge
            have hsm_range : k + 1 ≤ subMod n u w ∧ subMod n u w ≤ k + 4 := by omega
            rw [List.mem_filter, List.mem_range]
            refine ⟨by omega, decide_eq_true ?_⟩
            rw [addMod_add]
            have h1 : k + (subMod n u w - (k + 1) + 1) = subMod n u w := by omega
            rw [h1, addMod_subMod]; exact hu.1
          · intro u hu v hv heq
            rw [List.mem_filter] at hu hv
            have hd2u : distCK n k u w = 2 := of_decide_eq_true hu.2
            have hd2v : distCK n k v w = 2 := of_decide_eq_true hv.2
            have hcu : k + 1 ≤ circDist n u w := by
              unfold distCK at hd2u; have := Nat.mul_div_le (circDist n u w + k - 1) k
              rw [hd2u] at this; omega
            have hcv : k + 1 ≤ circDist n v w := by
              unfold distCK at hd2v; have := Nat.mul_div_le (circDist n v w + k - 1) k
              rw [hd2v] at this; omega
            unfold circDist at hcu hcv
            have hsm_eq : subMod n u w = subMod n v w := by omega
            rw [← addMod_subMod u w, ← addMod_subMod v w, hsm_eq]
        omega
      -- Part B: |{0 ≤ i < 3 : isJumpSet (w + k + i + 1)}| = (W.filter (R_c3 w)).length
      have hB : ((List.range 3).filter (fun i => isJumpSet n k W (addMod n (addMod n w k) (i + 1)))).length =
          (W.filter (R_c3 w)).length := by
        -- For each u ∈ W with 1 ≤ circDist u w ≤ 3:
        -- if subMod u w ∈ {1, 2, 3}, then u + k = w + k + (subMod u w) is a jump in the arc;
        -- if subMod w u ∈ {1, 2, 3}, then u + k + 4 = w + k + (4 - subMod w u) is a jump in the arc!
        let toIdx : Fin n → Nat := fun u =>
          if subMod n u w ≤ 3 then subMod n u w - 1 else 3 - subMod n w u
        have hleB1 : (W.filter (R_c3 w)).length ≤
            ((List.range 3).filter (fun i => isJumpSet n k W (addMod n (addMod n w k) (i + 1)))).length := by
          apply length_le_of_inj _ _ toIdx (List.Pairwise.filter _ hW.1)
          · intro u hu
            rw [List.mem_filter] at hu
            have hc := of_decide_eq_true hu.2
            have hne' : u ≠ w := fun h => by rw [h, circDist_self] at hc; omega
            have hsum := subMod_add_subMod_symm u w hne'
            unfold circDist at hc
            rw [List.mem_filter, List.mem_range]
            by_cases hcw : subMod n u w ≤ 3
            · have hs_pos : 1 ≤ subMod n u w := by omega
              have hidx : toIdx u = subMod n u w - 1 := by unfold toIdx; simp [hcw]
              rw [hidx]
              refine ⟨by omega, ?_⟩
              unfold isJumpSet; rw [List.any_eq_true]
              refine ⟨u, hu.1, (hjump_w u _).mpr (Or.inl ?_)⟩
              rw [addMod_add]
              have h1 : k + (subMod n u w - 1 + 1) = subMod n u w + k := by omega
              rw [h1, ← addMod_add, addMod_subMod]
            · have hccw : 1 ≤ subMod n w u ∧ subMod n w u ≤ 3 := by omega
              have hidx : toIdx u = 3 - subMod n w u := by unfold toIdx; simp [hcw]
              rw [hidx]
              refine ⟨by omega, ?_⟩
              unfold isJumpSet; rw [List.any_eq_true]
              refine ⟨u, hu.1, (hjump_w u _).mpr (Or.inr ?_)⟩
              rw [addMod_add]
              have hu_eq : w = addMod n u (subMod n w u) := (addMod_subMod w u).symm
              calc addMod n w (k + (3 - subMod n w u + 1))
                  = addMod n (addMod n u (subMod n w u)) (k + (3 - subMod n w u + 1)) := by rw [← hu_eq]
                _ = addMod n u (subMod n w u + (k + (3 - subMod n w u + 1))) := addMod_add ..
                _ = addMod n u (k + 4) := by congr 1; omega
          · intro u hu v hv heq
            rw [List.mem_filter] at hu hv
            -- Both map to the same jump vertex e = addMod n (addMod n w k) (toIdx u + 1)!
            -- By hdisj, u = v!
            by_cases huv : u = v
            · exact huv
            · exfalso
              have hcu := of_decide_eq_true hu.2
              have hcv := of_decide_eq_true hv.2
              have hneu : u ≠ w := fun h => by rw [h, circDist_self] at hcu; omega
              have hnev : v ≠ w := fun h => by rw [h, circDist_self] at hcv; omega
              have hsumu := subMod_add_subMod_symm u w hneu
              have hsumv := subMod_add_subMod_symm v w hnev
              unfold circDist at hcu hcv
              let e := addMod n (addMod n w k) (toIdx u + 1)
              have hju : isJump n k u e = true := by
                apply (hjump_w u e).mpr
                by_cases hcw : subMod n u w ≤ 3
                · left
                  have hidx : toIdx u = subMod n u w - 1 := by unfold toIdx; simp [hcw]
                  show addMod n (addMod n w k) (toIdx u + 1) = addMod n u k
                  rw [hidx, addMod_add]
                  have : k + (subMod n u w - 1 + 1) = subMod n u w + k := by omega
                  rw [this, ← addMod_add, addMod_subMod]
                · right
                  have hidx : toIdx u = 3 - subMod n w u := by unfold toIdx; simp [hcw]
                  show addMod n (addMod n w k) (toIdx u + 1) = addMod n u (k + 4)
                  rw [hidx, addMod_add]
                  have hu_eq : w = addMod n u (subMod n w u) := (addMod_subMod w u).symm
                  calc addMod n w (k + (3 - subMod n w u + 1))
                      = addMod n (addMod n u (subMod n w u)) (k + (3 - subMod n w u + 1)) := by rw [← hu_eq]
                    _ = addMod n u (subMod n w u + (k + (3 - subMod n w u + 1))) := addMod_add ..
                    _ = addMod n u (k + 4) := by congr 1; omega
              have hjv : isJump n k v e = true := by
                have he_v : e = addMod n (addMod n w k) (toIdx v + 1) := by
                  show addMod n (addMod n w k) (toIdx u + 1) = addMod n (addMod n w k) (toIdx v + 1)
                  rw [heq]
                rw [he_v]
                apply (hjump_w v _).mpr
                by_cases hcw : subMod n v w ≤ 3
                · left
                  have hidx : toIdx v = subMod n v w - 1 := by unfold toIdx; simp [hcw]
                  rw [hidx, addMod_add]
                  have : k + (subMod n v w - 1 + 1) = subMod n v w + k := by omega
                  rw [this, ← addMod_add, addMod_subMod]
                · right
                  have hidx : toIdx v = 3 - subMod n w v := by unfold toIdx; simp [hcw]
                  rw [hidx, addMod_add]
                  have hv_eq : w = addMod n v (subMod n w v) := (addMod_subMod w v).symm
                  calc addMod n w (k + (3 - subMod n w v + 1))
                      = addMod n (addMod n v (subMod n w v)) (k + (3 - subMod n w v + 1)) := by rw [← hv_eq]
                    _ = addMod n v (subMod n w v + (k + (3 - subMod n w v + 1))) := addMod_add ..
                    _ = addMod n v (k + 4) := by congr 1; omega
              exact hdisj u hu.1 v hv.1 huv e ⟨hju, hjv⟩
        have hleB2 : ((List.range 3).filter (fun i => isJumpSet n k W (addMod n (addMod n w k) (i + 1)))).length ≤
            (W.filter (R_c3 w)).length := by
          let pickW : Nat → Fin n := fun i =>
            match W.filter (fun u => isJump n k u (addMod n (addMod n w k) (i + 1))) with
            | u :: _ => u
            | [] => w
          have hpick : ∀ i ∈ (List.range 3).filter (fun i => isJumpSet n k W (addMod n (addMod n w k) (i + 1))),
              pickW i ∈ W ∧ isJump n k (pickW i) (addMod n (addMod n w k) (i + 1)) = true := by
            intro i hi
            rw [List.mem_filter] at hi
            have hex := List.any_eq_true.mp hi.2
            rcases hex with ⟨u0, hu0, hju0⟩
            have hmf : u0 ∈ W.filter (fun u => isJump n k u (addMod n (addMod n w k) (i + 1))) :=
              List.mem_filter.mpr ⟨hu0, hju0⟩
            cases hf : W.filter (fun u => isJump n k u (addMod n (addMod n w k) (i + 1))) with
            | nil => rw [hf] at hmf; exact absurd hmf List.not_mem_nil
            | cons u us =>
              have hu_f : u ∈ W.filter (fun u => isJump n k u (addMod n (addMod n w k) (i + 1))) := by
                rw [hf]; exact List.mem_cons_self ..
              have hu_p := List.mem_filter.mp hu_f
              have hp_eq : pickW i = u := by unfold pickW; rw [hf]
              rw [hp_eq]; exact hu_p
          apply length_le_of_inj _ _ pickW (List.Pairwise.filter _ List.nodup_range)
          · intro i hi
            rcases hpick i hi with ⟨huW, hju⟩
            rw [List.mem_filter, List.mem_range] at hi
            rw [List.mem_filter]
            refine ⟨huW, ?_⟩
            unfold R_c3; rw [decide_eq_true_eq]
            rcases (hjump_w (pickW i) _).mp hju with heq | heq
            · rw [addMod_add] at heq
              have heq' : addMod n (pickW i) k = addMod n (addMod n w (i + 1)) k := by
                rw [addMod_add, Nat.add_comm (i + 1) k]; exact heq.symm
              have hu_eq : pickW i = addMod n w (i + 1) := addMod_inj k heq'
              rw [hu_eq, circDist_addMod_self w (i + 1) (by omega)]; omega
            · rw [addMod_add] at heq
              have heq' : addMod n (addMod n (pickW i) (3 - i)) (k + i + 1) =
                  addMod n w (k + i + 1) := by
                rw [addMod_add]
                have h1 : 3 - i + (k + i + 1) = k + 4 := by omega
                have h2 : k + (i + 1) = k + i + 1 := by omega
                rw [h1, ← h2]; exact heq.symm
              have hw_eq : w = addMod n (pickW i) (3 - i) := (addMod_inj (k + i + 1) heq').symm
              rw [circDist_symm, hw_eq, circDist_addMod_self _ (3 - i) (by omega)]; omega
          · intro i hi j hj heq
            rcases hpick i hi with ⟨huW, hji⟩
            rcases hpick j hj with ⟨_, hjj⟩
            rw [← heq] at hjj
            rw [List.mem_filter, List.mem_range] at hi hj
            rcases (hjump_w (pickW i) _).mp hji with h1 | h1 <;>
            rcases (hjump_w (pickW i) _).mp hjj with h2 | h2
            · have h12 := h1.trans h2.symm
              rw [addMod_add, addMod_add] at h12
              have hsm := congrArg (fun z => subMod n z w) h12
              simp only [subMod_addMod_self] at hsm
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
            · exfalso
              -- u + k = w + k + i + 1 and u + k + 4 = w + k + j + 1 => j + 1 ≡ i + 5 (mod n), impossible for i,j < 3
              have h3 : addMod n (addMod n (addMod n w k) (i + 1)) 4 =
                  addMod n (addMod n w k) (j + 1) := by
                rw [h1, addMod_add, ← h2]
              rw [addMod_add, addMod_add, addMod_add] at h3
              have hsm := congrArg (fun z => subMod n z w) h3
              simp only [subMod_addMod_self] at hsm
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
            · exfalso
              have h3 : addMod n (addMod n (addMod n w k) (j + 1)) 4 =
                  addMod n (addMod n w k) (i + 1) := by
                rw [h2, addMod_add, ← h1]
              rw [addMod_add, addMod_add, addMod_add] at h3
              have hsm := congrArg (fun z => subMod n z w) h3
              simp only [subMod_addMod_self] at hsm
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
            · have h12 := h1.trans h2.symm
              rw [addMod_add, addMod_add] at h12
              have hsm := congrArg (fun z => subMod n z w) h12
              simp only [subMod_addMod_self] at hsm
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
        omega
      omega
    -- Sum hper_w over W
    have hsum_3w : (W.map (fun w => (W.filter (R_d2 w)).length)).sum +
        (W.map (fun w => (W.filter (R_c3 w)).length)).sum = 3 * W.length := by
      have hgen : ∀ L : List (Fin n),
          (∀ w ∈ L, (W.filter (R_d2 w)).length + (W.filter (R_c3 w)).length = 3) →
          (L.map (fun w => (W.filter (R_d2 w)).length)).sum +
          (L.map (fun w => (W.filter (R_c3 w)).length)).sum = 3 * L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hw := hL w (List.mem_cons_self ..)
          have hws := ih (fun u hu => hL u (List.mem_cons_of_mem w hu))
          omega
      exact hgen W hper_w
    have heven1 : (W.map (fun w => (W.filter (R_d2 w)).length)).sum % 2 = 0 := by
      apply even_sum_symm_irrefl W R_d2 hW.1
      · intro a b; unfold R_d2; rw [distCK_symm]
      · intro a; unfold R_d2; rw [distCK_self (by omega)]; rfl
    have heven2 : (W.map (fun w => (W.filter (R_c3 w)).length)).sum % 2 = 0 := by
      apply even_sum_symm_irrefl W R_c3 hW.1
      · intro a b; unfold R_c3; rw [circDist_symm]
      · intro a; unfold R_c3; rw [circDist_self]; rfl
    omega

/-! ### Parity obstruction for `n = 4k + 3` -/

/-- For `k ≥ 6` and `n = 4k + 3`, every resolving set satisfies `5 |W| ≥ 4k + 4`. -/
theorem parity_4k_plus_3 {k n : Nat} (hk : 6 ≤ k) (hn : n = 4 * k + 3)
    {W : List (Fin n)} (hW : IsResolvingSet n k W) :
    4 * k + 4 ≤ 5 * W.length := by
  have hq : jumpHalfCount n k = 2 := by
    unfold jumpHalfCount
    have hlo : 2 * k ≤ n / 2 - 1 := by omega
    have hhi : n / 2 - 1 < 3 * k := by omega
    have hge : 2 ≤ (n / 2 - 1) / k := by
      have h1 := Nat.div_le_div_right (c := k) hlo
      rw [Nat.mul_div_cancel _ (by omega)] at h1; exact h1
    have hlt := (Nat.div_lt_iff_lt_mul (by omega : 0 < k)).mpr hhi
    omega
  have hub := universal_arc_bound (by omega) (by omega) hW
  rw [hq] at hub
  by_cases hgt : 4 * k + 4 ≤ 5 * W.length
  · exact hgt
  · exfalso
    have heq5w : 5 * W.length = 4 * k + 3 := by omega
    have hE_ge := outside_le_jumpSet (by omega) (by omega) hW
    have hE_le := jump_set_le (k := k) (by omega) (by omega) W
    rw [hq] at hE_le
    have hE_le' : ((List.finRange n).filter (isJumpSet n k W)).length ≤ 4 * W.length := by
      have hmul : 2 * 2 * W.length = 4 * W.length := by omega
      omega
    have hE_eq : ((List.finRange n).filter (isJumpSet n k W)).length = 4 * W.length := by omega
    have htight : n - W.length = ((List.finRange n).filter (isJumpSet n k W)).length := by omega
    have hsingle : ∀ w ∈ W, ((List.finRange n).filter (isJump n k w)).length = 4 := by
      intro w _
      rw [jump_count_single_eq (by omega) (by omega) w, hq]
    have hdisj := disjoint_of_tight_any W (isJump n k) 4 hsingle hE_eq
    -- Exact 4 jump positions of w for n = 4k + 3: w + k, w + 2k, w + 2k + 2, w + 3k + 2
    have hjump_w : ∀ w x : Fin n, isJump n k w x = true ↔
        x = addMod n w k ∨ x = addMod n w (2 * k) ∨
        x = addMod n w (2 * k + 2) ∨ x = addMod n w (3 * k + 2) := by
      intro w x
      rw [isJump_iff (by omega) (by omega) w x, hq]
      constructor
      · rintro (⟨j, hj1, hjq, hseq⟩ | ⟨j, hj1, hjq, hseq⟩)
        · by_cases hj : j = 1
          · subst hj; rw [Nat.one_mul] at hseq
            left; rw [← hseq, addMod_subMod]
          · have hj2 : j = 2 := by omega
            subst hj2
            right; left; rw [← hseq, addMod_subMod]
        · by_cases hj : j = 1
          · subst hj; rw [Nat.one_mul] at hseq
            have hseq' : subMod n x w = 3 * k + 2 := by omega
            right; right; right; rw [← hseq', addMod_subMod]
          · have hj2 : j = 2 := by omega
            subst hj2
            have hseq' : subMod n x w = 2 * k + 2 := by omega
            right; right; left; rw [← hseq', addMod_subMod]
      · rintro (rfl | rfl | rfl | rfl)
        · left; refine ⟨1, by omega, by omega, ?_⟩
          rw [subMod_addMod_self, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]
        · left; refine ⟨2, by omega, by omega, ?_⟩
          rw [subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]
        · right; refine ⟨2, by omega, by omega, ?_⟩
          rw [subMod_addMod_self, Nat.mod_eq_of_lt (by omega)]; omega
        · right; refine ⟨1, by omega, by omega, ?_⟩
          rw [subMod_addMod_self, Nat.one_mul, Nat.mod_eq_of_lt (by omega)]; omega
    -- Symmetric irreflexive relations: distCK = 3 and circDist ∈ {1, k + 1}
    let R_d3 : Fin n → Fin n → Bool := fun w u => decide (distCK n k u w = 3)
    let R_ck : Fin n → Fin n → Bool := fun w u =>
      decide (circDist n u w = 1 ∨ circDist n u w = k + 1)
    have hper_w : ∀ w ∈ W,
        (W.filter (R_d3 w)).length + (W.filter (R_ck w)).length = 1 := by
      intro w hw
      have ha : isJumpSet n k W (addMod n w (2 * k)) = true := by
        unfold isJumpSet; rw [List.any_eq_true]
        exact ⟨w, hw, (hjump_w w _).mpr (Or.inr (Or.inl rfl))⟩
      have ha2 : isJumpSet n k W (addMod n (addMod n w (2 * k)) 2) = true := by
        unfold isJumpSet; rw [List.any_eq_true]
        refine ⟨w, hw, (hjump_w w _).mpr (Or.inr (Or.inr (Or.inl ?_)))⟩
        rw [addMod_add]
      have hid := tight_arc_identity (by omega) (by omega) hW htight (addMod n w (2 * k)) 2
        (by omega) (by omega) ha ha2
      change ((List.range 2).filter (fun i => decide (addMod n (addMod n w (2 * k)) (i + 1) ∈ W))).length +
          ((List.range 1).filter (fun i => isJumpSet n k W (addMod n (addMod n w (2 * k)) (i + 1)))).length = 1 at hid
      -- Part A: |{0 ≤ i < 2 : w + 2k + i + 1 ∈ W}| = (W.filter (R_d3 w)).length
      have hA : ((List.range 2).filter (fun i => decide (addMod n (addMod n w (2 * k)) (i + 1) ∈ W))).length =
          (W.filter (R_d3 w)).length := by
        have hleA1 : ((List.range 2).filter (fun i => decide (addMod n (addMod n w (2 * k)) (i + 1) ∈ W))).length ≤
            (W.filter (R_d3 w)).length := by
          apply length_le_of_inj _ _ (fun i => addMod n (addMod n w (2 * k)) (i + 1))
            (List.Pairwise.filter _ List.nodup_range)
          · intro i hi
            rw [List.mem_filter, List.mem_range] at hi
            rw [List.mem_filter]
            refine ⟨of_decide_eq_true hi.2, ?_⟩
            unfold R_d3 distCK; rw [decide_eq_true_eq, addMod_add, circDist_addMod_self w _ (by omega)]
            have hm : min (2 * k + (i + 1)) (n - (2 * k + (i + 1))) = 2 * k + 1 := by omega
            rw [hm]
            have : 2 * k + 1 + k - 1 = 3 * k := by omega
            rw [this, Nat.mul_div_cancel _ (by omega)]
          · intro i hi j hj heq
            rw [List.mem_filter, List.mem_range] at hi hj
            rw [addMod_add, addMod_add] at heq
            have hsm := congrArg (fun z => subMod n z w) heq
            simp only [subMod_addMod_self] at hsm
            rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hsm; omega
        have hleA2 : (W.filter (R_d3 w)).length ≤
            ((List.range 2).filter (fun i => decide (addMod n (addMod n w (2 * k)) (i + 1) ∈ W))).length := by
          apply length_le_of_inj _ _ (fun u => subMod n u w - (2 * k + 1))
            (List.Pairwise.filter _ hW.1)
          · intro u hu
            rw [List.mem_filter] at hu
            have hd3 : distCK n k u w = 3 := of_decide_eq_true hu.2
            have hcd_ge : 2 * k + 1 ≤ circDist n u w := by
              unfold distCK at hd3
              have := Nat.mul_div_le (circDist n u w + k - 1) k
              rw [hd3] at this; omega
            have hcd_le := circDist_le_half u w
            have hne' : u ≠ w := fun h => by rw [h, circDist_self] at hcd_ge; omega
            have hsum := subMod_add_subMod_symm u w hne'
            unfold circDist at hcd_ge
            rw [List.mem_filter, List.mem_range]
            refine ⟨by omega, decide_eq_true ?_⟩
            rw [addMod_add]
            have h1 : 2 * k + (subMod n u w - (2 * k + 1) + 1) = subMod n u w := by omega
            rw [h1, addMod_subMod]; exact hu.1
          · intro u hu v hv heq
            rw [List.mem_filter] at hu hv
            have hd3u : distCK n k u w = 3 := of_decide_eq_true hu.2
            have hd3v : distCK n k v w = 3 := of_decide_eq_true hv.2
            have hcu : 2 * k + 1 ≤ circDist n u w := by
              unfold distCK at hd3u; have := Nat.mul_div_le (circDist n u w + k - 1) k
              rw [hd3u] at this; omega
            have hcv : 2 * k + 1 ≤ circDist n v w := by
              unfold distCK at hd3v; have := Nat.mul_div_le (circDist n v w + k - 1) k
              rw [hd3v] at this; omega
            unfold circDist at hcu hcv
            have hsm_eq : subMod n u w = subMod n v w := by omega
            rw [← addMod_subMod u w, ← addMod_subMod v w, hsm_eq]
        omega
      -- Part B: |{0 ≤ i < 1 : isJumpSet (w + 2k + 1)}| = (W.filter (R_ck w)).length
      have hB : ((List.range 1).filter (fun i => isJumpSet n k W (addMod n (addMod n w (2 * k)) (i + 1)))).length =
          (W.filter (R_ck w)).length := by
        -- e = addMod n w (2 * k + 1)
        let e := addMod n (addMod n w (2 * k)) 1
        have hiff_u : ∀ u : Fin n, isJump n k u e = true ↔ R_ck w u = true := by
          intro u
          rw [hjump_w u e]
          unfold R_ck; rw [decide_eq_true_eq]
          have he_eq : e = addMod n w (2 * k + 1) := by unfold e; rw [addMod_add]
          rw [he_eq]
          constructor
          · rintro (h | h | h | h)
            · -- w + 2k + 1 = u + k => u = w + k + 1
              have h' : addMod n u k = addMod n (addMod n w (k + 1)) k := by
                rw [addMod_add]
                have heq1 : k + 1 + k = 2 * k + 1 := by omega
                rw [heq1]; exact h.symm
              have hu : u = addMod n w (k + 1) := addMod_inj k h'
              right; rw [hu, circDist_addMod_self w (k + 1) (by omega)]; omega
            · -- w + 2k + 1 = u + 2k => u = w + 1
              have h' : addMod n u (2 * k) = addMod n (addMod n w 1) (2 * k) := by
                rw [addMod_add]
                have heq1 : 1 + 2 * k = 2 * k + 1 := by omega
                rw [heq1]; exact h.symm
              have hu : u = addMod n w 1 := addMod_inj (2 * k) h'
              left; rw [hu, circDist_addMod_self w 1 (by omega)]; omega
            · -- w + 2k + 1 = u + 2k + 2 => w = u + 1
              have h' : addMod n w (2 * k + 1) = addMod n (addMod n u 1) (2 * k + 1) := by
                rw [addMod_add]
                have heq1 : 1 + (2 * k + 1) = 2 * k + 2 := by omega
                rw [heq1]; exact h
              have hw' : w = addMod n u 1 := addMod_inj (2 * k + 1) h'
              left; rw [circDist_symm, hw', circDist_addMod_self u 1 (by omega)]; omega
            · -- w + 2k + 1 = u + 3k + 2 => w = u + k + 1
              have h' : addMod n w (2 * k + 1) = addMod n (addMod n u (k + 1)) (2 * k + 1) := by
                rw [addMod_add]
                have heq1 : k + 1 + (2 * k + 1) = 3 * k + 2 := by omega
                rw [heq1]; exact h
              have hw' : w = addMod n u (k + 1) := addMod_inj (2 * k + 1) h'
              right; rw [circDist_symm, hw', circDist_addMod_self u (k + 1) (by omega)]; omega
          · intro hcd
            have hne' : u ≠ w := fun h => by rw [h, circDist_self] at hcd; omega
            have hsum := subMod_add_subMod_symm u w hne'
            unfold circDist at hcd
            rcases hcd with h1 | hk1
            · by_cases hcw : subMod n u w = 1
              · right; left
                have hu : u = addMod n w 1 := by rw [← hcw, addMod_subMod]
                rw [hu, addMod_add]; congr 1; omega
              · have hccw : subMod n w u = 1 := by omega
                right; right; left
                have hw' : w = addMod n u 1 := by rw [← hccw, addMod_subMod]
                rw [hw', addMod_add]; congr 1; omega
            · by_cases hcw : subMod n u w = k + 1
              · left
                have hu : u = addMod n w (k + 1) := by rw [← hcw, addMod_subMod]
                rw [hu, addMod_add]; congr 1; omega
              · have hccw : subMod n w u = k + 1 := by omega
                right; right; right
                have hw' : w = addMod n u (k + 1) := by rw [← hccw, addMod_subMod]
                rw [hw', addMod_add]; congr 1; omega
        -- At most one u ∈ W satisfies isJump n k u e = true (by hdisj!)
        have hlen_le1 : (W.filter (R_ck w)).length ≤ 1 := by
          have hle : (W.filter (R_ck w)).length ≤ [()].length := by
            apply length_le_of_inj _ _ (fun _ => ()) (List.Pairwise.filter _ hW.1)
            · intro _ _; exact List.mem_cons_self ..
            · intro u1 hu1 u2 hu2 _
              rw [List.mem_filter] at hu1 hu2
              by_cases heq : u1 = u2
              · exact heq
              · exfalso
                exact hdisj u1 hu1.1 u2 hu2.1 heq e ⟨(hiff_u u1).mpr hu1.2, (hiff_u u2).mpr hu2.2⟩
          simpa using hle
        -- And (W.filter (R_ck w)).length ≥ 1 iff isJumpSet n k W e = true
        have hrange1 : ((List.range 1).filter (fun i => isJumpSet n k W (addMod n (addMod n w (2 * k)) (i + 1)))).length =
            if isJumpSet n k W e = true then 1 else 0 := by
          have hr1 : List.range 1 = [0] := rfl
          rw [hr1]
          cases h : isJumpSet n k W e <;> simp [e, h]
        rw [hrange1]
        by_cases hj : isJumpSet n k W e = true
        · simp only [hj, ↓reduceIte]
          rcases List.any_eq_true.mp hj with ⟨u, huW, hju⟩
          have hm : u ∈ W.filter (R_ck w) := List.mem_filter.mpr ⟨huW, (hiff_u u).mp hju⟩
          have hpos := List.length_pos_of_mem hm
          omega
        · simp only [hj, Bool.false_eq_true, ↓reduceIte]
          cases hf : W.filter (R_ck w) with
          | nil => rfl
          | cons u us =>
            exfalso
            have hm : u ∈ W.filter (R_ck w) := by rw [hf]; exact List.mem_cons_self ..
            have hup := List.mem_filter.mp hm
            apply hj
            unfold isJumpSet; rw [List.any_eq_true]
            exact ⟨u, hup.1, (hiff_u u).mpr hup.2⟩
      omega
    -- Sum hper_w over W
    have hsum_w : (W.map (fun w => (W.filter (R_d3 w)).length)).sum +
        (W.map (fun w => (W.filter (R_ck w)).length)).sum = W.length := by
      have hgen : ∀ L : List (Fin n),
          (∀ w ∈ L, (W.filter (R_d3 w)).length + (W.filter (R_ck w)).length = 1) →
          (L.map (fun w => (W.filter (R_d3 w)).length)).sum +
          (L.map (fun w => (W.filter (R_ck w)).length)).sum = L.length := by
        intro L hL
        induction L with
        | nil => simp
        | cons w ws ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have hw := hL w (List.mem_cons_self ..)
          have hws := ih (fun u hu => hL u (List.mem_cons_of_mem w hu))
          omega
      exact hgen W hper_w
    have heven1 : (W.map (fun w => (W.filter (R_d3 w)).length)).sum % 2 = 0 := by
      apply even_sum_symm_irrefl W R_d3 hW.1
      · intro a b; unfold R_d3; rw [distCK_symm]
      · intro a; unfold R_d3; rw [distCK_self (by omega)]; rfl
    have heven2 : (W.map (fun w => (W.filter (R_ck w)).length)).sum % 2 = 0 := by
      apply even_sum_symm_irrefl W R_ck hW.1
      · intro a b; unfold R_ck; rw [circDist_symm]
      · intro a; unfold R_ck; rw [circDist_self]; rfl
    omega

end CirculantMetricDim
