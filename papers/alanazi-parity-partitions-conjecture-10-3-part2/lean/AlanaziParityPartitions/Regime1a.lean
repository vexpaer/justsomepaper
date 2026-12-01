import AlanaziParityPartitions.DP

/-!
# Regime 1a Closure (`n = 23` and `25 ≤ n ≤ 58`) via Exact Verified DP
-/

namespace AlanaziParityPartitions

theorem p_ou_ed_BW_decomp (n : Nat) :
    p_ou_ed_BW n = p_o n +
      sumList ((List.range (n / 2)).map fun k0 =>
        let k := k0 + 1
        sumList ((List.range (n - 2 * k + 1)).map fun s =>
          (evenDistEnum (2 * (k + 1)) (2 * (n / 2)) s).length *
          (oddEnum 1 (2 * k) (n - 2 * k - s)).length)) := by
  let rhsList : List (List Nat × List Nat) :=
    (oddEnum 1 n n).map (fun o => ([], o)) ++
    (List.range (n / 2)).flatMap fun k0 =>
      let k := k0 + 1
      (List.range (n - 2 * k + 1)).flatMap fun s =>
        (evenDistEnum (2 * (k + 1)) (2 * (n / 2)) s).flatMap fun evs =>
          (oddEnum 1 (2 * k) (n - 2 * k - s)).map fun odds =>
            (evs ++ [2 * k], odds)
  have hlen_rhs : rhsList.length = p_o n +
      sumList ((List.range (n / 2)).map fun k0 =>
        let k := k0 + 1
        sumList ((List.range (n - 2 * k + 1)).map fun s =>
          (evenDistEnum (2 * (k + 1)) (2 * (n / 2)) s).length *
          (oddEnum 1 (2 * k) (n - 2 * k - s)).length)) := by
    unfold rhsList
    rw [List.length_append, List.length_map]
    congr 1
    rw [length_flatMap_sum]
    congr 1
    apply List.map_congr_left
    intro k0 _
    rw [length_flatMap_sum]
    congr 1
    apply List.map_congr_left
    intro s _
    rw [length_flatMap_sum]
    have hmul : ∀ (L : List (List Nat)) (c : Nat),
        sumList (L.map (fun _ => c)) = L.length * c := by
      intro L c; induction L with
      | nil => simp
      | cons _ tl ih => simp [ih, Nat.succ_mul]; omega
    have hmap : (evenDistEnum (2 * (k0 + 1 + 1)) (2 * (n / 2)) s).map
        (fun evs => ((oddEnum 1 (2 * (k0 + 1)) (n - 2 * (k0 + 1) - s)).map fun odds => (evs ++ [2 * (k0 + 1)], odds)).length) =
        (evenDistEnum (2 * (k0 + 1 + 1)) (2 * (n / 2)) s).map
        (fun _ => (oddEnum 1 (2 * (k0 + 1)) (n - 2 * (k0 + 1) - s)).length) := by
      apply List.map_congr_left; intro _ _; exact List.length_map ..
    rw [hmap, hmul]
  rw [← hlen_rhs]
  have hnd_rhs : Nodup rhsList := by
    apply nodup_append
    · exact nodup_map (fun _ _ _ _ h => (Prod.mk.inj h).2) (nodup_oddEnum 1 n n)
    · apply nodup_flatMap (nodup_range _)
      · intro k0 _
        apply nodup_flatMap (nodup_range _)
        · intro s _
          apply nodup_flatMap (nodup_evenDistEnum _ _ _ (by omega))
          · intro evs _
            exact nodup_map (fun _ _ _ _ h => (Prod.mk.inj h).2) (nodup_oddEnum _ _ _)
          · intro e1 _ e2 _ hne p hp1 hp2
            rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hp2 with ⟨_, _, h2⟩
            exact hne (List.append_cancel_right (Prod.mk.inj h2).1.symm)
        · intro s1 _ s2 _ hne p hp1 hp2
          rcases List.mem_flatMap.mp hp1 with ⟨e1, he1, hp1'⟩
          rcases List.mem_map.mp hp1' with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨e2, he2, hp2'⟩
          rcases List.mem_map.mp hp2' with ⟨_, _, h2⟩
          have heq : e2 = e1 := List.append_cancel_right (Prod.mk.inj h2).1
          subst heq
          have hs1 := ((mem_evenDistEnum _ _ _ _ (by omega)).mp he1).1
          have hs2 := ((mem_evenDistEnum _ _ _ _ (by omega)).mp he2).1
          omega
      · intro k1 _ k2 _ hne p hp1 hp2
        rcases List.mem_flatMap.mp hp1 with ⟨_, _, hp1'⟩
        rcases List.mem_flatMap.mp hp1' with ⟨e1, _, hp1''⟩
        rcases List.mem_map.mp hp1'' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hp2 with ⟨_, _, hp2'⟩
        rcases List.mem_flatMap.mp hp2' with ⟨e2, _, hp2''⟩
        rcases List.mem_map.mp hp2'' with ⟨_, _, h2⟩
        have hlast := congrArg List.getLast! (Prod.mk.inj h2).1
        rw [getLast!_append_singleton, getLast!_append_singleton] at hlast
        omega
    · intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨_, _, hp2'⟩
      rcases List.mem_flatMap.mp hp2' with ⟨_, _, hp2''⟩
      rcases List.mem_flatMap.mp hp2'' with ⟨e, _, hp2'''⟩
      rcases List.mem_map.mp hp2''' with ⟨_, _, h2⟩
      have h1 := (Prod.mk.inj h2).1
      cases e <;> simp at h1
  apply length_eq_of_bij_nodup id id (nodup_pouEdBWEnum n) hnd_rhs
  · intro ⟨evs, odds⟩ hp
    have ⟨hsum, hde, hale, hdo, halo, hsep⟩ := (mem_pouEdBWEnum n _).mp hp
    unfold rhsList
    rw [List.mem_append]
    cases evs with
    | nil =>
      left
      exact List.mem_map.mpr ⟨odds, (mem_oddEnum 1 n n odds).mpr ⟨by simp at hsum; exact hsum, hdo, halo⟩, rfl⟩
    | cons e0 tl =>
      right
      have hne : e0 :: tl ≠ [] := by simp
      have hrec := dropLast_append_getLast! (e0 :: tl) hne
      let el := (e0 :: tl).getLast!
      have hel_mem : el ∈ e0 :: tl := hrec ▸ List.mem_append_right _ (List.mem_cons_self ..)
      have ⟨hel2, helev⟩ := hale el hel_mem
      have hel_le : el ≤ n := strictDesc_le_bound hde el hel_mem
      let k := el / 2
      have hk_eq : 2 * k = el := by omega
      let k0 := k - 1
      have hk0_lt : k0 < n / 2 := by omega
      have hsum_split : sumList (e0 :: tl).dropLast + el = sumList (e0 :: tl) := by
        have := congrArg sumList hrec
        rw [sumList_append] at this
        simp only [sumList_cons, sumList_nil, Nat.add_zero] at this
        exact this
      have hde_app : StrictDesc n ((e0 :: tl).dropLast ++ [el]) := hrec.symm ▸ hde
      rw [List.mem_flatMap]
      refine ⟨k0, List.mem_range.mpr hk0_lt, ?_⟩
      rw [List.mem_flatMap]
      refine ⟨sumList (e0 :: tl).dropLast, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨(e0 :: tl).dropLast, ?_, ?_⟩
      · apply (mem_evenDistEnum _ _ _ _ (by omega)).mpr
        refine ⟨rfl, ?_, ?_⟩
        · have hsd_pre : ∀ (b : Nat) (us vs : List Nat), StrictDesc b (us ++ vs) → StrictDesc b us := by
            intro b us vs h
            induction us generalizing b with
            | nil => trivial
            | cons a us ih => exact ⟨h.1, fun y hy => h.2.1 y (List.mem_append_left _ hy), ih a h.2.2⟩
          have hd0 := hsd_pre n (e0 :: tl).dropLast [el] hde_app
          cases hdl : (e0 :: tl).dropLast with
          | nil => trivial
          | cons a rest =>
            rw [hdl] at hd0
            have ha_mem : a ∈ e0 :: tl := by rw [← hrec, hdl]; simp
            have ha_ev := (hale a ha_mem).2
            have ha_le : a ≤ n := hd0.1
            exact ⟨by omega, hd0.2.1, hd0.2.2⟩
        · intro x hx
          have hx_mem : x ∈ e0 :: tl := hrec ▸ List.mem_append_left _ hx
          have hx_ev := (hale x hx_mem).2
          have hx_gt : el < x := by
            have haux : ∀ (b : Nat) (us : List Nat), StrictDesc b (us ++ [el]) → ∀ y ∈ us, el < y := by
              intro b us h y hy
              induction us generalizing b with
              | nil => cases hy
              | cons a us ih =>
                cases hy with
                | head => exact h.2.1 el (by simp)
                | tail _ h' => exact ih a h.2.2 h'
            exact haux n (e0 :: tl).dropLast hde_app x hx
          exact ⟨by omega, hx_ev⟩
      · rw [List.mem_map]
        refine ⟨odds, ?_, ?_⟩
        · apply (mem_oddEnum _ _ _ _).mpr
          have hso : sumList odds = n - 2 * (k0 + 1) - sumList (e0 :: tl).dropLast := by omega
          refine ⟨hso, ?_, halo⟩
          cases odds with
          | nil => trivial
          | cons o otl =>
            have hlt := hsep el hel_mem o (List.mem_cons_self ..)
            exact ⟨by omega, hdo.2⟩
        · exact Prod.ext (by rw [show 2 * (k0 + 1) = el by omega]; exact hrec) rfl
  · intro ⟨evs, odds⟩ hp
    unfold rhsList at hp
    rcases List.mem_append.mp hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨o, ho, hpair⟩
      have ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have ⟨hsum, hdo, halo⟩ := (mem_oddEnum 1 n n o).mp ho
      exact (mem_pouEdBWEnum n ([], o)).mpr ⟨by simp [hsum], trivial, (fun _ h => by cases h), hdo, halo, (fun _ h => by cases h)⟩
    · rcases List.mem_flatMap.mp h2 with ⟨k0, hk0, h2'⟩
      rcases List.mem_flatMap.mp h2' with ⟨s, hs, h2''⟩
      rcases List.mem_flatMap.mp h2'' with ⟨pre, hpre, h2'''⟩
      rcases List.mem_map.mp h2''' with ⟨o, ho, hpair⟩
      have ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hk0_lt := List.mem_range.mp hk0
      have hs_lt := List.mem_range.mp hs
      have ⟨hsp, hdp, halp⟩ := (mem_evenDistEnum _ _ _ _ (by omega)).mp hpre
      have ⟨hso, hdo, halo⟩ := (mem_oddEnum _ _ _ _).mp ho
      apply (mem_pouEdBWEnum n _).mpr
      refine ⟨by rw [sumList_append]; simp [hsp, hso]; omega, ?_, ?_, weakDesc_mono (by omega) hdo, halo, ?_⟩
      · have hsd_app : ∀ (b : Nat) (us : List Nat), StrictDesc b us →
            (∀ u ∈ us, 2 * (k0 + 1) < u) → 2 * (k0 + 1) ≤ b →
            StrictDesc b (us ++ [2 * (k0 + 1)]) := by
          intro b us h hu hb
          induction us generalizing b with
          | nil => exact ⟨hb, (fun _ h => by cases h), trivial⟩
          | cons a us ih =>
            refine ⟨h.1, ?_, ih a h.2.2 (fun u h' => hu u (List.mem_cons_of_mem a h')) (Nat.le_of_lt (hu a (List.mem_cons_self ..)))⟩
            intro y hy
            rcases List.mem_append.mp hy with h' | h'
            · exact h.2.1 y h'
            · simp at h'; subst h'; exact hu a (List.mem_cons_self ..)
        exact hsd_app n pre (strictDesc_mono (by omega) hdp) (fun u hu => by have := (halp u hu).1; omega) (by omega)
      · intro e he
        rcases List.mem_append.mp he with h' | h'
        · have := halp e h'; omega
        · simp at h'; omega
      · intro e he x hx
        have hx_le : x ≤ 2 * (k0 + 1) := weakDesc_le_bound hdo x hx
        have hx_odd := (halo x hx).2
        rcases List.mem_append.mp he with h' | h'
        · have := (halp e h').1; omega
        · simp at h'; omega
  · intro _ _; rfl
  · intro _ _; rfl

theorem p_ed_ou_BW_decomp (n : Nat) :
    p_ed_ou_BW n = p_o n +
      sumList ((List.range (n / 2)).map fun k0 =>
        let k := k0 + 1
        sumList ((List.range (n - 2 * k + 1)).map fun s =>
          (evenDistEnum 2 (2 * k0) s).length *
          p_o_ge (2 * k + 1) (n - 2 * k - s))) := by
  let rhsList : List (List Nat × List Nat) :=
    (oddEnum 1 n n).map (fun o => (o, [])) ++
    (List.range (n / 2)).flatMap fun k0 =>
      let k := k0 + 1
      (List.range (n - 2 * k + 1)).flatMap fun s =>
        (evenDistEnum 2 (2 * k0) s).flatMap fun tail =>
          (oddEnum (2 * k + 1) (n - 2 * k - s) (n - 2 * k - s)).map fun odds =>
            (odds, (2 * k) :: tail)
  have hlen_rhs : rhsList.length = p_o n +
      sumList ((List.range (n / 2)).map fun k0 =>
        let k := k0 + 1
        sumList ((List.range (n - 2 * k + 1)).map fun s =>
          (evenDistEnum 2 (2 * k0) s).length *
          p_o_ge (2 * k + 1) (n - 2 * k - s))) := by
    unfold rhsList
    rw [List.length_append, List.length_map]
    congr 1
    rw [length_flatMap_sum]
    congr 1
    apply List.map_congr_left
    intro k0 _
    rw [length_flatMap_sum]
    congr 1
    apply List.map_congr_left
    intro s _
    rw [length_flatMap_sum]
    have hmul : ∀ (L : List (List Nat)) (c : Nat),
        sumList (L.map (fun _ => c)) = L.length * c := by
      intro L c; induction L with
      | nil => simp
      | cons _ tl ih => simp [ih, Nat.succ_mul]; omega
    have hmap : (evenDistEnum 2 (2 * k0) s).map
        (fun tail => ((oddEnum (2 * (k0 + 1) + 1) (n - 2 * (k0 + 1) - s) (n - 2 * (k0 + 1) - s)).map
          fun odds => (odds, (2 * (k0 + 1)) :: tail)).length) =
        (evenDistEnum 2 (2 * k0) s).map (fun _ => p_o_ge (2 * (k0 + 1) + 1) (n - 2 * (k0 + 1) - s)) := by
      apply List.map_congr_left; intro _ _; exact List.length_map ..
    rw [hmap, hmul]
  rw [← hlen_rhs]
  have hnd_rhs : Nodup rhsList := by
    apply nodup_append
    · exact nodup_map (fun _ _ _ _ h => (Prod.mk.inj h).1) (nodup_oddEnum 1 n n)
    · apply nodup_flatMap (nodup_range _)
      · intro k0 _
        apply nodup_flatMap (nodup_range _)
        · intro s _
          apply nodup_flatMap (nodup_evenDistEnum 2 _ _ (by omega))
          · intro tail _
            exact nodup_map (fun _ _ _ _ h => (Prod.mk.inj h).1) (nodup_oddEnum _ _ _)
          · intro t1 _ t2 _ hne p hp1 hp2
            rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
            rcases List.mem_map.mp hp2 with ⟨_, _, h2⟩
            exact hne (List.cons.inj (Prod.mk.inj h2).2).2.symm
        · intro s1 _ s2 _ hne p hp1 hp2
          rcases List.mem_flatMap.mp hp1 with ⟨t1, ht1, hp1'⟩
          rcases List.mem_map.mp hp1' with ⟨_, _, rfl⟩
          rcases List.mem_flatMap.mp hp2 with ⟨t2, ht2, hp2'⟩
          rcases List.mem_map.mp hp2' with ⟨_, _, h2⟩
          have heq : t2 = t1 := (List.cons.inj (Prod.mk.inj h2).2).2
          subst heq
          have hs1 := ((mem_evenDistEnum 2 _ _ _ (by omega)).mp ht1).1
          have hs2 := ((mem_evenDistEnum 2 _ _ _ (by omega)).mp ht2).1
          omega
      · intro k1 _ k2 _ hne p hp1 hp2
        rcases List.mem_flatMap.mp hp1 with ⟨_, _, hp1'⟩
        rcases List.mem_flatMap.mp hp1' with ⟨_, _, hp1''⟩
        rcases List.mem_map.mp hp1'' with ⟨_, _, rfl⟩
        rcases List.mem_flatMap.mp hp2 with ⟨_, _, hp2'⟩
        rcases List.mem_flatMap.mp hp2' with ⟨_, _, hp2''⟩
        rcases List.mem_map.mp hp2'' with ⟨_, _, h2⟩
        have hhd := (List.cons.inj (Prod.mk.inj h2).2).1
        omega
    · intro p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_flatMap.mp hp2 with ⟨_, _, hp2'⟩
      rcases List.mem_flatMap.mp hp2' with ⟨_, _, hp2''⟩
      rcases List.mem_flatMap.mp hp2'' with ⟨_, _, hp2'''⟩
      rcases List.mem_map.mp hp2''' with ⟨_, _, h2⟩
      have h1 := (Prod.mk.inj h2).2
      cases h1
  apply length_eq_of_bij_nodup id id (nodup_pedOuBWEnum n) hnd_rhs
  · intro ⟨odds, evs⟩ hp
    have ⟨hsum, hdo, halo, hde, hale, hsep⟩ := (mem_pedOuBWEnum n _).mp hp
    unfold rhsList
    rw [List.mem_append]
    cases evs with
    | nil =>
      left
      exact List.mem_map.mpr ⟨odds, (mem_oddEnum 1 n n odds).mpr ⟨by simp at hsum; exact hsum, hdo, halo⟩, rfl⟩
    | cons e1 tl =>
      right
      have ⟨he1_ge, he1_ev⟩ := hale e1 (List.mem_cons_self ..)
      have he1_le : e1 ≤ n := hde.1
      let k := e1 / 2
      have hk_eq : 2 * k = e1 := by omega
      let k0 := k - 1
      rw [List.mem_flatMap]
      refine ⟨k0, List.mem_range.mpr (by omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨sumList tl, List.mem_range.mpr (by simp at hsum; omega), ?_⟩
      rw [List.mem_flatMap]
      refine ⟨tl, ?_, ?_⟩
      · apply (mem_evenDistEnum 2 (2 * k0) (sumList tl) tl (by omega)).mpr
        refine ⟨rfl, ?_, fun x hx => hale x (List.mem_cons_of_mem e1 hx)⟩
        cases tl with
        | nil => trivial
        | cons b rest =>
          have hb_lt : b < e1 := hde.2.1 b (List.mem_cons_self ..)
          have hb_ev := (hale b (List.mem_cons_of_mem e1 (List.mem_cons_self ..))).2
          exact ⟨by omega, hde.2.2.2.1, hde.2.2.2.2⟩
      · rw [List.mem_map]
        refine ⟨odds, ?_, ?_⟩
        · apply (mem_oddEnum _ _ _ _).mpr
          have hso : sumList odds = n - 2 * (k0 + 1) - sumList tl := by simp at hsum; omega
          refine ⟨hso, ?_, fun o ho => ⟨by have := hsep o ho e1 (List.mem_cons_self ..); omega, (halo o ho).2⟩⟩
          cases odds with
          | nil => trivial
          | cons o otl => exact ⟨by simp at hso; omega, hdo.2⟩
        · exact Prod.ext rfl (by rw [show 2 * (k0 + 1) = e1 by omega]; rfl)
  · intro ⟨odds, evs⟩ hp
    unfold rhsList at hp
    rcases List.mem_append.mp hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨o, ho, hpair⟩
      have ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have ⟨hsum, hdo, halo⟩ := (mem_oddEnum 1 n n o).mp ho
      exact (mem_pedOuBWEnum n (o, [])).mpr ⟨by simp [hsum], hdo, halo, trivial, (fun _ h => by cases h), (fun _ _ _ h => by cases h)⟩
    · rcases List.mem_flatMap.mp h2 with ⟨k0, hk0, h2'⟩
      rcases List.mem_flatMap.mp h2' with ⟨s, hs, h2''⟩
      rcases List.mem_flatMap.mp h2'' with ⟨tl, htl, h2'''⟩
      rcases List.mem_map.mp h2''' with ⟨o, ho, hpair⟩
      have ⟨rfl, rfl⟩ := Prod.mk.inj hpair
      have hk0_lt := List.mem_range.mp hk0
      have hs_lt := List.mem_range.mp hs
      have ⟨hst, hdt, halt⟩ := (mem_evenDistEnum 2 (2 * k0) s tl (by omega)).mp htl
      have ⟨hso, hdo, halo⟩ := (mem_oddEnum _ _ _ _).mp ho
      apply (mem_pedOuBWEnum n _).mpr
      refine ⟨by simp [hso, hst]; omega, weakDesc_mono (by omega) hdo,
        (fun x hx => ⟨by have := (halo x hx).1; omega, (halo x hx).2⟩),
        ⟨by omega, (fun y hy => by have := strictDesc_le_bound hdt y hy; omega), strictDesc_mono (by omega) hdt⟩,
        ?_, ?_⟩
      · intro e he
        cases he with
        | head => omega
        | tail _ h' => exact halt e h'
      · intro x hx e he
        have hx_ge := (halo x hx).1
        cases he with
        | head => omega
        | tail _ h' => have := strictDesc_le_bound hdt e h'; omega
  · intro _ _; rfl
  · intro _ _; rfl

/-! ### Commutativity of `addDistStep` for Reverse-Scan `evFrom` -/

theorem addDistStep_comm (w₁ w₂ : Nat) (L : List Nat) :
    addDistStep w₁ (addDistStep w₂ L) = addDistStep w₂ (addDistStep w₁ L) := by
  have hlen1 : (addDistStep w₁ (addDistStep w₂ L)).length = L.length := by
    rw [length_addDistStep, length_addDistStep]
  have hlen2 : (addDistStep w₂ (addDistStep w₁ L)).length = L.length := by
    rw [length_addDistStep, length_addDistStep]
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have hi : i < L.length := by omega
  have hget : ∀ (xs : List Nat) (j : Nat) (hj : j < xs.length), xs[j] = xs[j]! := by
    intro xs j hj; simp [hj]
  rw [hget _ i hi1, hget _ i hi2]
  rw [getElem!_addDistStep w₁ (addDistStep w₂ L) i (by rw [length_addDistStep]; exact hi),
      getElem!_addDistStep w₂ (addDistStep w₁ L) i (by rw [length_addDistStep]; exact hi),
      getElem!_addDistStep w₂ L i hi,
      getElem!_addDistStep w₁ L i hi]
  by_cases h1 : w₁ ≤ i <;> by_cases h2 : w₂ ≤ i
  · simp only [h1, h2, ↓reduceIte]
    rw [getElem!_addDistStep w₂ L (i - w₁) (by omega),
        getElem!_addDistStep w₁ L (i - w₂) (by omega)]
    by_cases h12 : w₁ + w₂ ≤ i
    · have ha : w₂ ≤ i - w₁ := by omega
      have hb : w₁ ≤ i - w₂ := by omega
      have heq : i - w₁ - w₂ = i - w₂ - w₁ := by omega
      simp only [ha, hb, ↓reduceIte, heq]; omega
    · have ha : ¬(w₂ ≤ i - w₁) := by omega
      have hb : ¬(w₁ ≤ i - w₂) := by omega
      simp only [ha, hb, ↓reduceIte]; omega
  · simp only [h1, h2, ↓reduceIte]
    rw [getElem!_addDistStep w₂ L (i - w₁) (by omega)]
    have ha : ¬(w₂ ≤ i - w₁) := by omega
    simp only [ha, ↓reduceIte]; omega
  · simp only [h1, h2, ↓reduceIte]
    rw [getElem!_addDistStep w₁ L (i - w₂) (by omega)]
    have hb : ¬(w₁ ≤ i - w₂) := by omega
    simp only [hb, ↓reduceIte]; omega
  · simp only [h1, h2, ↓reduceIte]

theorem evenDistTable_lt (N a b : Nat) (h : b < a) :
    evenDistTable N a b = 1 :: List.replicate N 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    unfold evenDistTable
    simp only [h, ↓reduceIte]
    exact ih (by omega)

theorem evenDistTable_step_a (N a b : Nat) (ha : 1 ≤ a) (hab : a ≤ b) :
    evenDistTable N a b = addDistStep (2 * a) (evenDistTable N (a + 1) b) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases hEq : b + 1 = a
    · subst hEq
      conv => lhs; unfold evenDistTable
      simp only [show ¬(b + 1 < b + 1) by omega, ↓reduceIte]
      rw [evenDistTable_lt N (b + 1) b (by omega),
          evenDistTable_lt N (b + 1 + 1) (b + 1) (by omega)]
    · have hle : a ≤ b := by omega
      conv => lhs; unfold evenDistTable
      conv => rhs; arg 2; unfold evenDistTable
      simp only [show ¬(b + 1 < a) by omega, show ¬(b + 1 < a + 1) by omega, ↓reduceIte]
      rw [ih hle, addDistStep_comm]

def poGeTable (N : Nat) : Nat → List Nat
  | 0 => poTable N
  | r + 1 => diffStep (2 * r + 1) (poGeTable N r)

theorem length_poGeTable (N r : Nat) : (poGeTable N r).length = N + 1 := by
  induction r with
  | zero => exact length_poTableSteps N _
  | succ r ih => rw [poGeTable, length_diffStep, ih]

theorem getElem!_poGeTable (N r : Nat) :
    ∀ i ≤ N, (poGeTable N r)[i]! = p_o_ge (2 * r + 1) i := by
  induction r with
  | zero => intro i hi; exact getElem!_poTable N i hi
  | succ r ih => exact getElem!_diffStep_po_ge (r := r) (length_poGeTable N r) ih

/-! ### Zero-Duplication Certificate Tables for `N = 58` -/

def certPoSteps : List (List Nat) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
  [1, 1, 1, 2, 2, 2, 3, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 7, 8, 8, 8, 9, 9, 9, 10, 10, 10, 11, 11, 11, 12, 12, 12, 13, 13, 13, 14, 14, 14, 15, 15, 15, 16, 16, 16, 17, 17, 17, 18, 18, 18, 19, 19, 19, 20, 20],
  [1, 1, 1, 2, 2, 3, 4, 4, 5, 6, 7, 8, 9, 10, 11, 13, 14, 15, 17, 18, 20, 22, 23, 25, 27, 29, 31, 33, 35, 37, 40, 42, 44, 47, 49, 52, 55, 57, 60, 63, 66, 69, 72, 75, 78, 82, 85, 88, 92, 95, 99, 103, 106, 110, 114, 118, 122, 126, 130],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 7, 9, 10, 12, 14, 16, 19, 21, 24, 27, 30, 34, 38, 42, 46, 51, 56, 61, 67, 73, 79, 86, 93, 100, 108, 116, 125, 134, 143, 153, 163, 174, 185, 197, 209, 221, 235, 248, 262, 277, 292, 308, 324, 341, 358, 376, 395, 414, 434, 454],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 11, 14, 16, 19, 23, 26, 30, 35, 40, 45, 52, 58, 65, 74, 82, 91, 102, 113, 124, 138, 151, 165, 182, 198, 216, 236, 256, 277, 301, 325, 350, 379, 407, 437, 471, 504, 539, 578, 617, 658, 703, 748, 795, 847, 899, 953, 1012, 1071],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 17, 21, 25, 29, 34, 40, 46, 53, 62, 70, 80, 91, 103, 116, 131, 147, 164, 184, 204, 227, 252, 278, 307, 339, 372, 408, 448, 489, 534, 583, 634, 689, 749, 811, 878, 950, 1025, 1106, 1192, 1282, 1378, 1481, 1588, 1702, 1823, 1949],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 26, 31, 36, 43, 50, 58, 68, 78, 90, 103, 118, 134, 153, 173, 195, 220, 247, 277, 310, 346, 385, 429, 475, 526, 582, 642, 707, 778, 854, 936, 1026, 1121, 1224, 1335, 1454, 1581, 1718, 1864, 2020, 2188, 2366, 2556, 2759, 2975],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 37, 45, 52, 61, 72, 83, 96, 111, 128, 146, 168, 191, 217, 247, 279, 314, 355, 398, 446, 501, 558, 622, 693, 770, 853, 946, 1045, 1153, 1273, 1400, 1538, 1690, 1852, 2027, 2219, 2422, 2642, 2881, 3136, 3409, 3705, 4020],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 53, 63, 74, 86, 100, 116, 134, 154, 178, 203, 232, 265, 301, 341, 387, 436, 492, 554, 621, 696, 779, 870, 969, 1080, 1199, 1331, 1476, 1632, 1803, 1991, 2193, 2414, 2655, 2914, 3196, 3502, 3832, 4188, 4575, 4989],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 75, 88, 102, 119, 138, 159, 184, 211, 242, 277, 316, 359, 409, 463, 524, 592, 667, 750, 843, 945, 1057, 1182, 1318, 1469, 1635, 1816, 2014, 2233, 2470, 2730, 3014, 3323, 3659, 4026, 4424, 4855, 5325, 5832],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 103, 121, 140, 162, 188, 216, 248, 285, 326, 371, 424, 481, 546, 619, 699, 788, 889, 999, 1121, 1258, 1407, 1572, 1756, 1956, 2176, 2421, 2686, 2978, 3299, 3649, 4030, 4450, 4905, 5401, 5944, 6531],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 141, 164, 190, 219, 252, 290, 332, 379, 434, 493, 561, 637, 721, 815, 921, 1037, 1167, 1312, 1471, 1648, 1845, 2060, 2298, 2562, 2850, 3168, 3518, 3901, 4320, 4782, 5284, 5835, 6437, 7092],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 191, 221, 254, 293, 336, 384, 440, 501, 571, 649, 736, 833, 943, 1064, 1199, 1350, 1517, 1702, 1909, 2136, 2387, 2666, 2972, 3310, 3683, 4092, 4541, 5036, 5577, 6171, 6821, 7532],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 255, 295, 338, 387, 444, 506, 577, 657, 746, 845, 958, 1082, 1221, 1377, 1549, 1740, 1955, 2190, 2451, 2742, 3061, 3414, 3805, 4234, 4706, 5228, 5799, 6426, 7116, 7870],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 339, 389, 446, 509, 581, 662, 752, 853, 968, 1094, 1236, 1395, 1571, 1767, 1987, 2228, 2497, 2796, 3125, 3490, 3894, 4338, 4828, 5370, 5964, 6618, 7338, 8126],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 447, 511, 583, 665, 756, 858, 974, 1102, 1246, 1407, 1586, 1785, 2009, 2255, 2529, 2834, 3171, 3544, 3958, 4414, 4917, 5474, 6086, 6760, 7503, 8318],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 584, 667, 758, 861, 978, 1107, 1252, 1415, 1596, 1797, 2024, 2273, 2551, 2861, 3203, 3582, 4004, 4468, 4981, 5550, 6175, 6864, 7625, 8460],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 759, 863, 980, 1110, 1256, 1420, 1602, 1805, 2034, 2285, 2566, 2879, 3225, 3609, 4036, 4506, 5027, 5604, 6239, 6940, 7714, 8564],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 981, 1112, 1258, 1423, 1606, 1810, 2040, 2293, 2576, 2891, 3240, 3627, 4058, 4533, 5059, 5642, 6285, 6994, 7778, 8640],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1259, 1425, 1608, 1813, 2044, 2298, 2582, 2899, 3250, 3639, 4073, 4551, 5081, 5669, 6317, 7032, 7824, 8694],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1609, 1815, 2046, 2301, 2586, 2904, 3256, 3647, 4083, 4563, 5096, 5687, 6339, 7059, 7856, 8732],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2047, 2303, 2588, 2907, 3260, 3652, 4089, 4571, 5106, 5699, 6354, 7077, 7878, 8759],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2589, 2909, 3262, 3655, 4093, 4576, 5112, 5707, 6364, 7089, 7893, 8777],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3263, 3657, 4095, 4579, 5116, 5712, 6370, 7097, 7903, 8789],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4096, 4581, 5118, 5715, 6374, 7102, 7909, 8797],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5119, 5717, 6376, 7105, 7913, 8802],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6377, 7107, 7915, 8805],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7916, 8807],
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808]
]
def certPoGe : List (List Nat) := [
  [1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 10, 12, 15, 18, 22, 27, 32, 38, 46, 54, 64, 76, 89, 104, 122, 142, 165, 192, 222, 256, 296, 340, 390, 448, 512, 585, 668, 760, 864, 982, 1113, 1260, 1426, 1610, 1816, 2048, 2304, 2590, 2910, 3264, 3658, 4097, 4582, 5120, 5718, 6378, 7108, 7917, 8808],
  [1, 0, 0, 1, 0, 1, 1, 1, 1, 2, 2, 2, 3, 3, 4, 5, 5, 6, 8, 8, 10, 12, 13, 15, 18, 20, 23, 27, 30, 34, 40, 44, 50, 58, 64, 73, 83, 92, 104, 118, 131, 147, 166, 184, 206, 232, 256, 286, 320, 354, 394, 439, 485, 538, 598, 660, 730, 809, 891],
  [1, 0, 0, 0, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 13, 14, 16, 18, 20, 23, 25, 28, 31, 35, 39, 43, 48, 53, 59, 66, 72, 80, 88, 98, 108, 119, 131, 144, 159, 175, 192, 211, 231],
  [1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 2, 3, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 8, 9, 10, 11, 12, 13, 15, 16, 18, 20, 22, 24, 27, 29, 32, 35, 39, 42, 47, 51, 56, 61, 67, 73, 80, 87],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 2, 3, 2, 4, 3, 4, 4, 5, 5, 6, 6, 7, 8, 8, 9, 10, 11, 12, 14, 14, 16, 17, 19, 20, 23, 24, 27, 29, 32, 34, 38, 40],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 2, 4, 2, 4, 3, 5, 4, 5, 5, 6, 6, 7, 8, 8, 9, 9, 11, 11, 13, 13, 15, 15, 18, 18, 21, 21],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 2, 4, 2, 5, 3, 5, 4, 6, 5, 6, 6, 7, 8, 8, 9, 9, 11, 10, 13, 12],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4, 2, 5, 2, 5, 3, 6, 4, 6, 5, 7, 6, 7, 8, 8],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4, 1, 5, 2, 5, 2, 6, 3, 6, 4, 7],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4, 1, 5, 1, 5, 2, 6],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4, 1, 4, 1, 5],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3, 1, 3, 1, 4],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2, 1, 2, 1, 3],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 2],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]
def certEvTo : List (List Nat) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 3, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 4, 0, 4, 0, 5, 0, 5, 0, 5, 0, 5, 0, 4, 0, 4, 0, 4, 0, 3, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 5, 0, 6, 0, 7, 0, 7, 0, 8, 0, 8, 0, 8, 0, 8, 0, 8, 0, 7, 0, 7, 0, 6, 0, 5, 0, 5, 0, 4, 0, 3, 0, 2, 0, 2, 0, 1, 0, 1, 0, 1, 0, 0],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 10, 0, 11, 0, 12, 0, 13, 0, 13, 0, 13, 0, 14, 0, 13, 0, 13, 0, 13, 0, 12, 0, 11, 0, 10, 0, 9, 0, 8, 0, 7, 0, 6, 0, 5],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 9, 0, 10, 0, 12, 0, 13, 0, 15, 0, 17, 0, 18, 0, 19, 0, 21, 0, 21, 0, 22, 0, 23, 0, 23, 0, 23, 0, 23, 0, 22, 0, 21, 0, 21, 0, 19, 0, 18],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 11, 0, 13, 0, 15, 0, 17, 0, 20, 0, 22, 0, 24, 0, 27, 0, 29, 0, 31, 0, 33, 0, 35, 0, 36, 0, 38, 0, 39, 0, 39, 0, 40, 0, 40, 0, 39],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 14, 0, 16, 0, 19, 0, 22, 0, 25, 0, 28, 0, 32, 0, 35, 0, 39, 0, 43, 0, 46, 0, 49, 0, 53, 0, 56, 0, 59, 0, 62, 0, 64, 0, 66],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 17, 0, 20, 0, 24, 0, 27, 0, 31, 0, 36, 0, 40, 0, 45, 0, 51, 0, 56, 0, 61, 0, 67, 0, 72, 0, 78, 0, 84, 0, 89, 0, 94],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 21, 0, 25, 0, 29, 0, 33, 0, 39, 0, 44, 0, 50, 0, 57, 0, 64, 0, 71, 0, 79, 0, 87, 0, 95, 0, 104, 0, 113, 0, 121],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 26, 0, 30, 0, 35, 0, 41, 0, 47, 0, 54, 0, 62, 0, 70, 0, 79, 0, 89, 0, 99, 0, 110, 0, 122, 0, 134, 0, 146],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 31, 0, 36, 0, 43, 0, 49, 0, 57, 0, 66, 0, 75, 0, 85, 0, 97, 0, 109, 0, 122, 0, 137, 0, 152, 0, 168],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 37, 0, 44, 0, 51, 0, 59, 0, 69, 0, 79, 0, 90, 0, 103, 0, 117, 0, 132, 0, 149, 0, 167, 0, 186],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 45, 0, 52, 0, 61, 0, 71, 0, 82, 0, 94, 0, 108, 0, 123, 0, 140, 0, 159, 0, 179, 0, 201],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 53, 0, 62, 0, 73, 0, 84, 0, 97, 0, 112, 0, 128, 0, 146, 0, 167, 0, 189, 0, 213],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 63, 0, 74, 0, 86, 0, 99, 0, 115, 0, 132, 0, 151, 0, 173, 0, 197, 0, 223],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 75, 0, 87, 0, 101, 0, 117, 0, 135, 0, 155, 0, 178, 0, 203, 0, 231],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 88, 0, 102, 0, 119, 0, 137, 0, 158, 0, 182, 0, 208, 0, 237],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 103, 0, 120, 0, 139, 0, 160, 0, 185, 0, 212, 0, 242],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 104, 0, 121, 0, 140, 0, 162, 0, 187, 0, 215, 0, 246],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 104, 0, 122, 0, 141, 0, 163, 0, 189, 0, 217, 0, 249],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 104, 0, 122, 0, 142, 0, 164, 0, 190, 0, 219, 0, 251],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 104, 0, 122, 0, 142, 0, 165, 0, 191, 0, 220, 0, 253],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 104, 0, 122, 0, 142, 0, 165, 0, 192, 0, 221, 0, 254],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 104, 0, 122, 0, 142, 0, 165, 0, 192, 0, 222, 0, 255],
  [1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27, 0, 32, 0, 38, 0, 46, 0, 54, 0, 64, 0, 76, 0, 89, 0, 104, 0, 122, 0, 142, 0, 165, 0, 192, 0, 222, 0, 256]
]
def certEvFromRev : List (List Nat) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 5],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 5, 0, 5, 0, 6],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 5, 0, 5, 0, 6, 0, 6, 0, 7],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 5, 0, 5, 0, 6, 0, 6, 0, 8, 0, 8, 0, 10],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 5, 0, 5, 0, 6, 0, 7, 0, 8, 0, 9, 0, 11, 0, 12, 0, 14],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 5, 0, 5, 0, 7, 0, 7, 0, 9, 0, 10, 0, 12, 0, 13, 0, 16, 0, 17, 0, 20],
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 5, 0, 6, 0, 7, 0, 8, 0, 10, 0, 11, 0, 13, 0, 15, 0, 17, 0, 20, 0, 23, 0, 26, 0, 30],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 4, 0, 6, 0, 6, 0, 8, 0, 9, 0, 11, 0, 12, 0, 15, 0, 17, 0, 20, 0, 23, 0, 27, 0, 31, 0, 36, 0, 41, 0, 47],
  [1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 4, 0, 5, 0, 6, 0, 7, 0, 9, 0, 10, 0, 12, 0, 15, 0, 17, 0, 20, 0, 24, 0, 28, 0, 32, 0, 38, 0, 44, 0, 51, 0, 59, 0, 68, 0, 78],
  [1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 3, 0, 5, 0, 5, 0, 7, 0, 8, 0, 10, 0, 12, 0, 15, 0, 17, 0, 21, 0, 25, 0, 29, 0, 35, 0, 41, 0, 48, 0, 56, 0, 66, 0, 76, 0, 89, 0, 103, 0, 119, 0, 137]
]

/-- Linear-time convolution `∑_{s=0}^m a[s] * b[m - s]` via `zipWith` (zero inner indexing). -/
def convAt (a b : List Nat) (m : Nat) : Nat :=
  sumList (List.zipWith (· * ·) a (b.take (m + 1)).reverse)

theorem getElem!_reverse {xs : List Nat} {i : Nat} (hi : i < xs.length) :
    xs.reverse[i]! = xs[xs.length - 1 - i]! := by
  have h1 : xs.reverse[i]! = xs.reverse[i]'(by rw [List.length_reverse]; exact hi) := by
    simp [hi]
  have h2 : xs[xs.length - 1 - i]! = xs[xs.length - 1 - i]'(by omega) := by
    simp [show xs.length - 1 - i < xs.length by omega]
  rw [h1, h2, List.getElem_reverse]

theorem convAt_eq_sum {a b : List Nat} {m : Nat}
    (ha : m < a.length) (hb : m < b.length) :
    convAt a b m = sumList ((List.range (m + 1)).map fun s => a[s]! * b[m - s]!) := by
  unfold convAt
  have hlen_rev : (b.take (m + 1)).reverse.length = m + 1 := by
    rw [List.length_reverse, List.length_take]; omega
  have hlen_zw : (List.zipWith (· * ·) a (b.take (m + 1)).reverse).length = m + 1 := by
    have haux : ∀ (xs ys : List Nat), (List.zipWith (· * ·) xs ys).length = min xs.length ys.length := by
      intro xs; induction xs with
      | nil => intro ys; simp
      | cons x xs ih => intro ys; cases ys with | nil => simp | cons y ys => simp [ih]
    rw [haux, hlen_rev]; omega
  have hget_zw : ∀ (xs ys : List Nat) (i : Nat), i < xs.length → i < ys.length →
      (List.zipWith (· * ·) xs ys)[i]! = xs[i]! * ys[i]! := by
    intro xs; induction xs with
    | nil => intro ys i h; simp at h
    | cons x xs ih =>
      intro ys i hx hy; cases ys with
      | nil => simp at hy
      | cons y ys =>
        cases i with
        | zero => rfl
        | succ i => simp only [List.zipWith_cons_cons, List.getElem!_cons_succ]; exact ih ys i (by simp at hx; omega) (by simp at hy; omega)
  congr 1
  apply List.ext_getElem (by rw [hlen_zw, List.length_map, List.length_range])
  intro s hs1 hs2
  have hs : s < m + 1 := by omega
  have hg1 : ∀ (L : List Nat) (j : Nat) (hj : j < L.length), L[j] = L[j]! := by
    intro L j hj; simp [hj]
  rw [hg1 _ s hs1, hg1 _ s hs2, getElem!_range_map _ (m + 1) s hs,
      hget_zw a (b.take (m + 1)).reverse s (by omega) (by omega),
      getElem!_reverse (by rw [List.length_take]; omega)]
  have htl : (b.take (m + 1)).length = m + 1 := by rw [List.length_take]; omega
  rw [htl, getElem!_take (by omega)]
  have heq : m + 1 - 1 - s = m - s := by omega
  rw [heq]

def pouDP (n : Nat) : Nat :=
  (certPoSteps[29]!)[n]! +
    sumList ((List.range (n / 2)).map fun k0 =>
      let k := k0 + 1
      convAt (certEvFromRev[28 - k0]!) (certPoSteps[k]!) (n - 2 * k))

def pedDP (n : Nat) : Nat :=
  (certPoSteps[29]!)[n]! +
    sumList ((List.range (n / 2)).map fun k0 =>
      let k := k0 + 1
      convAt (certEvTo[k0]!) (certPoGe[k]!) (n - 2 * k))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert1a_tables_ok :
    certPoSteps[0]! = 1 :: List.replicate 58 0 ∧
    (List.range 29).all (fun j => decide (addStep (2 * j) 58 (certPoSteps[j]!) = certPoSteps[j + 1]!)) = true ∧
    certPoGe[0]! = certPoSteps[29]! ∧
    (List.range 29).all (fun r => decide (diffStep (2 * r + 1) (certPoGe[r]!) = certPoGe[r + 1]!)) = true ∧
    certEvTo[0]! = 1 :: List.replicate 58 0 ∧
    (List.range 29).all (fun k => decide (addDistStep (2 * (k + 1)) (certEvTo[k]!) = certEvTo[k + 1]!)) = true ∧
    certEvFromRev[0]! = 1 :: List.replicate 58 0 ∧
    (List.range 28).all (fun j => decide (addDistStep (2 * (29 - j)) (certEvFromRev[j]!) = certEvFromRev[j + 1]!)) = true := by
  decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem cert1a_ineq_ok :
    (23 :: (List.range 34).map (· + 25)).all (fun n => decide (2 * pedDP n < pouDP n)) = true := by
  decide

theorem regime1a {n : Nat} (hn : n = 23 ∨ (25 ≤ n ∧ n ≤ 58)) :
    2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  have ⟨hc0, hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := cert1a_tables_ok
  have hPoSteps : ∀ j ≤ 29, certPoSteps[j]! = poTableSteps 58 j := by
    intro j hj
    induction j with
    | zero => exact hc0
    | succ j ih =>
      have hstep := of_decide_eq_true (List.all_eq_true.mp hc1 j (List.mem_range.mpr (by omega)))
      rw [← hstep, ih (by omega)]; rfl
  have hPo58 : certPoSteps[29]! = poTable 58 := hPoSteps 29 (Nat.le_refl 29)
  have hPoGe : ∀ r ≤ 29, certPoGe[r]! = poGeTable 58 r := by
    intro r hr
    induction r with
    | zero => rw [hc2, hPo58]; rfl
    | succ r ih =>
      have hstep := of_decide_eq_true (List.all_eq_true.mp hc3 r (List.mem_range.mpr (by omega)))
      rw [← hstep, ih (by omega)]; rfl
  have hEvTo : ∀ k ≤ 29, certEvTo[k]! = evenDistTable 58 1 k := by
    intro k hk
    induction k with
    | zero => exact hc4
    | succ k ih =>
      have hstep := of_decide_eq_true (List.all_eq_true.mp hc5 k (List.mem_range.mpr (by omega)))
      rw [← hstep, ih (by omega)]
      conv => rhs; unfold evenDistTable
      simp only [show ¬(k + 1 < 1) by omega, ↓reduceIte]
  have hEvFromRev : ∀ j ≤ 28, certEvFromRev[j]! = evenDistTable 58 (30 - j) 29 := by
    intro j hj
    induction j with
    | zero => rw [hc6, evenDistTable_lt 58 30 29 (by omega)]
    | succ j ih =>
      have hstep := of_decide_eq_true (List.all_eq_true.mp hc7 j (List.mem_range.mpr (by omega)))
      rw [← hstep, ih (by omega)]
      have h1 : 30 - (j + 1) = 29 - j := by omega
      have h2 : 30 - j = (29 - j) + 1 := by omega
      rw [h1, h2]
      exact (evenDistTable_step_a 58 (29 - j) 29 (by omega) (by omega)).symm
  have hmem : n ∈ 23 :: (List.range 34).map (· + 25) := by
    rcases hn with rfl | ⟨h1, h2⟩
    · exact List.mem_cons_self ..
    · apply List.mem_cons_of_mem
      exact List.mem_map.mpr ⟨n - 25, List.mem_range.mpr (by omega), by omega⟩
  have hlt := of_decide_eq_true (List.all_eq_true.mp cert1a_ineq_ok n hmem)
  have hn58 : n ≤ 58 := by rcases hn with rfl | ⟨_, h2⟩ <;> omega
  have hpou : pouDP n = p_ou_ed_BW n := by
    unfold pouDP
    rw [p_ou_ed_BW_decomp n, hPo58, getElem!_poTable 58 n hn58]
    congr 1; congr 1
    apply List.map_congr_left
    intro k0 hk0
    have hk0_lt : k0 < n / 2 := List.mem_range.mp hk0
    dsimp only
    rw [hEvFromRev (28 - k0) (by omega), hPoSteps (k0 + 1) (by omega)]
    have ha : 30 - (28 - k0) = k0 + 2 := by omega
    rw [ha, convAt_eq_sum (by rw [length_evenDistTable]; omega) (by rw [length_poTableSteps]; omega)]
    congr 1
    apply List.map_congr_left
    intro s hs
    have hs_lt : s < n - 2 * (k0 + 1) + 1 := List.mem_range.mp hs
    rw [getElem!_evenDistTable 58 (k0 + 2) 29 (by omega) s (by omega),
        getElem!_poTableSteps 58 (k0 + 1) (n - 2 * (k0 + 1) - s) (by omega)]
    have hev_eq : (evenDistEnum (2 * (k0 + 2)) (2 * 29) s).length =
        (evenDistEnum (2 * (k0 + 1 + 1)) (2 * (n / 2)) s).length := by
      apply length_eq_of_bij_nodup id id (nodup_evenDistEnum _ _ _ (by omega)) (nodup_evenDistEnum _ _ _ (by omega))
      · intro xs hxs
        have ⟨hsum, hsd, hall⟩ := (mem_evenDistEnum _ _ _ _ (by omega)).mp hxs
        apply (mem_evenDistEnum _ _ _ _ (by omega)).mpr
        refine ⟨hsum, ?_, hall⟩
        cases xs with
        | nil => trivial
        | cons a tl =>
          have ha_le : a ≤ s := by simp at hsum; omega
          have ha_ev := (hall a (List.mem_cons_self ..)).2
          exact ⟨by omega, hsd.2.1, hsd.2.2⟩
      · intro xs hxs
        have ⟨hsum, hsd, hall⟩ := (mem_evenDistEnum _ _ _ _ (by omega)).mp hxs
        exact (mem_evenDistEnum _ _ _ _ (by omega)).mpr ⟨hsum, strictDesc_mono (by omega) hsd, hall⟩
      · intro _ _; rfl
      · intro _ _; rfl
    rw [hev_eq]
  have hped : pedDP n = p_ed_ou_BW n := by
    unfold pedDP
    rw [p_ed_ou_BW_decomp n, hPo58, getElem!_poTable 58 n hn58]
    congr 1; congr 1
    apply List.map_congr_left
    intro k0 hk0
    have hk0_lt : k0 < n / 2 := List.mem_range.mp hk0
    dsimp only
    rw [hEvTo k0 (by omega), hPoGe (k0 + 1) (by omega)]
    rw [convAt_eq_sum (by rw [length_evenDistTable]; omega) (by rw [length_poGeTable]; omega)]
    congr 1
    apply List.map_congr_left
    intro s hs
    have hs_lt : s < n - 2 * (k0 + 1) + 1 := List.mem_range.mp hs
    rw [getElem!_evenDistTable 58 1 k0 (by omega) s (by omega),
        getElem!_poGeTable 58 (k0 + 1) (n - 2 * (k0 + 1) - s) (by omega)]
  rw [hpou, hped] at hlt
  exact hlt

end AlanaziParityPartitions
