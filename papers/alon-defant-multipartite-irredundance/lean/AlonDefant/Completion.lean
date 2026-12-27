import AlonDefant.FullCompression

/-!
# Boolean Downset Completion and Mask Weight Bounds

Implements Section 4 (completion & weight counting) and the heavy-mask boost used for
both strict replacement (Theorem 1) and vertex-deletion robustness (Section 7):
- `maskPopcount`, `IsDownset`, `ComplFree`
- `exists_complete_downset`: completes any complement-free downset `D` to size `2^(d-1)`
- `exists_complete_downset_with_heavy`: when `0 ∈ D` and `D.length < 2^(d-1)`, completes `D`
  while including a new mask `m_heavy ∉ D` with `maskPopcount m_heavy ≥ (d + 1) / 2`
- `maskWeight` and lower bound `2^(maskPopcount m) ≤ maskWeight t w m` when all `t i ≥ 3`
-/

namespace AlonDefant

/-! ### Mask popcount and subset order -/

def maskPopcount {d : Nat} (m : Fin (2 ^ d)) : Nat :=
  (List.finRange d).foldr (fun i acc => (if maskBit m i then 1 else 0) + acc) 0

theorem maskPopcount_add_compl {d : Nat} (m : Fin (2 ^ d)) :
    maskPopcount m + maskPopcount (complMask m) = d := by
  unfold maskPopcount
  have haux : ∀ (L : List (Fin d)),
      L.foldr (fun i acc => (if maskBit m i then 1 else 0) + acc) 0 +
      L.foldr (fun i acc => (if maskBit (complMask m) i then 1 else 0) + acc) 0 = L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons i is ih =>
      simp only [List.foldr_cons, List.length_cons]
      rw [maskBit_complMask m i]
      cases maskBit m i <;> simp <;> omega
  have h := haux (List.finRange d)
  simpa using h

theorem maskPopcount_zero_iff {d : Nat} (m : Fin (2 ^ d)) :
    maskPopcount m = 0 ↔ m.val = 0 := by
  constructor
  · intro h0
    have hall : ∀ i : Fin d, maskBit m i = false := by
      intro i
      have hle : (if maskBit m i then 1 else 0) ≤ maskPopcount m := by
        unfold maskPopcount
        have hmem : ∀ (L : List (Fin d)), i ∈ L →
            (if maskBit m i then 1 else 0) ≤ L.foldr (fun j acc => (if maskBit m j then 1 else 0) + acc) 0 := by
          intro L hiL
          induction L with
          | nil => simp at hiL
          | cons j js ih =>
            simp only [List.foldr_cons]
            rcases List.mem_cons.mp hiL with rfl | h
            · omega
            · have := ih h; omega
        exact hmem (List.finRange d) (List.mem_finRange i)
      cases hb : maskBit m i
      · rfl
      · simp [hb] at hle; omega
    have hmk : m = mkMask d (fun _ => false) := by
      rw [← mkMask_maskBit d m]
      congr 1; funext i; exact hall i
    have hzero : ∀ k, (mkMask k (fun _ => false)).val = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [mkMask, ih]
    rw [hmk, hzero d]
  · intro h0
    have hall : ∀ i : Fin d, maskBit m i = false := by
      intro i; simp [maskBit, h0]
    unfold maskPopcount
    have haux : ∀ (L : List (Fin d)),
        L.foldr (fun i acc => (if maskBit m i then 1 else 0) + acc) 0 = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons i is ih => simp [hall i, ih]
    exact haux (List.finRange d)

theorem complMask_ne_self {d : Nat} (hd : 1 ≤ d) (m : Fin (2 ^ d)) : complMask m ≠ m := by
  intro heq
  have hbit := congrArg (fun k => maskBit k ⟨0, hd⟩) heq
  rw [maskBit_complMask] at hbit
  cases h : maskBit m ⟨0, hd⟩ <;> simp [h] at hbit

theorem maskSub_refl {d : Nat} (m : Fin (2 ^ d)) : maskSub m m :=
  fun _ h => h

theorem maskSub_trans {d : Nat} {a b c : Fin (2 ^ d)} (h1 : maskSub a b) (h2 : maskSub b c) :
    maskSub a c :=
  fun i hi => h2 i (h1 i hi)

theorem maskSub_compl {d : Nat} {k m : Fin (2 ^ d)} (h : maskSub k m) :
    maskSub (complMask m) (complMask k) := by
  intro i hi
  rw [maskBit_complMask] at hi ⊢
  cases hk : maskBit k i
  · rfl
  · rw [h i hk] at hi; simp at hi

theorem maskPopcount_lt_of_strict_sub {d : Nat} {k m : Fin (2 ^ d)}
    (hsub : maskSub k m) (hne : k ≠ m) : maskPopcount k < maskPopcount m := by
  have hex : ∃ i : Fin d, maskBit k i = false ∧ maskBit m i = true := by
    apply Classical.byContradiction
    intro hnone
    apply hne
    rw [← mkMask_maskBit d k, ← mkMask_maskBit d m]
    congr 1; funext i
    cases hk : maskBit k i
    · cases hm : maskBit m i
      · rfl
      · exact False.elim (hnone ⟨i, hk, hm⟩)
    · exact (hsub i hk).symm
  obtain ⟨i0, hk0, hm0⟩ := hex
  unfold maskPopcount
  apply foldr_add_lt
  · intro i _
    cases hk : maskBit k i
    · simp
    · rw [hsub i hk]; simp
  · exact ⟨i0, List.mem_finRange i0, by simp [hk0, hm0]⟩

instance instDecidableMaskSub {d : Nat} (k m : Fin (2 ^ d)) : Decidable (maskSub k m) :=
  if h : (List.finRange d).all (fun i => !maskBit k i || maskBit m i) = true then
    isTrue (by
      intro i hi
      have h1 := List.all_eq_true.mp h i (List.mem_finRange i)
      simp [hi] at h1
      exact h1)
  else
    isFalse (by
      intro hsub
      apply h
      rw [List.all_eq_true]
      intro i _
      cases hk : maskBit k i
      · simp
      · simp [hsub i hk])

/-! ### Downset completion -/

def IsDownset {d : Nat} (D : List (Fin (2 ^ d))) : Prop :=
  ∀ m ∈ D, ∀ k : Fin (2 ^ d), maskSub k m → k ∈ D

def ComplFree {d : Nat} (D : List (Fin (2 ^ d))) : Prop :=
  ∀ m ∈ D, complMask m ∉ D

theorem nodup_length_le_of_sub {α : Type} [DecidableEq α] :
    (A B : List α) → A.Nodup → (∀ x ∈ A, x ∈ B) → A.length ≤ B.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, B, hAnd, hAB => by
    have ⟨ha, has⟩ := List.nodup_cons.mp hAnd
    have haB : a ∈ B := hAB a (List.mem_cons_self ..)
    have hsub : ∀ x ∈ as, x ∈ B.erase a := by
      intro x hx
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      have hxB := hAB x (List.mem_cons_of_mem a hx)
      clear hAnd has hAB haB
      induction B with
      | nil => simp at hxB
      | cons b bs ihB =>
        by_cases hba : b = a
        · subst hba
          simp only [List.erase_cons_head]
          rcases List.mem_cons.mp hxB with rfl | h
          · exact False.elim (hxa rfl)
          · exact h
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq])]
          rcases List.mem_cons.mp hxB with rfl | h
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem b (ihB h)
    have hrec := nodup_length_le_of_sub as (B.erase a) has hsub
    have hlen_erase : (B.erase a).length + 1 = B.length := by
      clear hAnd has hAB hsub hrec
      induction B with
      | nil => simp at haB
      | cons b bs ihB =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head]
        · have hbeq : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons_tail (a := a) (b := b) (by simp [hbeq]), List.length_cons]
          rcases List.mem_cons.mp haB with rfl | h
          · exact False.elim (hba rfl)
          · have := ihB h; omega
    simp only [List.length_cons]; omega

theorem nodup_length_le_fin {N : Nat} (L : List (Fin N)) (hnd : L.Nodup) : L.length ≤ N := by
  have h := nodup_length_le_of_sub L (List.finRange N) hnd (fun x _ => List.mem_finRange x)
  simpa using h

private theorem exists_min_popcount {d : Nat} (P : Fin (2 ^ d) → Prop)
    (hex : ∃ m : Fin (2 ^ d), P m) :
    ∃ m : Fin (2 ^ d), P m ∧ ∀ k : Fin (2 ^ d), P k → maskPopcount m ≤ maskPopcount k := by
  have haux : ∀ (bound : Nat), (∃ m : Fin (2 ^ d), P m ∧ maskPopcount m ≤ bound) →
      ∃ m : Fin (2 ^ d), P m ∧ ∀ k : Fin (2 ^ d), P k → maskPopcount m ≤ maskPopcount k := by
    intro bound
    induction bound with
    | zero =>
      rintro ⟨m, hPm, hm0⟩
      exact ⟨m, hPm, fun _ _ => by omega⟩
    | succ b ih =>
      rintro ⟨m, hPm, hmb⟩
      by_cases hlt : ∃ k : Fin (2 ^ d), P k ∧ maskPopcount k ≤ b
      · exact ih hlt
      · refine ⟨m, hPm, ?_⟩
        intro k hPk
        have hnot : ¬ maskPopcount k ≤ b := fun h => hlt ⟨k, hPk, h⟩
        omega
  obtain ⟨m, hPm⟩ := hex
  exact haux (maskPopcount m) ⟨m, hPm, Nat.le_refl _⟩

private theorem complete_downset_aux {d : Nat} (hd : 1 ≤ d) :
    (fuel : Nat) → (D : List (Fin (2 ^ d))) →
    2 ^ d - D.length ≤ fuel →
    D.Nodup → IsDownset D → ComplFree D →
    ∃ D' : List (Fin (2 ^ d)),
      D'.Nodup ∧ IsDownset D' ∧ ComplFree D' ∧
      (∀ m ∈ D, m ∈ D') ∧
      (∀ m : Fin (2 ^ d), m ∈ D' ∨ complMask m ∈ D')
  | 0, D, hfuel, hnd, hdown, hcf => by
    have hle := nodup_length_le_fin D hnd
    have hfull : D.length = 2 ^ d := by omega
    refine ⟨D, hnd, hdown, hcf, fun _ h => h, ?_⟩
    intro m
    left
    apply Classical.byContradiction
    intro hm
    have hnd' : (m :: D).Nodup := List.nodup_cons.mpr ⟨hm, hnd⟩
    have hle' := nodup_length_le_fin (m :: D) hnd'
    simp only [List.length_cons] at hle'
    omega
  | fuel + 1, D, hfuel, hnd, hdown, hcf => by
    by_cases hmiss : ∃ m : Fin (2 ^ d), m ∉ D ∧ complMask m ∉ D
    · obtain ⟨m, ⟨hmD, hmcD⟩, hmin⟩ := exists_min_popcount (fun x => x ∉ D ∧ complMask x ∉ D) hmiss
      have hnd' : (m :: D).Nodup := List.nodup_cons.mpr ⟨hmD, hnd⟩
      have hdown' : IsDownset (m :: D) := by
        intro x hx k hkx
        rcases List.mem_cons.mp hx with rfl | hxD
        · by_cases hkx_eq : k = x
          · subst hkx_eq; exact List.mem_cons_self ..
          · right
            have hlt : maskPopcount k < maskPopcount x := maskPopcount_lt_of_strict_sub hkx hkx_eq
            have hnot_miss : ¬ (k ∉ D ∧ complMask k ∉ D) := by
              intro hkm_miss
              have := hmin k hkm_miss
              omega
            by_cases hkD : k ∈ D
            · exact hkD
            · have hkcD : complMask k ∈ D := Classical.byContradiction (fun h => hnot_miss ⟨hkD, h⟩)
              have hmc_in : complMask x ∈ D := hdown (complMask k) hkcD (complMask x) (maskSub_compl hkx)
              exact False.elim (hmcD hmc_in)
        · exact List.mem_cons_of_mem m (hdown x hxD k hkx)
      have hcf' : ComplFree (m :: D) := by
        intro x hx hxc
        rcases List.mem_cons.mp hx with rfl | hxD
        · rcases List.mem_cons.mp hxc with hself | hmc_in
          · exact complMask_ne_self hd x hself
          · exact hmcD hmc_in
        · rcases List.mem_cons.mp hxc with hcm | hxcD
          · have : complMask m = x := by rw [← hcm, complMask_invol]
            exact hmcD (this ▸ hxD)
          · exact hcf x hxD hxcD
      have hlt_D : D.length < 2 ^ d := by
        have hle' := nodup_length_le_fin (m :: D) hnd'
        simp only [List.length_cons] at hle'; omega
      obtain ⟨D', h1, h2, h3, h4, h5⟩ := complete_downset_aux hd fuel (m :: D)
        (by simp only [List.length_cons]; omega) hnd' hdown' hcf'
      exact ⟨D', h1, h2, h3, fun x hx => h4 x (List.mem_cons_of_mem m hx), h5⟩
    · refine ⟨D, hnd, hdown, hcf, fun _ h => h, ?_⟩
      intro m
      by_cases hm : m ∈ D
      · exact Or.inl hm
      · exact Or.inr (Classical.byContradiction (fun hmc => hmiss ⟨m, hm, hmc⟩))

theorem complete_downset_length {d : Nat} (hd : 1 ≤ d) {D : List (Fin (2 ^ d))}
    (hnd : D.Nodup) (hcf : ComplFree D)
    (hcomp : ∀ m : Fin (2 ^ d), m ∈ D ∨ complMask m ∈ D) :
    D.length = 2 ^ (d - 1) := by
  let U := D ++ D.map complMask
  have hnd_map : (D.map complMask).Nodup := by
    clear hcf hcomp U
    induction D with
    | nil => exact List.nodup_nil
    | cons a as ih =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih has⟩
      intro hmem
      obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
      have : b = a := by
        have := congrArg complMask hbeq
        rwa [complMask_invol, complMask_invol] at this
      exact ha (this ▸ hb)
  have hUnd : U.Nodup := by
    rw [List.nodup_append]
    refine ⟨hnd, hnd_map, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hb
    have hcx : complMask a = x := by rw [← hxe, complMask_invol]
    exact hcf a ha (hcx ▸ hx)
  have hle1 : U.length ≤ 2 ^ d := nodup_length_le_fin U hUnd
  have hle2 : 2 ^ d ≤ U.length := by
    have h := nodup_length_le_of_sub (List.finRange (2 ^ d)) U (List.nodup_finRange _) (fun m _ => by
      rcases hcomp m with hm | hmc
      · exact List.mem_append_left _ hm
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨complMask m, hmc, complMask_invol m⟩))
    simpa using h
  have hUlen : U.length = 2 * D.length := by simp [U]; omega
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    have : d = (d - 1) + 1 := by omega
    conv => lhs; rw [this]
    exact pow_two_succ (d - 1)
  omega

theorem exists_complete_downset {d : Nat} (hd : 1 ≤ d) {D : List (Fin (2 ^ d))}
    (hnd : D.Nodup) (hdown : IsDownset D) (hcf : ComplFree D) :
    ∃ D' : List (Fin (2 ^ d)),
      D'.Nodup ∧ IsDownset D' ∧ ComplFree D' ∧
      (∀ m ∈ D, m ∈ D') ∧ D'.length = 2 ^ (d - 1) := by
  obtain ⟨D', h1, h2, h3, h4, h5⟩ := complete_downset_aux hd (2 ^ d) D (Nat.sub_le _ _) hnd hdown hcf
  exact ⟨D', h1, h2, h3, h4, complete_downset_length hd h1 h3 h5⟩

/-- Heavy-element completion: when `0 ∈ D` and `D.length < 2^(d-1)`, we can complete `D` to `D'`
    while ensuring some `m_heavy ∈ D' \ D` has `maskPopcount m_heavy ≥ (d + 1) / 2`. -/
theorem exists_complete_downset_with_heavy {d : Nat} (hd : 1 ≤ d) {D : List (Fin (2 ^ d))}
    (hnd : D.Nodup) (hdown : IsDownset D) (hcf : ComplFree D)
    (hzero : (⟨0, Nat.two_pow_pos d⟩ : Fin (2 ^ d)) ∈ D)
    (hlt : D.length < 2 ^ (d - 1)) :
    ∃ D' : List (Fin (2 ^ d)), ∃ mh : Fin (2 ^ d),
      D'.Nodup ∧ IsDownset D' ∧ ComplFree D' ∧
      (∀ m ∈ D, m ∈ D') ∧ D'.length = 2 ^ (d - 1) ∧
      mh ∈ D' ∧ mh ∉ D ∧ (d + 1) / 2 ≤ maskPopcount mh := by
  -- First, there exists some m with m ∉ D ∧ complMask m ∉ D
  have hmiss : ∃ m : Fin (2 ^ d), m ∉ D ∧ complMask m ∉ D := by
    apply Classical.byContradiction
    intro hnone
    have hcomp : ∀ m : Fin (2 ^ d), m ∈ D ∨ complMask m ∈ D := by
      intro m
      by_cases hm : m ∈ D
      · exact Or.inl hm
      · exact Or.inr (Classical.byContradiction (fun hmc => hnone ⟨m, hm, hmc⟩))
    have heq := complete_downset_length hd hnd hcf hcomp
    omega
  obtain ⟨m0, hm0, hmc0⟩ := hmiss
  -- Pick the heavier of m0 and complMask m0
  have hsum := maskPopcount_add_compl m0
  have hex_heavy : ∃ mh : Fin (2 ^ d), mh ∉ D ∧ complMask mh ∉ D ∧ (d + 1) / 2 ≤ maskPopcount mh := by
    by_cases hge : (d + 1) / 2 ≤ maskPopcount m0
    · exact ⟨m0, hm0, hmc0, hge⟩
    · refine ⟨complMask m0, hmc0, ?_, by omega⟩
      rwa [complMask_invol]
  obtain ⟨mh, hmh_not, hmhc_not, hmh_pop⟩ := hex_heavy
  -- Adjoin the down-closure of mh to D
  let D1 := (List.finRange (2 ^ d)).filter (fun k => decide (k ∈ D ∨ maskSub k mh))
  have hD1_mem : ∀ k : Fin (2 ^ d), k ∈ D1 ↔ k ∈ D ∨ maskSub k mh := by
    intro k; simp [D1, List.mem_finRange]
  have hD1_nd : D1.Nodup := nodup_filter _ _ (List.nodup_finRange _)
  have hD1_down : IsDownset D1 := by
    intro x hx k hkx
    rw [hD1_mem] at hx ⊢
    rcases hx with hxD | hxmh
    · exact Or.inl (hdown x hxD k hkx)
    · exact Or.inr (maskSub_trans hkx hxmh)
  have hD1_cf : ComplFree D1 := by
    intro x hx hxc
    rw [hD1_mem] at hx hxc
    rcases hx with hxD | hxmh
    · rcases hxc with hxcD | hxcmh
      · exact hcf x hxD hxcD
      · -- complMask x ⊆ mh implies complMask mh ⊆ x, so complMask mh ∈ D
        have hsub : maskSub (complMask mh) x := by
          have := maskSub_compl hxcmh
          rwa [complMask_invol] at this
        exact hmhc_not (hdown x hxD (complMask mh) hsub)
    · rcases hxc with hxcD | hxcmh
      · have hsub : maskSub (complMask mh) (complMask x) := maskSub_compl hxmh
        exact hmhc_not (hdown (complMask x) hxcD (complMask mh) hsub)
      · -- Both x ⊆ mh and complMask x ⊆ mh means every bit of mh is true, so complMask mh = 0 ∈ D!
        have hall : ∀ i : Fin d, maskBit mh i = true := by
          intro i
          cases hxbit : maskBit x i
          · have hcb : maskBit (complMask x) i = true := by rw [maskBit_complMask, hxbit]; rfl
            exact hxcmh i hcb
          · exact hxmh i hxbit
        have hc0 : complMask mh = ⟨0, Nat.two_pow_pos d⟩ := by
          apply Fin.ext
          rw [← maskPopcount_zero_iff]
          have hs := maskPopcount_add_compl mh
          have hmh_d : maskPopcount mh = d := by
            unfold maskPopcount
            have haux : ∀ (L : List (Fin d)),
                L.foldr (fun i acc => (if maskBit mh i then 1 else 0) + acc) 0 = L.length := by
              intro L
              induction L with
              | nil => rfl
              | cons i is ih => simp [hall i, ih]; omega
            have h := haux (List.finRange d)
            simpa using h
          omega
        exact hmhc_not (hc0 ▸ hzero)
  obtain ⟨D', h1, h2, h3, h4, h5⟩ := exists_complete_downset hd hD1_nd hD1_down hD1_cf
  refine ⟨D', mh, h1, h2, h3, ?_, h5, ?_, hmh_not, hmh_pop⟩
  · intro m hm; exact h4 m ((hD1_mem m).mpr (Or.inl hm))
  · exact h4 mh ((hD1_mem mh).mpr (Or.inr (maskSub_refl mh)))

/-! ### Mask weights and lower bounds -/

def nonzeroWeightSum (ti : Nat) (wi : Nat → Nat) : Nat :=
  ((List.range ti).tail).foldr (fun a acc => wi a + acc) 0

def maskWeight {d : Nat} (t : Fin d → Nat) (w : Fin d → Nat → Nat) (m : Fin (2 ^ d)) : Nat :=
  wordProdNat (fun i => if maskBit m i then nonzeroWeightSum (t i) (w i) else w i 0)

theorem nonzeroWeightSum_ge_two {ti : Nat} {wi : Nat → Nat}
    (hti : 3 ≤ ti) (hpos : ∀ a, a < ti → 1 ≤ wi a) :
    2 ≤ nonzeroWeightSum ti wi := by
  unfold nonzeroWeightSum
  have h1 : 1 ∈ (List.range ti).tail := by
    have hmem : ∀ n, 2 ≤ n → 1 ∈ (List.range n).tail := by
      intro n hn
      cases n with
      | zero => omega
      | succ n' =>
        cases n' with
        | zero => omega
        | succ k =>
          have h0 : List.range (k + 2) = 0 :: (List.range (k + 1)).map (· + 1) := List.range_succ_eq_map
          rw [h0, List.tail_cons]
          exact List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ k), rfl⟩
    exact hmem ti (by omega)
  have h2 : 2 ∈ (List.range ti).tail := by
    have hmem : ∀ n, 3 ≤ n → 2 ∈ (List.range n).tail := by
      intro n hn
      cases n with
      | zero => omega
      | succ n' =>
        have h0 : List.range (n' + 1) = 0 :: (List.range n').map (· + 1) := List.range_succ_eq_map
        rw [h0, List.tail_cons]
        exact List.mem_map.mpr ⟨1, List.mem_range.mpr (by omega), rfl⟩
    exact hmem ti hti
  have hnd : ((List.range ti).tail).Nodup := by
    have h := List.nodup_range (n := ti)
    cases hrange : List.range ti with
    | nil => exact List.nodup_nil
    | cons a as => rw [hrange] at h; exact (List.nodup_cons.mp h).2
  -- Sum of wi over a nodup list containing distinct 1 and 2 is ≥ wi 1 + wi 2 ≥ 2
  have hsum_two : ∀ (L : List Nat), L.Nodup → 1 ∈ L → 2 ∈ L →
      wi 1 + wi 2 ≤ L.foldr (fun a acc => wi a + acc) 0 := by
    intro L hLnd h1L h2L
    induction L with
    | nil => simp at h1L
    | cons a as ih =>
      have ⟨ha, has⟩ := List.nodup_cons.mp hLnd
      simp only [List.foldr_cons]
      have hmem_le : ∀ (M : List Nat) (x : Nat), x ∈ M → wi x ≤ M.foldr (fun b acc => wi b + acc) 0 := by
        intro M x hx
        induction M with
        | nil => simp at hx
        | cons b bs ihM =>
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hx with rfl | h
          · omega
          · have := ihM h; omega
      rcases List.mem_cons.mp h1L with rfl | h1as
      · rcases List.mem_cons.mp h2L with h12 | h2as
        · omega
        · have := hmem_le as 2 h2as; omega
      · rcases List.mem_cons.mp h2L with rfl | h2as
        · have := hmem_le as 1 h1as; omega
        · have := ih has h1as h2as; omega
  have hle := hsum_two (List.range ti).tail hnd h1 h2
  have hw1 := hpos 1 (by omega)
  have hw2 := hpos 2 (by omega)
  omega

theorem maskWeight_ge_two_pow {d : Nat} {t : Fin d → Nat} {w : Fin d → Nat → Nat}
    (ht : ∀ i, 3 ≤ t i) (hw : ∀ i a, a < t i → 1 ≤ w i a) (m : Fin (2 ^ d)) :
    2 ^ maskPopcount m ≤ maskWeight t w m := by
  unfold maskWeight wordProdNat maskPopcount
  have haux : ∀ (L : List (Fin d)),
      2 ^ (L.foldr (fun i acc => (if maskBit m i then 1 else 0) + acc) 0) ≤
      L.foldr (fun i acc => (if maskBit m i then nonzeroWeightSum (t i) (w i) else w i 0) * acc) 1 := by
    intro L
    induction L with
    | nil => simp
    | cons i is ih =>
      simp only [List.foldr_cons]
      cases hb : maskBit m i
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        have hw0 : 1 ≤ w i 0 := hw i 0 (by have := ht i; omega)
        calc 2 ^ _ = 1 * 2 ^ _ := (Nat.one_mul _).symm
          _ ≤ w i 0 * _ := Nat.mul_le_mul hw0 ih
      · simp only [↓reduceIte]
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm _ 2]
        exact Nat.mul_le_mul (nonzeroWeightSum_ge_two (ht i) (hw i)) ih
  exact haux (List.finRange d)

theorem two_pow_lt_three_pow : (d : Nat) → 3 ≤ d → 2 ^ d < 3 ^ (d - 1)
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, _ => by decide
  | d + 4, _ => by
    have ih := two_pow_lt_three_pow (d + 3) (by omega)
    have h1 : 2 ^ (d + 4) = 2 * 2 ^ (d + 3) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 3 ^ (d + 3) = 3 * 3 ^ (d + 2) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h3 : d + 4 - 1 = d + 3 := by omega
    have h4 : d + 3 - 1 = d + 2 := by omega
    rw [h3]
    rw [h4] at ih
    omega

end AlonDefant
