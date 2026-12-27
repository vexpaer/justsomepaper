import AlonDefant.TensorRank

/-!
# Rank-Nonincreasing Coordinate Compression and Support Downset Extraction

Implements Section 3 of the paper:
- Coordinate compression via `fiberRank`
- Preservation of `Nodup`, pairwise coordinate intersection, coordinate bounds, and nondecreasing cell weight
- Coordinate swap invariance of tensor rank (`swapCoord` / `swapVec`)
- Rank-nonincreasing theorem for coordinate compression in any coordinate
- Well-founded termination at a coordinatewise downset `F'`
- Support downset `D` of `F'` with `D.length ≤ rank F' ≤ rank F` and no complementary pairs
-/

namespace AlonDefant

/-! ### Decidable equality and basic operations on `Word d` -/

instance instDecidableEqWord {d : Nat} : DecidableEq (Word d) := fun x y =>
  if h : (List.finRange d).all (fun i => x i == y i) = true then
    isTrue (by
      funext i
      have hi := List.all_eq_true.mp h i (List.mem_finRange i)
      exact beq_iff_eq.mp hi)
  else
    isFalse (by
      intro heq
      apply h
      rw [List.all_eq_true]
      intro i _
      simp [heq])

def updateWord {d : Nat} (x : Word d) (i : Fin d) (v : Nat) : Word d :=
  fun j => if j = i then v else x j

@[simp] theorem updateWord_self {d : Nat} (x : Word d) (i : Fin d) (v : Nat) :
    updateWord x i v i = v := by simp [updateWord]

@[simp] theorem updateWord_ne {d : Nat} (x : Word d) {i j : Fin d} (h : j ≠ i) (v : Nat) :
    updateWord x i v j = x j := by simp [updateWord, h]

def sameExcept {d : Nat} (i : Fin d) (x y : Word d) : Bool :=
  (List.finRange d).all (fun j => if j = i then true else x j == y j)

theorem sameExcept_iff {d : Nat} (i : Fin d) (x y : Word d) :
    sameExcept i x y = true ↔ ∀ j : Fin d, j ≠ i → x j = y j := by
  simp only [sameExcept, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h j hj
    have := h j
    simp only [hj, ↓reduceIte, beq_iff_eq] at this
    exact this
  · intro h j
    by_cases hj : j = i
    · simp [hj]
    · simp [hj, h j hj]

theorem sameExcept_refl {d : Nat} (i : Fin d) (x : Word d) : sameExcept i x x = true :=
  (sameExcept_iff i x x).mpr (fun _ _ => rfl)

theorem sameExcept_symm {d : Nat} (i : Fin d) {x y : Word d} (h : sameExcept i x y = true) :
    sameExcept i y x = true :=
  (sameExcept_iff i y x).mpr (fun j hj => ((sameExcept_iff i x y).mp h j hj).symm)

theorem sameExcept_trans {d : Nat} (i : Fin d) {x y z : Word d}
    (h1 : sameExcept i x y = true) (h2 : sameExcept i y z = true) :
    sameExcept i x z = true :=
  (sameExcept_iff i x z).mpr (fun j hj =>
    ((sameExcept_iff i x y).mp h1 j hj).trans ((sameExcept_iff i y z).mp h2 j hj))

theorem word_eq_of_sameExcept_and_eq {d : Nat} {i : Fin d} {x y : Word d}
    (h : sameExcept i x y = true) (hi : x i = y i) : x = y := by
  funext j
  by_cases hj : j = i
  · subst hj; exact hi
  · exact (sameExcept_iff i x y).mp h j hj

/-! ### Coordinate compression via `fiberRank` -/

def fiberRank {d : Nat} (F : List (Word d)) (i : Fin d) (x : Word d) : Nat :=
  (F.filter (fun y => sameExcept i x y && decide (y i < x i))).length

def compressWord {d : Nat} (F : List (Word d)) (i : Fin d) (x : Word d) : Word d :=
  updateWord x i (fiberRank F i x)

def compressFamily {d : Nat} (F : List (Word d)) (i : Fin d) : List (Word d) :=
  F.map (compressWord F i)

private theorem length_filter_le_bound {α : Type} (f : α → Nat) :
    (l : List α) → l.Nodup → (n : Nat) →
    (∀ a ∈ l, f a < n) → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) →
    l.length ≤ n
  | [], _, _, _, _ => Nat.zero_le _
  | a :: l, hnd, 0, hlt, _ => by
    have := hlt a (List.mem_cons_self ..)
    omega
  | a :: l, hnd, n + 1, hlt, hinj => by
    have ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    -- Map elements > f a down by 1 to inject into {0, ..., n-1}
    let g : α → Nat := fun b => if f b < f a then f b else f b - 1
    have hg_lt : ∀ b ∈ l, g b < n := by
      intro b hb
      have hblt := hlt b (List.mem_cons_of_mem a hb)
      have hbne : f b ≠ f a := by
        intro heq
        have := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) heq
        exact ha (this ▸ hb)
      have halt := hlt a (List.mem_cons_self ..)
      simp only [g]
      split <;> omega
    have hg_inj : ∀ b ∈ l, ∀ c ∈ l, g b = g c → b = c := by
      intro b hb c hc hgeq
      have hbne : f b ≠ f a := fun heq =>
        ha (hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) heq ▸ hb)
      have hcne : f c ≠ f a := fun heq =>
        ha (hinj c (List.mem_cons_of_mem a hc) a (List.mem_cons_self ..) heq ▸ hc)
      simp only [g] at hgeq
      have hfeq : f b = f c := by
        split at hgeq <;> split at hgeq <;> omega
      exact hinj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hfeq
    have hrec := length_filter_le_bound g l hl n hg_lt hg_inj
    simp only [List.length_cons]
    omega

theorem nodup_filter {α : Type} (p : α → Bool) :
    (l : List α) → l.Nodup → (l.filter p).Nodup
  | [], _ => List.nodup_nil
  | a :: l, hnd => by
    have ⟨ha, hl⟩ := List.nodup_cons.mp hnd
    have hrec := nodup_filter p l hl
    by_cases hp : p a = true
    · simp only [List.filter_cons, hp, ↓reduceIte, List.nodup_cons]
      exact ⟨fun hm => ha (List.mem_filter.mp hm).1, hrec⟩
    · have hpf : p a = false := Bool.eq_false_iff.mpr hp
      simp only [List.filter_cons, hpf]
      exact hrec

theorem fiberRank_le {d : Nat} (F : List (Word d)) (hnd : F.Nodup) (i : Fin d) (x : Word d) :
    fiberRank F i x ≤ x i := by
  unfold fiberRank
  apply length_filter_le_bound (fun y => y i) _ (nodup_filter _ _ hnd) (x i)
  · intro y hy
    have hmem := List.mem_filter.mp hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hmem
    exact hmem.2.2
  · intro y hy z hz hyz
    have hym := List.mem_filter.mp hy
    have hzm := List.mem_filter.mp hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hym hzm
    exact word_eq_of_sameExcept_and_eq
      (sameExcept_trans i (sameExcept_symm i hym.2.1) hzm.2.1) hyz

private theorem filter_length_le_of_sub {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ a ∈ l, p a = true → q a = true) →
    (l.filter p).length ≤ (l.filter q).length
  | [], _ => Nat.zero_le _
  | a :: l, hsub => by
    have hrec := filter_length_le_of_sub p q l (fun b hb => hsub b (List.mem_cons_of_mem a hb))
    by_cases hpa : p a = true
    · have hqa := hsub a (List.mem_cons_self ..) hpa
      simp [hpa, hqa]; omega
    · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
      simp only [List.filter_cons, hpaf]
      cases q a <;> simp <;> omega

private theorem filter_length_lt_of_sub_and_witness {α : Type} (p q : α → Bool) :
    (l : List α) → (∀ a ∈ l, p a = true → q a = true) →
    (∃ w ∈ l, p w = false ∧ q w = true) →
    (l.filter p).length < (l.filter q).length
  | [], _, ⟨_, hw, _⟩ => by simp at hw
  | a :: l, hsub, ⟨w, hw, hpw, hqw⟩ => by
    rcases List.mem_cons.mp hw with rfl | hwl
    · simp only [List.filter_cons, hpw, hqw, ↓reduceIte, Bool.false_eq_true, List.length_cons]
      have hle := filter_length_le_of_sub p q l (fun b hb => hsub b (List.mem_cons_of_mem w hb))
      omega
    · have hrec := filter_length_lt_of_sub_and_witness p q l
        (fun b hb => hsub b (List.mem_cons_of_mem a hb)) ⟨w, hwl, hpw, hqw⟩
      by_cases hpa : p a = true
      · have hqa := hsub a (List.mem_cons_self ..) hpa
        simp [hpa, hqa]; omega
      · have hpaf : p a = false := Bool.eq_false_iff.mpr hpa
        simp only [List.filter_cons, hpaf]
        cases q a <;> simp <;> omega

theorem fiberRank_lt_of_lt {d : Nat} {F : List (Word d)} {i : Fin d} {x y : Word d}
    (hx : x ∈ F) (hsame : sameExcept i x y = true) (hlt : x i < y i) :
    fiberRank F i x < fiberRank F i y := by
  unfold fiberRank
  apply filter_length_lt_of_sub_and_witness
  · intro z _ hz
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hz ⊢
    exact ⟨sameExcept_trans i (sameExcept_symm i hsame) hz.1, Nat.lt_trans hz.2 hlt⟩
  · refine ⟨x, hx, ?_, ?_⟩
    · simp [Nat.lt_irrefl]
    · simp [sameExcept_symm i hsame, hlt]

theorem compressFamily_nodup {d : Nat} {F : List (Word d)} (hnd : F.Nodup) (i : Fin d) :
    (compressFamily F i).Nodup := by
  unfold compressFamily
  have haux : ∀ (L : List (Word d)), L.Nodup → (∀ x ∈ L, x ∈ F) → (L.map (compressWord F i)).Nodup := by
    intro L hLnd hLsub
    induction L with
    | nil => exact List.nodup_nil
    | cons x xs ih =>
      have ⟨hx, hxs⟩ := List.nodup_cons.mp hLnd
      rw [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hxs (fun y hy => hLsub y (List.mem_cons_of_mem x hy))⟩
      intro hmem
      obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hmem
      have hsame : sameExcept i y x = true := by
        apply (sameExcept_iff i y x).mpr
        intro j hj
        have := congrFun hyeq j
        simpa [compressWord, hj] using this
      have hrank : fiberRank F i y = fiberRank F i x := by
        have := congrFun hyeq i
        simpa [compressWord] using this
      have hxy_i : y i = x i := by
        by_cases hlt : y i < x i
        · have := fiberRank_lt_of_lt (hLsub y (List.mem_cons_of_mem x hy)) hsame hlt
          omega
        · by_cases hgt : x i < y i
          · have := fiberRank_lt_of_lt (hLsub x (List.mem_cons_self ..)) (sameExcept_symm i hsame) hgt
            omega
          · omega
      have hxy : y = x := word_eq_of_sameExcept_and_eq hsame hxy_i
      exact hx (hxy ▸ hy)
  exact haux F hnd (fun _ h => h)

/-- Pairwise coordinate intersection is preserved by coordinate compression. -/
def Intersecting {d : Nat} (F : List (Word d)) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, ∃ j : Fin d, x j = y j

theorem compressFamily_intersecting {d : Nat} {F : List (Word d)}
    (hint : Intersecting F) (i : Fin d) :
    Intersecting (compressFamily F i) := by
  intro cx hcx cy hcy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hcx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hcy
  by_cases hother : ∃ j : Fin d, j ≠ i ∧ x j = y j
  · obtain ⟨j, hjne, hjeq⟩ := hother
    exact ⟨j, by simp [compressWord, hjne, hjeq]⟩
  · -- x and y disagree at all j ≠ i, so their fibers must both be singletons (rank 0)
    have hrx : fiberRank F i x = 0 := by
      unfold fiberRank
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro hzx hlt
      obtain ⟨j, hj⟩ := hint z hz y hy
      by_cases hji : j = i
      · subst hji
        obtain ⟨j2, hj2⟩ := hint x hx y hy
        by_cases hj2i : j2 = j
        · subst hj2i; omega
        · exact False.elim (hother ⟨j2, hj2i, hj2⟩)
      · have hzxj := (sameExcept_iff i x z).mp hzx j hji
        exact False.elim (hother ⟨j, hji, hzxj.trans hj⟩)
    have hry : fiberRank F i y = 0 := by
      unfold fiberRank
      apply List.length_eq_zero_iff.mpr
      apply List.filter_eq_nil_iff.mpr
      intro z hz
      simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
      intro hzy hlt
      obtain ⟨j, hj⟩ := hint x hx z hz
      by_cases hji : j = i
      · subst hji
        obtain ⟨j2, hj2⟩ := hint x hx y hy
        by_cases hj2i : j2 = j
        · subst hj2i; omega
        · exact False.elim (hother ⟨j2, hj2i, hj2⟩)
      · have hzyj := (sameExcept_iff i y z).mp hzy j hji
        exact False.elim (hother ⟨j, hji, hj.trans hzyj.symm⟩)
    exact ⟨i, by simp [compressWord, hrx, hry]⟩

/-! ### Cell weights and compression potential -/

def wordProdNat {d : Nat} (f : Fin d → Nat) : Nat :=
  (List.finRange d).foldr (fun i acc => f i * acc) 1

def cellWeight {d : Nat} (w : Fin d → Nat → Nat) (x : Word d) : Nat :=
  wordProdNat (fun i => w i (x i))

def familyWeight {d : Nat} (w : Fin d → Nat → Nat) (F : List (Word d)) : Nat :=
  F.foldr (fun x acc => cellWeight w x + acc) 0

def wordSum {d : Nat} (x : Word d) : Nat :=
  (List.finRange d).foldr (fun i acc => x i + acc) 0

def potential {d : Nat} (F : List (Word d)) : Nat :=
  F.foldr (fun x acc => wordSum x + acc) 0

theorem foldr_mul_le {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ a ∈ l, f a ≤ g a) →
    l.foldr (fun a acc => f a * acc) 1 ≤ l.foldr (fun a acc => g a * acc) 1
  | [], _ => Nat.le_refl 1
  | a :: l, h => by
    simp only [List.foldr_cons]
    exact Nat.mul_le_mul (h a (List.mem_cons_self ..))
      (foldr_mul_le f g l (fun b hb => h b (List.mem_cons_of_mem a hb)))

theorem foldr_add_le {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ a ∈ l, f a ≤ g a) →
    l.foldr (fun a acc => f a + acc) 0 ≤ l.foldr (fun a acc => g a + acc) 0
  | [], _ => Nat.le_refl 0
  | a :: l, h => by
    simp only [List.foldr_cons]
    have h1 := h a (List.mem_cons_self ..)
    have h2 := foldr_add_le f g l (fun b hb => h b (List.mem_cons_of_mem a hb))
    omega

theorem foldr_add_lt {α : Type} (f g : α → Nat) :
    (l : List α) → (∀ a ∈ l, f a ≤ g a) → (∃ a ∈ l, f a < g a) →
    l.foldr (fun a acc => f a + acc) 0 < l.foldr (fun a acc => g a + acc) 0
  | [], _, ⟨_, ha, _⟩ => by simp at ha
  | a :: l, hle, ⟨w, hw, hlt⟩ => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp hw with rfl | hwl
    · have h2 := foldr_add_le f g l (fun b hb => hle b (List.mem_cons_of_mem w hb))
      omega
    · have h1 := hle a (List.mem_cons_self ..)
      have h2 := foldr_add_lt f g l (fun b hb => hle b (List.mem_cons_of_mem a hb)) ⟨w, hwl, hlt⟩
      omega

private theorem foldr_map_add {α β : Type} (f : β → Nat) (g : α → β) :
    (l : List α) → (l.map g).foldr (fun b acc => f b + acc) 0 = l.foldr (fun a acc => f (g a) + acc) 0
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.foldr_cons, foldr_map_add f g l]

theorem compressFamily_weight_ge {d : Nat} {w : Fin d → Nat → Nat}
    (hw : ∀ i a b, a ≤ b → w i b ≤ w i a)
    {F : List (Word d)} (hnd : F.Nodup) (i : Fin d) :
    familyWeight w F ≤ familyWeight w (compressFamily F i) := by
  unfold familyWeight compressFamily
  rw [foldr_map_add]
  apply foldr_add_le
  intro x _
  unfold cellWeight wordProdNat
  apply foldr_mul_le
  intro j _
  by_cases hji : j = i
  · subst hji
    simp only [compressWord, updateWord_self]
    exact hw j _ _ (fiberRank_le F hnd j x)
  · simp [compressWord, hji]

theorem compressFamily_potential_lt {d : Nat} {F : List (Word d)} (hnd : F.Nodup) (i : Fin d)
    (hstrict : ∃ x ∈ F, fiberRank F i x < x i) :
    potential (compressFamily F i) < potential F := by
  unfold potential compressFamily
  rw [foldr_map_add]
  apply foldr_add_lt
  · intro x _
    unfold wordSum
    apply foldr_add_le
    intro j _
    by_cases hji : j = i
    · subst hji; simp only [compressWord, updateWord_self]; exact fiberRank_le F hnd j x
    · simp [compressWord, hji]
  · obtain ⟨x, hx, hlt⟩ := hstrict
    refine ⟨x, hx, ?_⟩
    unfold wordSum
    apply foldr_add_lt
    · intro j _
      by_cases hji : j = i
      · subst hji; simp only [compressWord, updateWord_self]; exact fiberRank_le F hnd j x
      · simp [compressWord, hji]
    · exact ⟨i, List.mem_finRange i, by simp [compressWord, hlt]⟩

/-- If `fiberRank F i x = x i` for all `x ∈ F`, then `F` is a downset in coordinate `i`. -/
theorem downset_coord_of_fiberRank_eq {d : Nat} {F : List (Word d)} (hnd : F.Nodup) (i : Fin d)
    (heq : ∀ x ∈ F, fiberRank F i x = x i) :
    ∀ x ∈ F, ∀ v : Nat, v < x i → updateWord x i v ∈ F := by
  intro x hx v hv
  apply Classical.byContradiction
  intro hnot
  -- Then every y in the filter has y i ∈ {0, ..., x i - 1} \ {v}, so length ≤ x i - 1 < x i!
  let L := F.filter (fun y => sameExcept i x y && decide (y i < x i))
  have hlen : L.length = x i := heq x hx
  -- Map y ↦ if y i < v then y i else y i - 1 into {0, ..., x i - 2}
  let g : Word d → Nat := fun y => if y i < v then y i else y i - 1
  have hLnd : L.Nodup := nodup_filter _ _ hnd
  have hne_v : ∀ y ∈ L, y i ≠ v := by
    intro y hy hyi
    have hym := List.mem_filter.mp hy
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hym
    have hyeq : y = updateWord x i v := by
      funext j
      by_cases hj : j = i
      · subst hj; simp [hyi]
      · simp [hj, ((sameExcept_iff i x y).mp hym.2.1 j hj).symm]
    exact hnot (hyeq ▸ hym.1)
  have hgle : L.length ≤ x i - 1 := by
    apply length_filter_le_bound g L hLnd (x i - 1)
    · intro y hy
      have hym := List.mem_filter.mp hy
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hym
      have hnev := hne_v y hy
      simp only [g]
      split <;> omega
    · intro y hy z hz hgy
      have hym := List.mem_filter.mp hy
      have hzm := List.mem_filter.mp hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hym hzm
      have hnev_y := hne_v y hy
      have hnev_z := hne_v z hz
      simp only [g] at hgy
      have hyz : y i = z i := by split at hgy <;> split at hgy <;> omega
      exact word_eq_of_sameExcept_and_eq
        (sameExcept_trans i (sameExcept_symm i hym.2.1) hzm.2.1) hyz
  omega

/-! ### Coordinate-0 rank-nonincreasing compression -/

private theorem linComb_unslice_zero {d : Nat} :
    (S : List (Vec (2 ^ d))) → (c : Fin S.length → Rat) →
    linComb (S.map (fun a => unslice a vzero)) (fun i => c ⟨i.val, by have := i.isLt; simp only [List.length_map] at this; exact this⟩) =
      unslice (linComb S c) vzero
  | [], _ => by
    apply vec_eq_of_slices
    · change slice0 vzero = _; simp [linComb]
    · change slice1 vzero = _; simp [linComb]
  | a :: S, c => by
    apply vec_eq_of_slices
    · change slice0 (vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (unslice a vzero))
        (linComb (S.map (fun x => unslice x vzero)) (fun i => c ⟨i.val + 1, by have := i.isLt; simp only [List.length_map, List.length_cons] at this ⊢; omega⟩))) =
        slice0 (unslice (linComb (a :: S) c) vzero)
      rw [slice0_vadd, slice0_vsmul, slice0_unslice, slice0_unslice,
          linComb_unslice_zero S (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), slice0_unslice]
      rfl
    · change slice1 (vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (unslice a vzero))
        (linComb (S.map (fun x => unslice x vzero)) (fun i => c ⟨i.val + 1, by have := i.isLt; simp only [List.length_map, List.length_cons] at this ⊢; omega⟩))) =
        slice1 (unslice (linComb (a :: S) c) vzero)
      rw [slice1_vadd, slice1_vsmul, slice1_unslice, slice1_unslice, vsmul_vzero, vzero_add,
          linComb_unslice_zero S (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), slice1_unslice]

private theorem linComb_zero_unslice {d : Nat} :
    (S : List (Vec (2 ^ d))) → (c : Fin S.length → Rat) →
    linComb (S.map (fun b => unslice vzero b)) (fun i => c ⟨i.val, by have := i.isLt; simp only [List.length_map] at this; exact this⟩) =
      unslice vzero (linComb S c)
  | [], _ => by
    apply vec_eq_of_slices
    · change slice0 vzero = _; simp [linComb]
    · change slice1 vzero = _; simp [linComb]
  | b :: S, c => by
    apply vec_eq_of_slices
    · change slice0 (vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (unslice vzero b))
        (linComb (S.map (fun x => unslice vzero x)) (fun i => c ⟨i.val + 1, by have := i.isLt; simp only [List.length_map, List.length_cons] at this ⊢; omega⟩))) =
        slice0 (unslice vzero (linComb (b :: S) c))
      rw [slice0_vadd, slice0_vsmul, slice0_unslice, slice0_unslice, vsmul_vzero, vzero_add,
          linComb_zero_unslice S (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), slice0_unslice]
    · change slice1 (vadd (vsmul (c ⟨0, Nat.zero_lt_succ _⟩) (unslice vzero b))
        (linComb (S.map (fun x => unslice vzero x)) (fun i => c ⟨i.val + 1, by have := i.isLt; simp only [List.length_map, List.length_cons] at this ⊢; omega⟩))) =
        slice1 (unslice vzero (linComb (b :: S) c))
      rw [slice1_vadd, slice1_vsmul, slice1_unslice, slice1_unslice,
          linComb_zero_unslice S (fun i => c ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩), slice1_unslice]
      rfl

private theorem linComb_cast {n : Nat} {S T : List (Vec n)} (heq : S = T) (f : Fin S.length → Rat) :
    linComb S f = linComb T (fun i => f ⟨i.val, heq ▸ i.isLt⟩) := by
  subst heq; rfl

theorem rank_compress_zero_le {d : Nat} (F : List (Word (d + 1))) :
    rank ((compressFamily F ⟨0, Nat.zero_lt_succ d⟩).map (wordVec (d + 1))) ≤
    rank (F.map (wordVec (d + 1))) := by
  let i0 : Fin (d + 1) := ⟨0, Nat.zero_lt_succ d⟩
  let A_vecs := (F.map wordTail).map (wordVec d)
  let F2 := F.filter (fun x => decide (1 ≤ fiberRank F i0 x))
  let B2_vecs := (F2.map wordTail).map (wordVec d)
  obtain ⟨Ba, hBa_i, hBa_s, hBa_sub⟩ := exists_basis A_vecs
  obtain ⟨Bb, hBb_i, hBb_s, hBb_sub⟩ := exists_basis B2_vecs
  -- Part 1: Compressed vectors lie in Span(unslice Ba 0 ++ unslice 0 Bb)
  let G := Ba.map (fun a => unslice a vzero) ++ Bb.map (fun b => unslice vzero b)
  have hcomp_span : ∀ v ∈ (compressFamily F i0).map (wordVec (d + 1)), InSpan G v := by
    intro v hv
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    have htail_eq : wordTail (compressWord F i0 x) = wordTail x := by
      funext j
      simp [wordTail, compressWord, i0, Fin.ext_iff]
    have hdecomp : wordVec (d + 1) (compressWord F i0 x) =
        vadd (unslice (wordVec d (wordTail x)) vzero)
             (vsmul (fiberRank F i0 x : Rat) (unslice vzero (wordVec d (wordTail x)))) := by
      apply vec_eq_of_slices
      · simp [htail_eq, vsmul_vzero, vadd_zero]
      · simp only [slice1_wordVec, slice1_vadd, slice1_unslice, slice1_vsmul, vzero_add]
        rw [htail_eq]
        simp [compressWord, i0]
    rw [hdecomp]
    apply inSpan_add
    · -- First term: wordVec d (wordTail x) ∈ Span Ba
      have hmemA : wordVec d (wordTail x) ∈ A_vecs :=
        List.mem_map.mpr ⟨wordTail x, List.mem_map.mpr ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨c, hc⟩ := (hBa_s _).mpr (inSpan_mem hmemA)
      apply inSpan_append_left
      refine ⟨fun k => c ⟨k.val, by have := k.isLt; simp at this; exact this⟩, ?_⟩
      rw [linComb_unslice_zero Ba c, hc]
    · -- Second term
      by_cases hr0 : fiberRank F i0 x = 0
      · simp [hr0, vsmul_zero, inSpan_zero]
      · have hr1 : 1 ≤ fiberRank F i0 x := by omega
        have hx2 : x ∈ F2 := List.mem_filter.mpr ⟨hx, decide_eq_true hr1⟩
        have hmemB : wordVec d (wordTail x) ∈ B2_vecs :=
          List.mem_map.mpr ⟨wordTail x, List.mem_map.mpr ⟨x, hx2, rfl⟩, rfl⟩
        obtain ⟨c, hc⟩ := (hBb_s _).mpr (inSpan_mem hmemB)
        apply inSpan_smul
        apply inSpan_append_right
        refine ⟨fun k => c ⟨k.val, by have := k.isLt; simp at this; exact this⟩, ?_⟩
        rw [linComb_zero_unslice Bb c, hc]
  have hle1 : rank ((compressFamily F i0).map (wordVec (d + 1))) ≤ Ba.length + Bb.length := by
    have h1 : rank ((compressFamily F i0).map (wordVec (d + 1))) ≤ rank G := rank_le_of_span hcomp_span
    have h2 : rank G ≤ G.length := rank_le_length G
    have h3 : G.length = Ba.length + Bb.length := by simp [G]
    omega
  -- Part 2: Lift Ba and Bb into Span(F.map (wordVec (d+1)))
  have hex_liftA : ∀ a ∈ Ba, ∃ v : Vec (2 ^ (d + 1)), v ∈ F.map (wordVec (d + 1)) ∧ slice0 v = a := by
    intro a ha
    have haA := hBa_sub a ha
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp haA
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact ⟨wordVec (d + 1) x, List.mem_map.mpr ⟨x, hx, rfl⟩, slice0_wordVec x⟩
  have hliftA_list : ∃ BaL : List (Vec (2 ^ (d + 1))),
      BaL.length = Ba.length ∧
      BaL.map slice0 = Ba ∧
      ∀ v ∈ BaL, InSpan (F.map (wordVec (d + 1))) v := by
    clear hBa_i hBa_s hcomp_span hle1
    induction Ba with
    | nil => exact ⟨[], rfl, rfl, fun _ h => by simp at h⟩
    | cons a as ih =>
      obtain ⟨v, hvF, hv0⟩ := hex_liftA a (List.mem_cons_self ..)
      obtain ⟨asL, hlen, hmap, hspan⟩ := ih (fun x hx => hBa_sub x (List.mem_cons_of_mem a hx))
        (fun x hx => hex_liftA x (List.mem_cons_of_mem a hx))
      refine ⟨v :: asL, by simp [hlen], by simp [hv0, hmap], ?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact inSpan_mem hvF
      · exact hspan u hu'
  obtain ⟨BaL, hBaL_len, hBaL_map, hBaL_span⟩ := hliftA_list
  let BbL := Bb.map (fun b => unslice vzero b)
  have hBbL_span : ∀ v ∈ BbL, InSpan (F.map (wordVec (d + 1))) v := by
    intro v hv
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hv
    have hbB := hBb_sub b hb
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hbB
    obtain ⟨x, hx2, rfl⟩ := List.mem_map.mp hz
    have hxm := List.mem_filter.mp hx2
    have hxF : x ∈ F := hxm.1
    have hpos : 0 < (F.filter (fun y => sameExcept i0 x y && decide (y i0 < x i0))).length := by
      have := decide_eq_true_eq.mp hxm.2
      unfold fiberRank at this; omega
    have hne_nil : F.filter (fun y => sameExcept i0 x y && decide (y i0 < x i0)) ≠ [] := by
      intro hnil; simp [hnil] at hpos
    obtain ⟨y, hy_filt⟩ := List.exists_mem_of_ne_nil _ hne_nil
    have hym := List.mem_filter.mp hy_filt
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hym
    have hyF : y ∈ F := hym.1
    have htail_xy : wordTail y = wordTail x := by
      funext j
      exact ((sameExcept_iff i0 x y).mp hym.2.1 ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
        (by simp [i0, Fin.ext_iff])).symm
    have hdiff_ne : ((x i0 : Rat) - (y i0 : Rat)) ≠ 0 := by
      intro heq
      have hxy : (x i0 : Rat) = (y i0 : Rat) := by
        have := congrArg (fun t => t + (y i0 : Rat)) heq
        rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at this
        exact this
      have hnum := congrArg Rat.num hxy
      simp at hnum
      omega
    have hformula : unslice vzero (wordVec d (wordTail x)) =
        vsmul ((x i0 : Rat) - (y i0 : Rat))⁻¹ (vsub (wordVec (d + 1) x) (wordVec (d + 1) y)) := by
      apply vec_eq_of_slices
      · simp only [slice0_unslice, slice0_vsmul]
        funext q
        simp only [vzero_apply, vsmul_apply, slice0, vsub_apply]
        have h0x : wordVec (d + 1) x ⟨2 * q.val, by rw [pow_two_succ]; omega⟩ = wordVec d (wordTail x) q :=
          congrFun (slice0_wordVec x) q
        have h0y : wordVec (d + 1) y ⟨2 * q.val, by rw [pow_two_succ]; omega⟩ = wordVec d (wordTail y) q :=
          congrFun (slice0_wordVec y) q
        rw [h0x, h0y, htail_xy, Rat.sub_self, Rat.mul_zero]
      · simp only [slice1_unslice, slice1_vsmul]
        funext q
        simp only [vsmul_apply, slice1, vsub_apply]
        have h1x : wordVec (d + 1) x ⟨2 * q.val + 1, by rw [pow_two_succ]; omega⟩ =
            (x i0 : Rat) * wordVec d (wordTail x) q :=
          congrFun (slice1_wordVec x) q
        have h1y : wordVec (d + 1) y ⟨2 * q.val + 1, by rw [pow_two_succ]; omega⟩ =
            (y i0 : Rat) * wordVec d (wordTail y) q :=
          congrFun (slice1_wordVec y) q
        rw [h1x, h1y, htail_xy]
        have hfac : ((x i0 : Rat) - (y i0 : Rat)) * wordVec d (wordTail x) q =
            (x i0 : Rat) * wordVec d (wordTail x) q - (y i0 : Rat) * wordVec d (wordTail x) q := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul]
        rw [← hfac, ← Rat.mul_assoc, Rat.inv_mul_cancel _ hdiff_ne, Rat.one_mul]
    rw [hformula]
    exact inSpan_smul _ (inSpan_sub (inSpan_mem (List.mem_map.mpr ⟨x, hxF, rfl⟩))
                                    (inSpan_mem (List.mem_map.mpr ⟨y, hyF, rfl⟩)))
  have hindep : LinIndep (BaL ++ BbL) := by
    intro c hc
    rw [linComb_append] at hc
    let c1 : Fin BaL.length → Rat := fun i => c ⟨i.val, by simp only [List.length_append]; omega⟩
    let c2 : Fin BbL.length → Rat := fun j => c ⟨BaL.length + j.val, by simp only [List.length_append]; omega⟩
    have hc1 : ∀ i : Fin BaL.length, c1 i = 0 := by
      have h0 := congrArg slice0 hc
      rw [slice0_vzero, slice0_vadd, slice0_linComb, slice0_linComb] at h0
      have hBb0 : linComb (BbL.map slice0) (fun i => c2 ⟨i.val, by have := i.isLt; simp only [List.length_map] at this; exact this⟩) = vzero := by
        have hmap0 : BbL.map slice0 = Bb.map (fun _ => vzero) := by
          simp [BbL, List.map_map, Function.comp_def]
        have hzero_map : ∀ (L : List (Vec (2 ^ d))) (a : Fin (L.map (fun _ => (vzero : Vec (2 ^ d)))).length → Rat),
            linComb (L.map (fun _ => vzero)) a = vzero := by
          intro L
          induction L with
          | nil => intro _; rfl
          | cons _ ls ih => intro a; change vadd (vsmul _ vzero) (linComb (ls.map (fun _ => vzero)) _) = vzero; rw [vsmul_vzero, vzero_add, ih]
        rw [linComb_cast hmap0]
        exact hzero_map Bb _
      rw [hBb0, vadd_zero] at h0
      have hBa0 : linComb Ba (fun i => c1 ⟨i.val, hBaL_len.symm ▸ i.isLt⟩) = vzero := by
        rw [linComb_cast hBaL_map] at h0
        exact h0
      intro i
      exact hBa_i _ hBa0 ⟨i.val, hBaL_len ▸ i.isLt⟩
    have h1zero : linComb BaL c1 = vzero := by
      rw [linComb_congr hc1, linComb_zero]
    have h2zero : linComb BbL c2 = vzero := by
      have : vadd (linComb BaL c1) (linComb BbL c2) = vzero := hc
      rwa [h1zero, vzero_add] at this
    have hc2 : ∀ j : Fin BbL.length, c2 j = 0 := by
      have h1 := congrArg slice1 h2zero
      rw [slice1_vzero, slice1_linComb] at h1
      have hmap1 : BbL.map slice1 = Bb := by
        simp [BbL, List.map_map, Function.comp_def]
      rw [linComb_cast hmap1] at h1
      intro j
      have hjB : j.val < Bb.length := by have := j.isLt; simp only [BbL, List.length_map] at this; exact this
      exact hBb_i _ h1 ⟨j.val, hjB⟩
    intro k
    by_cases hk : k.val < BaL.length
    · exact hc1 ⟨k.val, hk⟩
    · have hkj : k.val - BaL.length < BbL.length := by
        have := k.isLt; simp only [List.length_append] at this; omega
      have h := hc2 ⟨k.val - BaL.length, hkj⟩
      simpa [c2, Nat.add_sub_of_le (Nat.le_of_not_lt hk)] using h
  have hle2 : Ba.length + Bb.length ≤ rank (F.map (wordVec (d + 1))) := by
    have h := linIndep_le_rank hindep (fun v hv => by
      rcases List.mem_append.mp hv with hv1 | hv2
      · exact hBaL_span v hv1
      · exact hBbL_span v hv2)
    simp only [List.length_append, hBaL_len, BbL, List.length_map] at h
    exact h
  exact Nat.le_trans hle1 hle2

end AlonDefant
