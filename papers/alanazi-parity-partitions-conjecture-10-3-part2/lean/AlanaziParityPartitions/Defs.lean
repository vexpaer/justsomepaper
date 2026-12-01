/-!
# Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934v1) Conjecture 10.3, Part 2
## Core Definitions, Enumerators, and Elementary Partition Identities

Pure Lean 4 (zero Mathlib) definitions of:
* `p_o_ge minP n`: partitions of `n` into odd parts `≥ minP`
* `p_o n`: partitions of `n` into odd parts (`= p_o_ge 1 n`)
* `d n`: partitions of `n` into distinct positive parts
* `p_ou_ed_BW n`: partitions of `n` in `P_{ou}^{ed,(BW)}(n)` (unrestricted odd parts below
  distinct even parts, Convention (BW))
* `p_ed_ou_BW n`: partitions of `n` in `P_{ed}^{ou,(BW)}(n)` (distinct even parts below
  unrestricted odd parts, Convention (BW))
-/

namespace AlanaziParityPartitions

/-! ### Basic List Predicates and Sum -/

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

@[simp] theorem sumList_nil : sumList [] = 0 := rfl
@[simp] theorem sumList_cons (x : Nat) (xs : List Nat) : sumList (x :: xs) = x + sumList xs := rfl

theorem sumList_append (xs ys : List Nat) : sumList (xs ++ ys) = sumList xs + sumList ys := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

theorem mem_le_sumList {y : Nat} {xs : List Nat} (hy : y ∈ xs) : y ≤ sumList xs := by
  induction xs with
  | nil => cases hy
  | cons a tl ih =>
    cases hy with
    | head => simp
    | tail _ h => have := ih h; simp; omega

/-- Weakly decreasing list with all entries `≤ bound`. -/
def WeakDesc (bound : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ bound ∧ WeakDesc x xs

/-- Strictly decreasing list with all entries `≤ bound`. -/
def StrictDesc (bound : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x ≤ bound ∧ (∀ y ∈ xs, y < x) ∧ StrictDesc x xs

theorem weakDesc_mono {a b : Nat} {xs : List Nat} (hab : a ≤ b) (h : WeakDesc a xs) :
    WeakDesc b xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Nat.le_trans h.1 hab, h.2⟩

theorem weakDesc_le_bound {b : Nat} {xs : List Nat} (h : WeakDesc b xs) :
    ∀ x ∈ xs, x ≤ b := by
  induction xs generalizing b with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact Nat.le_trans (ih h.2 x hmem) h.1

theorem strictDesc_mono {a b : Nat} {xs : List Nat} (hab : a ≤ b) (h : StrictDesc a xs) :
    StrictDesc b xs := by
  cases xs with
  | nil => trivial
  | cons x xs => exact ⟨Nat.le_trans h.1 hab, h.2.1, h.2.2⟩

theorem strictDesc_le_bound {b : Nat} {xs : List Nat} (h : StrictDesc b xs) :
    ∀ x ∈ xs, x ≤ b := by
  cases xs with
  | nil => intro x hx; cases hx
  | cons a xs =>
    intro x hx
    cases hx with
    | head => exact h.1
    | tail _ hmem => exact Nat.le_trans (Nat.le_of_lt (h.2.1 x hmem)) h.1

theorem strictDesc_of_cons {a b : Nat} {xs : List Nat}
    (ha : a ≤ b) (hlt : ∀ y ∈ xs, y < a) (hxs : StrictDesc a xs) :
    StrictDesc b (a :: xs) := ⟨ha, hlt, hxs⟩

theorem dropLast_append_getLast! : ∀ (xs : List Nat), xs ≠ [] → xs.dropLast ++ [xs.getLast!] = xs
  | [], h => absurd rfl h
  | [_], _ => rfl
  | a :: b :: tl, _ => by
    have ih := dropLast_append_getLast! (b :: tl) (by simp)
    simpa [List.dropLast, List.getLast!] using congrArg (a :: ·) ih

/-! ### Nodup and Counting Lemmas -/

def Nodup : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ Nodup xs

theorem nodup_append {xs ys : List α} (hx : Nodup xs) (hy : Nodup ys)
    (hdisj : ∀ a, a ∈ xs → a ∉ ys) : Nodup (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    refine ⟨?_, ih hx.2 (fun b hb => hdisj b (List.mem_cons_of_mem a hb))⟩
    intro hmem
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hx.1 h1
    · exact hdisj a (List.mem_cons_self ..) h2

theorem nodup_map {f : α → β} {xs : List α} (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b)
    (hnd : Nodup xs) : Nodup (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    refine ⟨?_, ih (fun x hx y hy hxy => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy) hnd.2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
    have hab : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hfb
    subst hab
    exact hnd.1 hb

theorem nodup_filter (p : α → Bool) {xs : List α} (hnd : Nodup xs) : Nodup (xs.filter p) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    simp only [List.filter]
    cases hp : p a
    · exact ih hnd.2
    · refine ⟨?_, ih hnd.2⟩
      intro hmem
      exact hnd.1 (List.mem_filter.mp hmem).1

theorem length_le_of_subset_nodup {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : Nodup xs) (hsub : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hnd' : Nodup xs := hnd.2
    let ys' := ys.erase a
    have hsub' : ∀ b ∈ xs, b ∈ ys' := by
      intro b hb
      have hba : b ≠ a := fun h => hnd.1 (h ▸ hb)
      exact (List.mem_erase_of_ne hba).mpr (hsub b (List.mem_cons_of_mem a hb))
    have hlen : ys'.length + 1 = ys.length := by
      have h1 : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem ha
      have hpos : 0 < ys.length := List.length_pos_of_mem ha
      dsimp only [ys']
      omega
    have hrec := ih hnd' hsub'
    simp only [List.length_cons]
    omega

theorem length_le_of_inj_nodup {α β : Type} [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β)
    (hnd : Nodup xs)
    (hmem : ∀ a ∈ xs, f a ∈ ys)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) :
    xs.length ≤ ys.length := by
  have h1 : (xs.map f).length = xs.length := List.length_map ..
  rw [← h1]
  apply length_le_of_subset_nodup (nodup_map hinj hnd)
  intro b hb
  rcases List.mem_map.mp hb with ⟨a, ha, rfl⟩
  exact hmem a ha

theorem length_add_le_of_disjoint_inj {α β γ : Type} [DecidableEq γ]
    {xs : List α} {ys : List β} {zs : List γ}
    (f : α → γ) (g : β → γ)
    (hndx : Nodup xs) (hndy : Nodup ys)
    (hmemx : ∀ a ∈ xs, f a ∈ zs) (hmemy : ∀ b ∈ ys, g b ∈ zs)
    (hinjx : ∀ a₁ ∈ xs, ∀ a₂ ∈ xs, f a₁ = f a₂ → a₁ = a₂)
    (hinjy : ∀ b₁ ∈ ys, ∀ b₂ ∈ ys, g b₁ = g b₂ → b₁ = b₂)
    (hdisj : ∀ a ∈ xs, ∀ b ∈ ys, f a ≠ g b) :
    xs.length + ys.length ≤ zs.length := by
  have hnd : Nodup (xs.map f ++ ys.map g) := by
    apply nodup_append (nodup_map hinjx hndx) (nodup_map hinjy hndy)
    intro c hcx hcy
    rcases List.mem_map.mp hcx with ⟨a, ha, rfl⟩
    rcases List.mem_map.mp hcy with ⟨b, hb, hfg⟩
    exact hdisj a ha b hb hfg.symm
  have hsub : ∀ c ∈ xs.map f ++ ys.map g, c ∈ zs := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨a, ha, rfl⟩; exact hmemx a ha
    · rcases List.mem_map.mp h2 with ⟨b, hb, rfl⟩; exact hmemy b hb
  have hle := length_le_of_subset_nodup hnd hsub
  simp [List.length_append, List.length_map] at hle
  exact hle

theorem length_filter_add_not (p : α → Bool) (xs : List α) :
    (xs.filter p).length + (xs.filter (fun x => !p x)).length = xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.filter]
    cases p a <;> simp <;> omega

theorem length_eq_of_bij_nodup {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β} (f : α → β) (g : β → α)
    (hndx : Nodup xs) (hndy : Nodup ys)
    (hf : ∀ a ∈ xs, f a ∈ ys) (hg : ∀ b ∈ ys, g b ∈ xs)
    (hfg : ∀ a ∈ xs, g (f a) = a) (hgf : ∀ b ∈ ys, f (g b) = b) :
    xs.length = ys.length := by
  have h1 : xs.length ≤ ys.length :=
    length_le_of_inj_nodup f hndx hf (fun a ha b hb h => by rw [← hfg a ha, ← hfg b hb, h])
  have h2 : ys.length ≤ xs.length :=
    length_le_of_inj_nodup g hndy hg (fun a ha b hb h => by rw [← hgf a ha, ← hgf b hb, h])
  omega

theorem length_flatMap_sum {α β : Type} (f : α → List β) (xs : List α) :
    (xs.flatMap f).length = sumList (xs.map (fun x => (f x).length)) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.length_append, ih]

theorem nodup_flatMap {α β : Type} {f : α → List β} {xs : List α}
    (hnd : Nodup xs)
    (hf : ∀ a ∈ xs, Nodup (f a))
    (hdisj : ∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → ∀ y ∈ f a, y ∉ f b) :
    Nodup (xs.flatMap f) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    simp only [List.flatMap_cons]
    apply nodup_append (hf a (List.mem_cons_self ..))
    · exact ih hnd.2 (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
    · intro y hya hyxs
      rcases List.mem_flatMap.mp hyxs with ⟨b, hb, hyb⟩
      have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab y hya hyb

/-! ### 1. Odd-Part Partition Enumerator `oddEnum minP maxP n` -/

/-- Specification of an odd-part partition of `n` with parts in `[minP, maxP]`. -/
def IsOddPart (minP maxP n : Nat) (xs : List Nat) : Prop :=
  sumList xs = n ∧ WeakDesc maxP xs ∧ ∀ x ∈ xs, minP ≤ x ∧ x % 2 = 1

/-- Constructive enumerator of all odd-part partitions of `n` with parts in `[minP, maxP]`. -/
def oddEnum (minP maxP n : Nat) : List (List Nat) :=
  if n = 0 then [[]]
  else if maxP < minP then []
  else if maxP % 2 = 0 then
    if maxP = 0 then [] else oddEnum minP (maxP - 1) n
  else
    (if maxP ≤ n then (oddEnum minP maxP (n - maxP)).map (maxP :: ·) else []) ++
    oddEnum minP (maxP - 1) n
termination_by (n, maxP)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

theorem mem_oddEnum (minP maxP n : Nat) (xs : List Nat) :
    xs ∈ oddEnum minP maxP n ↔ IsOddPart minP maxP n xs := by
  induction maxP, n using oddEnum.induct minP generalizing xs with
  | case1 maxP =>
    rw [oddEnum]
    simp only [↓reduceIte, List.mem_singleton, IsOddPart]
    constructor
    · rintro rfl; exact ⟨rfl, trivial, fun _ h => by cases h⟩
    · rintro ⟨hsum, _, hmem⟩
      cases xs with
      | nil => rfl
      | cons a xs =>
        have ha := (hmem a (List.mem_cons_self ..)).2
        simp at hsum; omega
  | case2 maxP n hn hlt =>
    rw [oddEnum]
    simp only [hn, hlt, ↓reduceIte, List.not_mem_nil, false_iff, IsOddPart]
    rintro ⟨hsum, hdesc, hmem⟩
    cases xs with
    | nil => simp at hsum; exact hn hsum.symm
    | cons a xs =>
      have h1 : a ≤ maxP := hdesc.1
      have h2 : minP ≤ a := (hmem a (List.mem_cons_self ..)).1
      omega
  | case3 n hn hge =>
    rw [oddEnum]
    simp only [hn, hge, ↓reduceIte, List.not_mem_nil, false_iff, IsOddPart]
    rintro ⟨hsum, hdesc, hmem⟩
    cases xs with
    | nil => simp at hsum; exact hn hsum.symm
    | cons a xs =>
      have h1 : a ≤ 0 := hdesc.1
      have h2 : a % 2 = 1 := (hmem a (List.mem_cons_self ..)).2
      omega
  | case4 maxP n hn hge heven hne0 ih =>
    rw [oddEnum]
    simp only [hn, hge, heven, hne0, ↓reduceIte]
    rw [ih]
    unfold IsOddPart
    constructor
    · rintro ⟨hsum, hdesc, hmem⟩
      exact ⟨hsum, weakDesc_mono (by omega) hdesc, hmem⟩
    · rintro ⟨hsum, hdesc, hmem⟩
      refine ⟨hsum, ?_, hmem⟩
      cases xs with
      | nil => trivial
      | cons a xs =>
        have ha1 : a ≤ maxP := hdesc.1
        have ha2 : a % 2 = 1 := (hmem a (List.mem_cons_self ..)).2
        exact ⟨by omega, hdesc.2⟩
  | case5 maxP n hn hge hodd ih_take ih_skip =>
    rw [oddEnum]
    simp only [hn, hge, hodd, ↓reduceIte, List.mem_append]
    constructor
    · intro h
      rcases h with h1 | h2
      · split at h1
        · next hle =>
          rcases List.mem_map.mp h1 with ⟨ys, hys, rfl⟩
          have ⟨hsum, hdesc, hmem⟩ := (ih_take hle ys).mp hys
          refine ⟨by simp [hsum]; omega, ⟨Nat.le_refl maxP, hdesc⟩, ?_⟩
          intro x hx
          cases hx with
          | head => exact ⟨by omega, by omega⟩
          | tail _ h => exact hmem x h
        · cases h1
      · have ⟨hsum, hdesc, hmem⟩ := (ih_skip xs).mp h2
        exact ⟨hsum, weakDesc_mono (by omega) hdesc, hmem⟩
    · rintro ⟨hsum, hdesc, hmem⟩
      cases xs with
      | nil => simp at hsum; exact absurd hsum.symm hn
      | cons a xs =>
        by_cases ha : a = maxP
        · subst ha
          left
          have hle : a ≤ n := by simp at hsum; omega
          simp only [hle, ↓reduceIte, List.mem_map]
          refine ⟨xs, (ih_take hle xs).mpr ⟨by simp at hsum; omega, hdesc.2,
            fun x hx => hmem x (List.mem_cons_of_mem a hx)⟩, rfl⟩
        · right
          apply (ih_skip (a :: xs)).mpr
          have h1 : a ≤ maxP := hdesc.1
          exact ⟨hsum, ⟨by omega, hdesc.2⟩, hmem⟩

theorem nodup_oddEnum (minP maxP n : Nat) : Nodup (oddEnum minP maxP n) := by
  induction maxP, n using oddEnum.induct minP with
  | case1 maxP => rw [oddEnum]; simp [Nodup]
  | case2 maxP n hn hlt => rw [oddEnum]; simp [hn, hlt, Nodup]
  | case3 n hn hge => rw [oddEnum]; simp [hn, hge, Nodup]
  | case4 maxP n hn hge heven hne0 ih =>
    rw [oddEnum]; simp only [hn, hge, heven, hne0, ↓reduceIte]; exact ih
  | case5 maxP n hn hge hodd ih_take ih_skip =>
    rw [oddEnum]; simp only [hn, hge, hodd, ↓reduceIte]
    apply nodup_append
    · split
      · next hle =>
        exact nodup_map (fun _ _ _ _ h => (List.cons.inj h).2) (ih_take hle)
      · trivial
    · exact ih_skip
    · intro xs hx1 hx2
      split at hx1
      · next hle =>
        rcases List.mem_map.mp hx1 with ⟨ys, _, rfl⟩
        have hdesc := ((mem_oddEnum minP (maxP - 1) n (maxP :: ys)).mp hx2).2.1
        have : maxP ≤ maxP - 1 := hdesc.1
        omega
      · cases hx1

/-- Number of partitions of `n` into odd parts `≥ minP`. -/
def p_o_ge (minP n : Nat) : Nat := (oddEnum minP n n).length

/-- Number of partitions of `n` into odd parts (`≥ 1`). -/
def p_o (n : Nat) : Nat := p_o_ge 1 n

theorem oddEnum_maxP_ge {minP maxP n : Nat} (h : n ≤ maxP) :
    ∀ xs, xs ∈ oddEnum minP maxP n ↔ xs ∈ oddEnum minP n n := by
  intro xs
  rw [mem_oddEnum, mem_oddEnum]
  unfold IsOddPart
  constructor
  · rintro ⟨hsum, hdesc, hmem⟩
    refine ⟨hsum, ?_, hmem⟩
    cases xs with
    | nil => trivial
    | cons a xs => exact ⟨by simp at hsum; omega, hdesc.2⟩
  · rintro ⟨hsum, hdesc, hmem⟩
    exact ⟨hsum, weakDesc_mono h hdesc, hmem⟩

theorem length_oddEnum_maxP_ge {minP maxP n : Nat} (h : n ≤ maxP) :
    (oddEnum minP maxP n).length = p_o_ge minP n := by
  apply length_eq_of_bij_nodup id id (nodup_oddEnum minP maxP n) (nodup_oddEnum minP n n)
  · intro a ha; exact (oddEnum_maxP_ge h a).mp ha
  · intro b hb; exact (oddEnum_maxP_ge h b).mpr hb
  · intro _ _; rfl
  · intro _ _; rfl

/-- Exact fundamental recurrence for odd parts: splitting by presence of `2*r + 1`. -/
theorem p_o_ge_rec (r n : Nat) :
    p_o_ge (2 * r + 1) n =
      (if 2 * r + 1 ≤ n then p_o_ge (2 * r + 1) (n - (2 * r + 1)) else 0) +
      p_o_ge (2 * r + 3) n := by
  let L := oddEnum (2 * r + 1) n n
  have hnd : Nodup L := nodup_oddEnum (2 * r + 1) n n
  let pred : List Nat → Bool := fun xs => xs.contains (2 * r + 1)
  have hsplit := length_filter_add_not pred L
  have h1 : (L.filter (fun xs => !pred xs)).length = p_o_ge (2 * r + 3) n := by
    apply length_eq_of_bij_nodup id id (nodup_filter _ hnd) (nodup_oddEnum (2 * r + 3) n n)
    · intro xs hxs
      have ⟨hmem, hnp⟩ := List.mem_filter.mp hxs
      have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum _ _ _ _).mp hmem
      apply (mem_oddEnum _ _ _ _).mpr
      refine ⟨hsum, hdesc, fun x hx => ?_⟩
      have ⟨hx1, hx2⟩ := hall x hx
      have hne : x ≠ 2 * r + 1 := by
        intro heq
        have hcon : xs.contains (2 * r + 1) = true := List.contains_iff_mem.mpr (heq ▸ hx)
        simp [pred] at hnp
        exact hnp (List.contains_iff_mem.mp hcon)
      exact ⟨by omega, hx2⟩
    · intro xs hxs
      have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum _ _ _ _).mp hxs
      apply List.mem_filter.mpr
      refine ⟨(mem_oddEnum _ _ _ _).mpr ⟨hsum, hdesc, fun x hx => ⟨by have := (hall x hx).1; omega, (hall x hx).2⟩⟩, ?_⟩
      simp only [pred, Bool.not_eq_true']
      cases hc : xs.contains (2 * r + 1)
      · exact hc
      · have hmem' := List.contains_iff_mem.mp hc
        have := (hall (2 * r + 1) hmem').1
        omega
    · intro _ _; rfl
    · intro _ _; rfl
  have h2 : (L.filter pred).length =
      if 2 * r + 1 ≤ n then p_o_ge (2 * r + 1) (n - (2 * r + 1)) else 0 := by
    split
    · next hle =>
      let dropLast : List Nat → List Nat := fun xs => xs.dropLast
      let addLast : List Nat → List Nat := fun xs => xs ++ [2 * r + 1]
      have hmem_add : ∀ ys ∈ oddEnum (2 * r + 1) (n - (2 * r + 1)) (n - (2 * r + 1)),
          addLast ys ∈ L.filter pred := by
        intro ys hys
        have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum _ _ _ _).mp hys
        apply List.mem_filter.mpr
        refine ⟨(mem_oddEnum _ _ _ _).mpr ⟨?_, ?_, ?_⟩, ?_⟩
        · simp [addLast, sumList_append, hsum]; omega
        · have hdesc_append : ∀ (b : Nat) (zs : List Nat),
              WeakDesc b zs → (∀ z ∈ zs, 2 * r + 1 ≤ z) → 2 * r + 1 ≤ b →
              WeakDesc b (zs ++ [2 * r + 1]) := by
            intro b zs hd hz hb
            induction zs generalizing b with
            | nil => exact ⟨hb, trivial⟩
            | cons a zs ih =>
              exact ⟨hd.1, ih a hd.2 (fun z h => hz z (List.mem_cons_of_mem a h))
                (hz a (List.mem_cons_self ..))⟩
          exact hdesc_append n ys (weakDesc_mono (by omega) hdesc) (fun z hz => (hall z hz).1) hle
        · intro x hx
          rcases List.mem_append.mp hx with h | h
          · exact hall x h
          · simp at h; subst h; exact ⟨Nat.le_refl _, by omega⟩
        · simp [pred, addLast]
      have hlast_eq : ∀ xs ∈ L.filter pred, xs ≠ [] ∧ xs.getLast! = 2 * r + 1 := by
        intro xs hxs
        have ⟨hmem, hp⟩ := List.mem_filter.mp hxs
        have ⟨_, hdesc, hall⟩ := (mem_oddEnum _ _ _ _).mp hmem
        have hcon : 2 * r + 1 ∈ xs := List.contains_iff_mem.mp hp
        have hne : xs ≠ [] := fun h => by subst h; cases hcon
        refine ⟨hne, ?_⟩
        have haux : ∀ (b : Nat) (zs : List Nat),
            zs ≠ [] → WeakDesc b zs → (∀ x ∈ zs, 2 * r + 1 ≤ x) → 2 * r + 1 ∈ zs →
            zs.getLast! = 2 * r + 1 := by
          intro b zs hne hd ha hm
          induction zs generalizing b with
          | nil => exact absurd rfl hne
          | cons a zs ih =>
            cases zs with
            | nil =>
              simp only [List.mem_singleton] at hm
              simp [hm]
            | cons c zs' =>
              have hlast_cons : (a :: c :: zs').getLast! = (c :: zs').getLast! := by simp
              rw [hlast_cons]
              by_cases hc : 2 * r + 1 ∈ c :: zs'
              · exact ih a (by simp) hd.2 (fun x hx => ha x (List.mem_cons_of_mem a hx)) hc
              · have ha_eq : a = 2 * r + 1 := by
                  cases hm with
                  | head => rfl
                  | tail _ h => exact absurd h hc
                have hc_le : c ≤ 2 * r + 1 := ha_eq ▸ hd.2.1
                have hc_ge : 2 * r + 1 ≤ c := ha c (List.mem_cons_of_mem a (List.mem_cons_self ..))
                have : c = 2 * r + 1 := by omega
                exact absurd (this ▸ List.mem_cons_self ..) hc
        exact haux n xs hne hdesc (fun x hx => (hall x hx).1) hcon
      have hdrop_add : ∀ xs ∈ L.filter pred, addLast (dropLast xs) = xs := by
        intro xs hxs
        have ⟨hne, hlast⟩ := hlast_eq xs hxs
        have h1 := dropLast_append_getLast! xs hne
        rw [hlast] at h1
        exact h1
      have hmem_drop : ∀ xs ∈ L.filter pred,
          dropLast xs ∈ oddEnum (2 * r + 1) (n - (2 * r + 1)) (n - (2 * r + 1)) := by
        intro xs hxs
        have ⟨hmem, _⟩ := List.mem_filter.mp hxs
        have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum _ _ _ _).mp hmem
        have hrec := hdrop_add xs hxs
        apply (mem_oddEnum _ _ _ _).mpr
        have hsum' : sumList (dropLast xs) = n - (2 * r + 1) := by
          have : sumList (dropLast xs ++ [2 * r + 1]) = n := by simpa [addLast, hrec] using hsum
          simp [sumList_append] at this; omega
        have hsub : ∀ x ∈ dropLast xs, x ∈ xs := by
          intro x hx; rw [← hrec]; exact List.mem_append_left _ hx
        have hdesc' : WeakDesc (n - (2 * r + 1)) (dropLast xs) := by
          have hwd_pref : ∀ (b : Nat) (us vs : List Nat), WeakDesc b (us ++ vs) → WeakDesc b us := by
            intro b us vs h
            induction us generalizing b with
            | nil => trivial
            | cons a us ih => exact ⟨h.1, ih a h.2⟩
          have hd0 : WeakDesc n (dropLast xs) :=
            hwd_pref n (dropLast xs) [2 * r + 1] (by simpa [addLast, hrec] using hdesc)
          cases hdl : dropLast xs with
          | nil => trivial
          | cons a tl =>
            rw [hdl] at hd0 hsum'
            exact ⟨by simp at hsum'; omega, hd0.2⟩
        exact ⟨hsum', hdesc', fun x hx => hall x (hsub x hx)⟩
      apply length_eq_of_bij_nodup dropLast addLast (nodup_filter _ hnd) (nodup_oddEnum _ _ _)
      · exact hmem_drop
      · exact hmem_add
      · exact hdrop_add
      · intro ys _; simp [dropLast, addLast]
    · next hgt =>
      have hnil : L.filter pred = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro xs hxs
        have ⟨hmem, hp⟩ := List.mem_filter.mp hxs
        have ⟨hsum, _, _⟩ := (mem_oddEnum _ _ _ _).mp hmem
        have hcon : 2 * r + 1 ∈ xs := List.contains_iff_mem.mp hp
        have := mem_le_sumList hcon
        omega
      simp [hnil]
  have hL : p_o_ge (2 * r + 1) n = L.length := rfl
  omega

theorem p_o_rec (n : Nat) (hn : 1 ≤ n) : p_o n = p_o (n - 1) + p_o_ge 3 n := by
  have h := p_o_ge_rec 0 n
  simp only [Nat.mul_zero, Nat.zero_add, hn, ↓reduceIte] at h
  exact h

theorem p_o_mono {m n : Nat} (h : m ≤ n) : p_o m ≤ p_o n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have hrec := p_o_rec (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hrec
    simp only [Nat.succ_eq_add_one]
    omega

theorem p_o_ge_mono_min {a b n : Nat} (hab : a ≤ b) : p_o_ge b n ≤ p_o_ge a n := by
  apply length_le_of_inj_nodup id (nodup_oddEnum b n n)
  · intro xs hxs
    have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum b n n xs).mp hxs
    exact (mem_oddEnum a n n xs).mpr ⟨hsum, hdesc, fun x hx => ⟨Nat.le_trans hab (hall x hx).1, (hall x hx).2⟩⟩
  · intro _ _ _ _ h; exact h

theorem p_o_ge_le_p_o (k n : Nat) (hk : 1 ≤ k) : p_o_ge k n ≤ p_o n :=
  p_o_ge_mono_min hk

/-! ### 2. Distinct-Part Partition Enumerator `distinctEnum maxP n` -/

def IsDistinctPart (maxP n : Nat) (xs : List Nat) : Prop :=
  sumList xs = n ∧ StrictDesc maxP xs ∧ ∀ x ∈ xs, 1 ≤ x

def distinctEnum (maxP n : Nat) : List (List Nat) :=
  if n = 0 then [[]]
  else if maxP = 0 then []
  else
    (if maxP ≤ n then (distinctEnum (maxP - 1) (n - maxP)).map (maxP :: ·) else []) ++
    distinctEnum (maxP - 1) n
termination_by (n, maxP)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

theorem mem_distinctEnum (maxP n : Nat) (xs : List Nat) :
    xs ∈ distinctEnum maxP n ↔ IsDistinctPart maxP n xs := by
  induction maxP, n using distinctEnum.induct generalizing xs with
  | case1 maxP =>
    rw [distinctEnum]
    simp only [↓reduceIte, List.mem_singleton, IsDistinctPart]
    constructor
    · rintro rfl; exact ⟨rfl, trivial, fun _ h => by cases h⟩
    · rintro ⟨hsum, _, hpos⟩
      cases xs with
      | nil => rfl
      | cons a xs =>
        have := hpos a (List.mem_cons_self ..)
        simp at hsum; omega
  | case2 n hn =>
    rw [distinctEnum]
    simp only [hn, ↓reduceIte, List.not_mem_nil, false_iff, IsDistinctPart]
    rintro ⟨hsum, hdesc, hpos⟩
    cases xs with
    | nil => simp at hsum; exact hn hsum.symm
    | cons a xs =>
      have h1 : a ≤ 0 := hdesc.1
      have h2 : 1 ≤ a := hpos a (List.mem_cons_self ..)
      omega
  | case3 maxP n hn hmax ih_take ih_skip =>
    rw [distinctEnum]
    simp only [hn, hmax, ↓reduceIte, List.mem_append]
    constructor
    · intro h
      rcases h with h1 | h2
      · split at h1
        · next hle =>
          rcases List.mem_map.mp h1 with ⟨ys, hys, rfl⟩
          have ⟨hsum, hdesc, hpos⟩ := (ih_take hle ys).mp hys
          refine ⟨by simp [hsum]; omega,
            ⟨Nat.le_refl maxP, fun y hy => by have := strictDesc_le_bound hdesc y hy; omega,
             strictDesc_mono (by omega) hdesc⟩, ?_⟩
          intro x hx
          cases hx with
          | head => omega
          | tail _ h => exact hpos x h
        · cases h1
      · have ⟨hsum, hdesc, hpos⟩ := (ih_skip xs).mp h2
        exact ⟨hsum, strictDesc_mono (by omega) hdesc, hpos⟩
    · rintro ⟨hsum, hdesc, hpos⟩
      cases xs with
      | nil => simp at hsum; exact absurd hsum.symm hn
      | cons a xs =>
        by_cases ha : a = maxP
        · subst ha
          left
          have hle : a ≤ n := by simp at hsum; omega
          simp only [hle, ↓reduceIte, List.mem_map]
          refine ⟨xs, (ih_take hle xs).mpr ⟨by simp at hsum; omega, ?_,
            fun x hx => hpos x (List.mem_cons_of_mem a hx)⟩, rfl⟩
          cases xs with
          | nil => trivial
          | cons b tl =>
            have hlt : b < a := hdesc.2.1 b (List.mem_cons_self ..)
            exact ⟨by omega, hdesc.2.2.2.1, hdesc.2.2.2.2⟩
        · right
          apply (ih_skip (a :: xs)).mpr
          have h1 : a ≤ maxP := hdesc.1
          exact ⟨hsum, ⟨by omega, hdesc.2.1, hdesc.2.2⟩, hpos⟩

theorem nodup_distinctEnum (maxP n : Nat) : Nodup (distinctEnum maxP n) := by
  induction maxP, n using distinctEnum.induct with
  | case1 maxP => rw [distinctEnum]; simp [Nodup]
  | case2 n hn => rw [distinctEnum]; simp [hn, Nodup]
  | case3 maxP n hn hmax ih_take ih_skip =>
    rw [distinctEnum]
    simp only [hn, hmax, ↓reduceIte]
    apply nodup_append
    · split
      · next hle => exact nodup_map (fun _ _ _ _ h => (List.cons.inj h).2) (ih_take hle)
      · trivial
    · exact ih_skip
    · intro xs hx1 hx2
      split at hx1
      · next hle =>
        rcases List.mem_map.mp hx1 with ⟨ys, _, rfl⟩
        have hdesc := ((mem_distinctEnum (maxP - 1) n (maxP :: ys)).mp hx2).2.1
        have : maxP ≤ maxP - 1 := hdesc.1
        omega
      · cases hx1

/-- Number of partitions of `n` into distinct positive parts. -/
def d (n : Nat) : Nat := (distinctEnum n n).length

/-! ### 3. Distinct-Even-Part Enumerator `evenDistEnum minE maxE n` -/

def IsEvenDist (minE maxE n : Nat) (xs : List Nat) : Prop :=
  sumList xs = n ∧ StrictDesc maxE xs ∧ ∀ x ∈ xs, minE ≤ x ∧ x % 2 = 0

def evenDistEnum (minE maxE n : Nat) : List (List Nat) :=
  if n = 0 then [[]]
  else if maxE < minE then []
  else if maxE % 2 = 1 then evenDistEnum minE (maxE - 1) n
  else if maxE = 0 then []
  else
    (if maxE ≤ n then (evenDistEnum minE (maxE - 1) (n - maxE)).map (maxE :: ·) else []) ++
    evenDistEnum minE (maxE - 1) n
termination_by (n, maxE)
decreasing_by
  all_goals simp_wf
  · exact Prod.Lex.right _ (by omega)
  · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by omega)

theorem mem_evenDistEnum (minE maxE n : Nat) (xs : List Nat) (hmin : 2 ≤ minE) :
    xs ∈ evenDistEnum minE maxE n ↔ IsEvenDist minE maxE n xs := by
  induction maxE, n using evenDistEnum.induct minE generalizing xs with
  | case1 maxE =>
    rw [evenDistEnum]
    simp only [↓reduceIte, List.mem_singleton, IsEvenDist]
    constructor
    · rintro rfl; exact ⟨rfl, trivial, fun _ h => by cases h⟩
    · rintro ⟨hsum, _, hall⟩
      cases xs with
      | nil => rfl
      | cons a xs => have := (hall a (List.mem_cons_self ..)).1; simp at hsum; omega
  | case2 maxE n hn hlt =>
    rw [evenDistEnum]
    simp only [hn, hlt, ↓reduceIte, List.not_mem_nil, false_iff, IsEvenDist]
    rintro ⟨hsum, hdesc, hall⟩
    cases xs with
    | nil => simp at hsum; exact hn hsum.symm
    | cons a xs =>
      have h1 : a ≤ maxE := hdesc.1
      have h2 : minE ≤ a := (hall a (List.mem_cons_self ..)).1
      omega
  | case3 maxE n hn hge hodd ih =>
    rw [evenDistEnum]
    simp only [hn, hge, hodd, ↓reduceIte]
    rw [ih]
    unfold IsEvenDist
    constructor
    · rintro ⟨hsum, hdesc, hall⟩
      exact ⟨hsum, strictDesc_mono (by omega) hdesc, hall⟩
    · rintro ⟨hsum, hdesc, hall⟩
      refine ⟨hsum, ?_, hall⟩
      cases xs with
      | nil => trivial
      | cons a xs =>
        have h1 : a ≤ maxE := hdesc.1
        have h2 : a % 2 = 0 := (hall a (List.mem_cons_self ..)).2
        exact ⟨by omega, hdesc.2.1, hdesc.2.2⟩
  | case4 n hn hge hne =>
    omega
  | case5 maxE n hn hge heven hpos ih_take ih_skip =>
    rw [evenDistEnum]
    simp only [hn, hge, heven, hpos, ↓reduceIte, List.mem_append]
    constructor
    · intro h
      rcases h with h1 | h2
      · split at h1
        · next hle =>
          rcases List.mem_map.mp h1 with ⟨ys, hys, rfl⟩
          have ⟨hsum, hdesc, hall⟩ := (ih_take hle ys).mp hys
          refine ⟨by simp [hsum]; omega,
            ⟨Nat.le_refl maxE, fun y hy => by have := strictDesc_le_bound hdesc y hy; omega,
             strictDesc_mono (by omega) hdesc⟩, ?_⟩
          intro x hx
          cases hx with
          | head => exact ⟨by omega, by omega⟩
          | tail _ h => exact hall x h
        · cases h1
      · have ⟨hsum, hdesc, hall⟩ := (ih_skip xs).mp h2
        exact ⟨hsum, strictDesc_mono (by omega) hdesc, hall⟩
    · rintro ⟨hsum, hdesc, hall⟩
      cases xs with
      | nil => simp at hsum; exact absurd hsum.symm hn
      | cons a xs =>
        by_cases ha : a = maxE
        · subst ha
          left
          have hle : a ≤ n := by simp at hsum; omega
          simp only [hle, ↓reduceIte, List.mem_map]
          refine ⟨xs, (ih_take hle xs).mpr ⟨by simp at hsum; omega, ?_,
            fun x hx => hall x (List.mem_cons_of_mem a hx)⟩, rfl⟩
          cases xs with
          | nil => trivial
          | cons b tl =>
            have hlt : b < a := hdesc.2.1 b (List.mem_cons_self ..)
            exact ⟨by omega, hdesc.2.2.2.1, hdesc.2.2.2.2⟩
        · right
          apply (ih_skip (a :: xs)).mpr
          have h1 : a ≤ maxE := hdesc.1
          exact ⟨hsum, ⟨by omega, hdesc.2.1, hdesc.2.2⟩, hall⟩

theorem nodup_evenDistEnum (minE maxE n : Nat) (hmin : 2 ≤ minE) :
    Nodup (evenDistEnum minE maxE n) := by
  induction maxE, n using evenDistEnum.induct minE with
  | case1 maxE => rw [evenDistEnum]; simp [Nodup]
  | case2 maxE n hn hlt => rw [evenDistEnum]; simp [hn, hlt, Nodup]
  | case3 maxE n hn hge hodd ih =>
    rw [evenDistEnum]; simp only [hn, hge, hodd, ↓reduceIte]; exact ih
  | case4 n hn hge hne => omega
  | case5 maxE n hn hge heven hpos ih_take ih_skip =>
    rw [evenDistEnum]; simp only [hn, hge, heven, hpos, ↓reduceIte]
    apply nodup_append
    · split
      · next hle => exact nodup_map (fun _ _ _ _ h => (List.cons.inj h).2) (ih_take hle)
      · trivial
    · exact ih_skip
    · intro xs hx1 hx2
      split at hx1
      · next hle =>
        rcases List.mem_map.mp hx1 with ⟨ys, _, rfl⟩
        have hdesc := ((mem_evenDistEnum minE (maxE - 1) n (maxE :: ys) hmin).mp hx2).2.1
        have : maxE ≤ maxE - 1 := hdesc.1
        omega
      · cases hx1

/-! ### 4. Parity-Separated Partition Families `P_{ou}^{ed,(BW)}(n)` and `P_{ed}^{ou,(BW)}(n)` -/

/-- Specification of `(evs, odds) ∈ P_{ou}^{ed,(BW)}(n)`:
    unrestricted odd parts below distinct even parts, Convention (BW) (single-parity allowed). -/
def IsPouEdBW (n : Nat) (p : List Nat × List Nat) : Prop :=
  let (evs, odds) := p
  sumList evs + sumList odds = n ∧
  StrictDesc n evs ∧ (∀ e ∈ evs, 2 ≤ e ∧ e % 2 = 0) ∧
  WeakDesc n odds ∧ (∀ o ∈ odds, 1 ≤ o ∧ o % 2 = 1) ∧
  (∀ e ∈ evs, ∀ o ∈ odds, o < e)

/-- Specification of `(odds, evs) ∈ P_{ed}^{ou,(BW)}(n)`:
    distinct even parts below unrestricted odd parts, Convention (BW) (single-parity allowed). -/
def IsPedOuBW (n : Nat) (p : List Nat × List Nat) : Prop :=
  let (odds, evs) := p
  sumList odds + sumList evs = n ∧
  WeakDesc n odds ∧ (∀ o ∈ odds, 1 ≤ o ∧ o % 2 = 1) ∧
  StrictDesc n evs ∧ (∀ e ∈ evs, 2 ≤ e ∧ e % 2 = 0) ∧
  (∀ o ∈ odds, ∀ e ∈ evs, e < o)

/-- Constructive enumerator of `P_{ou}^{ed,(BW)}(n)`. -/
def pouEdBWEnum (n : Nat) : List (List Nat × List Nat) :=
  (List.range (n + 1)).flatMap fun s =>
    (evenDistEnum 2 n s).flatMap fun evs =>
      let maxO := match evs.getLast? with | none => n - s | some e => min (e - 1) (n - s)
      (oddEnum 1 maxO (n - s)).map fun odds => (evs, odds)

/-- Constructive enumerator of `P_{ed}^{ou,(BW)}(n)`. -/
def pedOuBWEnum (n : Nat) : List (List Nat × List Nat) :=
  (List.range (n + 1)).flatMap fun s =>
    (evenDistEnum 2 n s).flatMap fun evs =>
      let minO := match evs with | [] => 1 | e :: _ => e + 1
      (oddEnum minO (n - s) (n - s)).map fun odds => (odds, evs)

/-- Counting function `p_{ou}^{ed,(BW)}(n)`. -/
def p_ou_ed_BW (n : Nat) : Nat := (pouEdBWEnum n).length

/-- Counting function `p_{ed}^{ou,(BW)}(n)`. -/
def p_ed_ou_BW (n : Nat) : Nat := (pedOuBWEnum n).length

theorem mem_pouEdBWEnum (n : Nat) (p : List Nat × List Nat) :
    p ∈ pouEdBWEnum n ↔ IsPouEdBW n p := by
  rcases p with ⟨evs0, odds0⟩
  simp only [pouEdBWEnum, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, IsPouEdBW]
  constructor
  · rintro ⟨s, hs, evs, hevs, odds, hodds, rfl, rfl⟩
    have ⟨hse, hde, hale⟩ := (mem_evenDistEnum 2 n s evs (by omega)).mp hevs
    have ⟨hso, hdo, halo⟩ := (mem_oddEnum _ _ _ _).mp hodds
    have hsum : sumList evs + sumList odds = n := by omega
    refine ⟨hsum, hde, hale, ?_, halo, ?_⟩
    · refine weakDesc_mono ?_ hdo
      cases hgl : evs.getLast? <;> simp <;> omega
    · intro e he o ho
      cases hgl : evs.getLast? with
      | none =>
        have hnil : evs = [] := List.getLast?_eq_none_iff.mp hgl
        subst hnil; cases he
      | some el =>
        simp only [hgl] at hdo
        have ho_le : o ≤ el - 1 := Nat.le_trans (weakDesc_le_bound hdo o ho) (Nat.min_le_left ..)
        have hel_le : ∀ (b : Nat) (zs : List Nat), StrictDesc b zs → zs.getLast? = some el →
            ∀ x ∈ zs, el ≤ x := by
          intro b zs hsd hgl' x hx
          induction zs generalizing b x with
          | nil => simp at hgl'
          | cons a tl ih =>
            cases tl with
            | nil =>
              simp at hgl' hx; subst hgl'; subst hx; exact Nat.le_refl _
            | cons c tl' =>
              have hgl'' : (c :: tl').getLast? = some el := by simpa using hgl'
              have hel_c : el ≤ c := ih a hsd.2.2 hgl'' c (List.mem_cons_self ..)
              cases hx with
              | head => have := hsd.2.1 c (List.mem_cons_self ..); omega
              | tail _ h => exact ih a hsd.2.2 hgl'' x h
        have h1 := hel_le n evs hde hgl e he
        have h2 := (hale el (List.mem_of_getLast? hgl)).1
        omega
  · rintro ⟨hsum, hde, hale, hdo, halo, hsep⟩
    refine ⟨sumList evs0, by omega, evs0, (mem_evenDistEnum 2 n (sumList evs0) evs0 (by omega)).mpr ⟨rfl, hde, hale⟩,
      odds0, ?_, rfl, rfl⟩
    apply (mem_oddEnum _ _ _ _).mpr
    refine ⟨by omega, ?_, halo⟩
    cases odds0 with
    | nil => trivial
    | cons o tl =>
      refine ⟨?_, hdo.2⟩
      have ho_sum : o ≤ n - sumList evs0 := by simp at hsum; omega
      cases hgl : evs0.getLast? with
      | none => exact ho_sum
      | some el =>
        have hel_mem : el ∈ evs0 := List.mem_of_getLast? hgl
        have hlt : o < el := hsep el hel_mem o (List.mem_cons_self ..)
        exact Nat.le_min.mpr ⟨by omega, ho_sum⟩

theorem nodup_pouEdBWEnum (n : Nat) : Nodup (pouEdBWEnum n) := by
  unfold pouEdBWEnum
  have hnd_range : ∀ k, Nodup (List.range k) := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [List.range_succ]
      apply nodup_append ih (by simp [Nodup])
      intro a ha hb
      simp at hb; subst hb
      have := List.mem_range.mp ha; omega
  apply nodup_flatMap (hnd_range (n + 1))
  · intro s _
    apply nodup_flatMap (nodup_evenDistEnum 2 n s (by omega))
    · intro evs _
      exact nodup_map (fun _ _ _ _ h => (Prod.mk.inj h).2) (nodup_oddEnum _ _ _)
    · intro e1 _ e2 _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).1.symm
  · intro s1 _ s2 _ hne p hp1 hp2
    rcases List.mem_flatMap.mp hp1 with ⟨e1, he1, hp1'⟩
    rcases List.mem_map.mp hp1' with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hp2 with ⟨e2, he2, hp2'⟩
    rcases List.mem_map.mp hp2' with ⟨_, _, h2⟩
    have heq : e2 = e1 := (Prod.mk.inj h2).1
    subst heq
    have h1 := ((mem_evenDistEnum 2 n s1 e2 (by omega)).mp he1).1
    have h2' := ((mem_evenDistEnum 2 n s2 e2 (by omega)).mp he2).1
    omega

theorem mem_pedOuBWEnum (n : Nat) (p : List Nat × List Nat) :
    p ∈ pedOuBWEnum n ↔ IsPedOuBW n p := by
  rcases p with ⟨odds0, evs0⟩
  simp only [pedOuBWEnum, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq, IsPedOuBW]
  constructor
  · rintro ⟨s, hs, evs, hevs, odds, hodds, rfl, rfl⟩
    have ⟨hse, hde, hale⟩ := (mem_evenDistEnum 2 n s evs (by omega)).mp hevs
    have ⟨hso, hdo, halo⟩ := (mem_oddEnum _ _ _ _).mp hodds
    have hsum : sumList odds + sumList evs = n := by omega
    refine ⟨hsum, weakDesc_mono (by omega) hdo, ?_, hde, hale, ?_⟩
    · intro o ho
      have ⟨h1, h2⟩ := halo o ho
      cases evs with
      | nil => exact ⟨h1, h2⟩
      | cons e tl => simp at h1; exact ⟨by omega, h2⟩
    · intro o ho e he
      cases evs with
      | nil => cases he
      | cons e0 tl =>
        have h1 := (halo o ho).1
        simp at h1
        have he_le : e ≤ e0 := by
          cases he with
          | head => exact Nat.le_refl _
          | tail _ h => exact Nat.le_of_lt (hde.2.1 e h)
        omega
  · rintro ⟨hsum, hdo, halo, hde, hale, hsep⟩
    refine ⟨sumList evs0, by omega, evs0, (mem_evenDistEnum 2 n (sumList evs0) evs0 (by omega)).mpr ⟨rfl, hde, hale⟩,
      odds0, ?_, rfl, rfl⟩
    apply (mem_oddEnum _ _ _ _).mpr
    refine ⟨by omega, ?_, ?_⟩
    · cases odds0 with
      | nil => trivial
      | cons o tl => exact ⟨by simp at hsum; omega, hdo.2⟩
    · intro o ho
      cases evs0 with
      | nil => exact halo o ho
      | cons e0 tl =>
        have hlt := hsep o ho e0 (List.mem_cons_self ..)
        dsimp only
        exact ⟨by omega, (halo o ho).2⟩

theorem nodup_pedOuBWEnum (n : Nat) : Nodup (pedOuBWEnum n) := by
  unfold pedOuBWEnum
  have hnd_range : ∀ k, Nodup (List.range k) := by
    intro k
    induction k with
    | zero => trivial
    | succ k ih =>
      rw [List.range_succ]
      apply nodup_append ih (by simp [Nodup])
      intro a ha hb
      simp at hb; subst hb
      have := List.mem_range.mp ha; omega
  apply nodup_flatMap (hnd_range (n + 1))
  · intro s _
    apply nodup_flatMap (nodup_evenDistEnum 2 n s (by omega))
    · intro evs _
      exact nodup_map (fun _ _ _ _ h => (Prod.mk.inj h).1) (nodup_oddEnum _ _ _)
    · intro e1 _ e2 _ hne p hp1 hp2
      rcases List.mem_map.mp hp1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hp2 with ⟨_, _, h2⟩
      exact hne (Prod.mk.inj h2).2.symm
  · intro s1 _ s2 _ hne p hp1 hp2
    rcases List.mem_flatMap.mp hp1 with ⟨e1, he1, hp1'⟩
    rcases List.mem_map.mp hp1' with ⟨_, _, rfl⟩
    rcases List.mem_flatMap.mp hp2 with ⟨e2, he2, hp2'⟩
    rcases List.mem_map.mp hp2' with ⟨_, _, h2⟩
    have heq : e2 = e1 := (Prod.mk.inj h2).2
    subst heq
    have h1 := ((mem_evenDistEnum 2 n s1 e2 (by omega)).mp he1).1
    have h2' := ((mem_evenDistEnum 2 n s2 e2 (by omega)).mp he2).1
    omega

end AlanaziParityPartitions
