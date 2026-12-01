import AlanaziParityPartitions.Defs

/-!
# Alanazi–Kalita–Mahanta–Saikia (arXiv:2611.38934v1) Conjecture 10.3, Part 2
## Glaisher Bijection, `P_{ou}^{ed,(BW)}` Lower Bound, and Disjoint Shifted Glaisher Injections

This module proves:
1. Classical Glaisher bijection `d n = p_o n` with explicit `glaisher` / `glaisherInv`
   preserving the minimum-part lower bound `∀ x ∈ glaisher O, minP ≤ x`.
2. Pairwise-disjoint odd-ramp injections into `P_{ou}^{ed,(BW)}(n)` indexed by `t = |evs|`,
   yielding the exact lower bounds `p_ou_ed_BW_lower_42` (`t = 0..6`) and
   `p_ou_ed_BW_lower_72` (`t = 0..8`).
3. Two disjoint shifted Glaisher injections `psi1` (`e₁ ≥ 8`) and `psi2` (`e₁ ≥ 12`)
   from `P_{ed}^{ou,(BW)}(n)` into `D(n - 4)`, yielding the 39-term remainder `R n`
   and the exact reductions `main_reduction_42` and `main_reduction_72`.
-/

namespace AlanaziParityPartitions

/-! ### 1. Descending Insertion Sort and Uniqueness of Sorted Lists -/

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | a :: xs => if a ≤ x then x :: a :: xs else a :: insertDesc x xs

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

theorem sumList_insertDesc (x : Nat) (xs : List Nat) :
    sumList (insertDesc x xs) = x + sumList xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons a xs ih =>
    simp only [insertDesc]
    split
    · simp
    · simp [ih]; omega

theorem sumList_sortDesc (xs : List Nat) : sumList (sortDesc xs) = sumList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sortDesc, sumList_insertDesc, ih]

theorem mem_insertDesc (x y : Nat) (xs : List Nat) :
    y ∈ insertDesc x xs ↔ y = x ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertDesc]
  | cons a xs ih =>
    simp only [insertDesc]
    split
    · simp
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | h | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem mem_sortDesc (y : Nat) (xs : List Nat) : y ∈ sortDesc xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortDesc]
  | cons x xs ih => simp [sortDesc, mem_insertDesc, ih]

theorem count_insertDesc (x y : Nat) (xs : List Nat) :
    (insertDesc x xs).count y = (if x == y then 1 else 0) + xs.count y := by
  induction xs with
  | nil =>
    simp only [insertDesc, List.count_cons, List.count_nil, Nat.zero_add]
    cases (x == y) <;> simp
  | cons a xs ih =>
    simp only [insertDesc]
    split
    · simp only [List.count_cons]
      cases x == y <;> cases a == y <;> simp <;> omega
    · simp only [List.count_cons, ih]
      cases x == y <;> cases a == y <;> simp <;> omega

theorem count_sortDesc (y : Nat) (xs : List Nat) : (sortDesc xs).count y = xs.count y := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [sortDesc, count_insertDesc, ih, List.count_cons]
    cases x == y <;> simp <;> omega

theorem weakDesc_insertDesc {b x : Nat} {xs : List Nat}
    (hx : x ≤ b) (hxs : WeakDesc b xs) : WeakDesc b (insertDesc x xs) := by
  induction xs generalizing b with
  | nil => exact ⟨hx, trivial⟩
  | cons a xs ih =>
    simp only [insertDesc]
    split
    · next hle => exact ⟨hx, hle, hxs.2⟩
    · next hgt => exact ⟨hxs.1, ih (by omega) hxs.2⟩

theorem weakDesc_sortDesc {b : Nat} {xs : List Nat} (h : ∀ x ∈ xs, x ≤ b) :
    WeakDesc b (sortDesc xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    exact weakDesc_insertDesc (h x (List.mem_cons_self ..))
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

theorem strictDesc_insertDesc {b x : Nat} {xs : List Nat}
    (hx : x ≤ b) (hnot : x ∉ xs) (hxs : StrictDesc b xs) :
    StrictDesc b (insertDesc x xs) := by
  induction xs generalizing b with
  | nil => exact ⟨hx, (fun _ h => by cases h), trivial⟩
  | cons a xs ih =>
    simp only [insertDesc]
    have hxa : x ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hnot' : x ∉ xs := fun h => hnot (List.mem_cons_of_mem a h)
    split
    · next hle =>
      have hlt : a < x := by omega
      refine ⟨hx, ?_, ⟨Nat.le_of_lt hlt, hxs.2.1, hxs.2.2⟩⟩
      intro y hy
      cases hy with
      | head => exact hlt
      | tail _ h => exact Nat.lt_trans (hxs.2.1 y h) hlt
    · next hgt =>
      have hlt : x < a := by omega
      refine ⟨hxs.1, ?_, ih (by omega) hnot' hxs.2.2⟩
      intro y hy
      rcases (mem_insertDesc x y xs).mp hy with rfl | h
      · exact hlt
      · exact hxs.2.1 y h

theorem strictDesc_sortDesc {b : Nat} {xs : List Nat}
    (hnd : Nodup xs) (h : ∀ x ∈ xs, x ≤ b) : StrictDesc b (sortDesc xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    apply strictDesc_insertDesc (h x (List.mem_cons_self ..))
    · intro hm; exact hnd.1 ((mem_sortDesc x xs).mp hm)
    · exact ih hnd.2 (fun y hy => h y (List.mem_cons_of_mem x hy))

theorem strictDesc_eq_of_mem_iff {b₁ b₂ : Nat} {xs ys : List Nat}
    (hx : StrictDesc b₁ xs) (hy : StrictDesc b₂ ys)
    (hmem : ∀ a, a ∈ xs ↔ a ∈ ys) : xs = ys := by
  induction xs generalizing b₁ b₂ ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have := (hmem y).mpr (List.mem_cons_self ..)
      cases this
  | cons x xs ih =>
    cases ys with
    | nil =>
      have := (hmem x).mp (List.mem_cons_self ..)
      cases this
    | cons y ys =>
      have hxy : x = y := by
        have h1 : x ∈ y :: ys := (hmem x).mp (List.mem_cons_self ..)
        have h2 : y ∈ x :: xs := (hmem y).mpr (List.mem_cons_self ..)
        cases h1 with
        | head => rfl
        | tail _ h1' =>
          cases h2 with
          | head => rfl
          | tail _ h2' =>
            have := hy.2.1 x h1'
            have := hx.2.1 y h2'
            omega
      subst hxy
      congr 1
      apply ih hx.2.2 hy.2.2
      intro a
      constructor
      · intro ha
        have hlt : a < x := hx.2.1 a ha
        have h1 : a ∈ x :: ys := (hmem a).mp (List.mem_cons_of_mem x ha)
        cases h1 with
        | head => omega
        | tail _ h => exact h
      · intro ha
        have hlt : a < x := hy.2.1 a ha
        have h1 : a ∈ x :: xs := (hmem a).mpr (List.mem_cons_of_mem x ha)
        cases h1 with
        | head => omega
        | tail _ h => exact h

theorem weakDesc_eq_of_count_eq {b₁ b₂ : Nat} {xs ys : List Nat}
    (hx : WeakDesc b₁ xs) (hy : WeakDesc b₂ ys)
    (hcnt : ∀ a, xs.count a = ys.count a) : xs = ys := by
  induction xs generalizing b₁ b₂ ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have := hcnt y
      simp at this
  | cons x xs ih =>
    cases ys with
    | nil =>
      have := hcnt x
      simp at this
    | cons y ys =>
      have hxy : x = y := by
        have hx_mem : x ∈ y :: ys := List.count_pos_iff.mp (by rw [← hcnt x]; simp)
        have hy_mem : y ∈ x :: xs := List.count_pos_iff.mp (by rw [hcnt y]; simp)
        have hx_le : x ≤ y := by
          cases hx_mem with
          | head => exact Nat.le_refl _
          | tail _ h => exact weakDesc_le_bound hy.2 x h
        have hy_le : y ≤ x := by
          cases hy_mem with
          | head => exact Nat.le_refl _
          | tail _ h => exact weakDesc_le_bound hx.2 y h
        omega
      subst hxy
      congr 1
      apply ih hx.2 hy.2
      intro a
      have := hcnt a
      simp only [List.count_cons] at this
      cases x == a <;> simp at this <;> omega

/-! ### 2. Glaisher Bijection `d n = p_o n` -/

def oddPart (x : Nat) : Nat :=
  if x = 0 then 0
  else if x % 2 = 1 then x
  else oddPart (x / 2)
termination_by x
decreasing_by omega

def twoExp (x : Nat) : Nat :=
  if x = 0 then 0
  else if x % 2 = 1 then 0
  else 1 + twoExp (x / 2)
termination_by x
decreasing_by omega

theorem oddPart_odd {x : Nat} (hx : 1 ≤ x) : oddPart x % 2 = 1 := by
  induction x using oddPart.induct with
  | case1 => omega
  | case2 x _ hodd => rw [oddPart]; simp [show x ≠ 0 by omega, hodd]
  | case3 x hne heven ih =>
    rw [oddPart]
    simp only [hne, heven, ↓reduceIte]
    exact ih (by omega)

theorem oddPart_pos {x : Nat} (hx : 1 ≤ x) : 1 ≤ oddPart x := by
  have := oddPart_odd hx; omega

theorem twoExp_mul_oddPart {x : Nat} (hx : 1 ≤ x) : 2 ^ twoExp x * oddPart x = x := by
  induction x using oddPart.induct with
  | case1 => omega
  | case2 x hne hodd =>
    rw [oddPart, twoExp]
    simp [hne, hodd]
  | case3 x hne heven ih =>
    rw [oddPart, twoExp]
    simp only [hne, heven, ↓reduceIte]
    have hrec := ih (by omega)
    rw [Nat.add_comm 1 _, Nat.pow_succ, Nat.mul_comm (2 ^ twoExp (x / 2)) 2, Nat.mul_assoc, hrec]
    omega

theorem oddPart_two_pow_mul (k m : Nat) (hm : m % 2 = 1) :
    oddPart (2 ^ k * m) = m ∧ twoExp (2 ^ k * m) = k := by
  induction k with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, oddPart, twoExp]
    have hne : m ≠ 0 := by omega
    simp [hne, hm]
  | succ k ih =>
    have hval : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
    have hpos : 1 ≤ 2 ^ k * m := by
      have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    rw [hval, oddPart, twoExp]
    have hne : 2 * (2 ^ k * m) ≠ 0 := by omega
    have hev : (2 * (2 ^ k * m)) % 2 ≠ 1 := by omega
    have hdiv : (2 * (2 ^ k * m)) / 2 = 2 ^ k * m := by omega
    simp only [hne, hev, ↓reduceIte, hdiv, ih.1, ih.2]
    exact ⟨trivial, by omega⟩

/-- Binary expansion of `c` scaled by `m`: `[2^k * m | bit k of c = 1]`. -/
def binParts (m c : Nat) : List Nat :=
  if c = 0 then []
  else (if c % 2 = 1 then [m] else []) ++ binParts (2 * m) (c / 2)
termination_by c
decreasing_by omega

theorem sumList_binParts (m c : Nat) : sumList (binParts m c) = m * c := by
  induction m, c using binParts.induct with
  | case1 m => rw [binParts]; simp
  | case2 m c hc ih =>
    rw [binParts]
    simp only [hc, ↓reduceIte, sumList_append, ih]
    have hmul : 2 * m * (c / 2) = m * (2 * (c / 2)) := by ac_rfl
    have hdm : 2 * (c / 2) + c % 2 = c := Nat.div_add_mod c 2
    split
    · next h =>
      simp only [sumList_cons, sumList_nil, Nat.add_zero, hmul]
      have : m + m * (2 * (c / 2)) = m * (2 * (c / 2) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      rw [this]; rw [h] at hdm; rw [hdm]
    · next h =>
      simp only [sumList_nil, Nat.zero_add, hmul]
      have hc0 : c % 2 = 0 := by omega
      rw [hc0, Nat.add_zero] at hdm; rw [hdm]

theorem mem_binParts_iff {m : Nat} (hm : 1 ≤ m) (c x : Nat) :
    x ∈ binParts m c ↔ ∃ k, x = 2 ^ k * m ∧ (c / 2 ^ k) % 2 = 1 := by
  induction m, c using binParts.induct with
  | case1 m =>
    rw [binParts]; simp
  | case2 m c hc ih =>
    rw [binParts]
    simp only [hc, ↓reduceIte, List.mem_append]
    rw [ih (by omega)]
    constructor
    · intro h
      rcases h with h1 | ⟨k, hxk, hbit⟩
      · split at h1
        · next hodd =>
          simp only [List.mem_singleton] at h1
          exact ⟨0, by simpa using h1, by simpa using hodd⟩
        · cases h1
      · refine ⟨k + 1, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_assoc]; exact hxk
        · rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]; exact hbit
    · rintro ⟨k, hxk, hbit⟩
      cases k with
      | zero =>
        left
        simp only [Nat.pow_zero, Nat.one_mul, Nat.div_one] at hxk hbit
        simp [hbit, hxk]
      | succ k =>
        right
        refine ⟨k, ?_, ?_⟩
        · rw [Nat.pow_succ, Nat.mul_assoc] at hxk; exact hxk
        · rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul] at hbit; exact hbit

theorem nodup_binParts {m : Nat} (hm : 1 ≤ m) (c : Nat) : Nodup (binParts m c) := by
  induction m, c using binParts.induct with
  | case1 m => rw [binParts]; simp [Nodup]
  | case2 m c hc ih =>
    rw [binParts]
    simp only [hc, ↓reduceIte]
    apply nodup_append
    · split <;> simp [Nodup]
    · exact ih (by omega)
    · intro a ha hb
      split at ha
      · simp only [List.mem_singleton] at ha
        rw [ha] at hb
        rcases (mem_binParts_iff (by omega) (c / 2) m).mp hb with ⟨k, hkm, _⟩
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        have : 2 * m ≤ 2 ^ k * (2 * m) := Nat.le_mul_of_pos_left _ (by omega)
        omega
      · cases ha

/-- Helper: distinct odd parts occurring in `O` (sorted ascending, `Nodup`). -/
def uniqueOdds (O : List Nat) : List Nat :=
  (List.range (sumList O + 1)).filter (fun m => m % 2 == 1 && O.contains m)

theorem nodup_range (k : Nat) : Nodup (List.range k) := by
  induction k with
  | zero => trivial
  | succ k ih =>
    rw [List.range_succ]
    apply nodup_append ih (by simp [Nodup])
    intro a ha hb
    simp at hb; subst hb
    have := List.mem_range.mp ha; omega

theorem nodup_uniqueOdds (O : List Nat) : Nodup (uniqueOdds O) :=
  nodup_filter _ (nodup_range _)

theorem mem_uniqueOdds (O : List Nat) (m : Nat) :
    m ∈ uniqueOdds O ↔ m % 2 = 1 ∧ m ∈ O := by
  simp only [uniqueOdds, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    List.contains_iff_mem]
  constructor
  · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_le (mem_le_sumList h2), h1, h2⟩

/-- Glaisher map `P_o(n) → D(n)`. -/
def glaisher (O : List Nat) : List Nat :=
  sortDesc ((uniqueOdds O).flatMap fun m => binParts m (O.count m))

/-- Inverse Glaisher map `D(n) → P_o(n)`. -/
def glaisherInv (D : List Nat) : List Nat :=
  sortDesc (D.flatMap fun x => List.replicate (2 ^ twoExp x) (oddPart x))

theorem sumList_flatMap (f : α → List Nat) (xs : List α) :
    sumList (xs.flatMap f) = sumList (xs.map (fun x => sumList (f x))) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, sumList_append, ih]

theorem sumList_replicate (k a : Nat) : sumList (List.replicate k a) = k * a := by
  induction k with
  | zero => simp
  | succ k ih => simp [List.replicate_succ, ih, Nat.succ_mul]; omega

theorem sumList_eq_sum_uniqueOdds {O : List Nat} (hodd : ∀ x ∈ O, x % 2 = 1) :
    sumList ((uniqueOdds O).map (fun m => m * O.count m)) = sumList O := by
  have haux : ∀ (U : List Nat) (L : List Nat), Nodup U → (∀ x ∈ L, x ∈ U) →
      sumList (U.map (fun m => m * L.count m)) = sumList L := by
    intro U L hnd hsub
    induction U generalizing L with
    | nil =>
      cases L with
      | nil => rfl
      | cons a tl => cases hsub a (List.mem_cons_self ..)
    | cons u U ih =>
      simp only [List.map_cons, sumList_cons]
      let L' := L.filter (fun x => x != u)
      have hcnt_u : ∀ m ∈ U, L'.count m = L.count m := by
        intro m hm
        have hmu : m ≠ u := fun h => hnd.1 (h ▸ hm)
        clear ih hsub
        induction L with
        | nil => rfl
        | cons a tl ihl =>
          simp only [L', List.filter_cons, List.count_cons]
          by_cases hau : a = u
          · subst hau
            have h2 : (a == m) = false := beq_false_of_ne (Ne.symm hmu)
            simp [h2, ihl]
          · have h1 : (a != u) = true := bne_iff_ne.mpr hau
            simp [h1, List.count_cons, ihl]
      have hsum_split : u * L.count u + sumList L' = sumList L := by
        clear ih hsub hcnt_u
        induction L with
        | nil => simp [L']
        | cons a tl ihl =>
          simp only [L', List.filter_cons, List.count_cons, sumList_cons]
          by_cases hau : a = u
          · subst hau
            simp [Nat.mul_add]; omega
          · have h1 : (a != u) = true := bne_iff_ne.mpr hau
            have h2 : (a == u) = false := beq_false_of_ne hau
            simp [h1, h2, sumList_cons]; omega
      have hsub' : ∀ x ∈ L', x ∈ U := by
        intro x hx
        have ⟨hxm, hne⟩ := List.mem_filter.mp hx
        have hxu : x ≠ u := bne_iff_ne.mp hne
        cases hsub x hxm with
        | head => exact absurd rfl hxu
        | tail _ h => exact h
      have hmap_eq : U.map (fun m => m * L.count m) = U.map (fun m => m * L'.count m) := by
        apply List.map_congr_left
        intro m hm
        rw [hcnt_u m hm]
      rw [hmap_eq, ih L' hnd.2 hsub']
      exact hsum_split
  exact haux (uniqueOdds O) O (nodup_uniqueOdds O)
    (fun x hx => (mem_uniqueOdds O x).mpr ⟨hodd x hx, hx⟩)

theorem sumList_glaisher {O : List Nat} (hodd : ∀ x ∈ O, x % 2 = 1) :
    sumList (glaisher O) = sumList O := by
  unfold glaisher
  rw [sumList_sortDesc, sumList_flatMap]
  have h1 : (uniqueOdds O).map (fun m => sumList (binParts m (O.count m))) =
      (uniqueOdds O).map (fun m => m * O.count m) := by
    apply List.map_congr_left
    intro m _; exact sumList_binParts m (O.count m)
  rw [h1]
  exact sumList_eq_sum_uniqueOdds hodd

theorem mem_glaisher_iff {O : List Nat} (x : Nat) :
    x ∈ glaisher O ↔ ∃ m k, m % 2 = 1 ∧ m ∈ O ∧ x = 2 ^ k * m ∧ (O.count m / 2 ^ k) % 2 = 1 := by
  unfold glaisher
  rw [mem_sortDesc, List.mem_flatMap]
  constructor
  · rintro ⟨m, hm, hx⟩
    have ⟨hmod, hmem⟩ := (mem_uniqueOdds O m).mp hm
    rcases (mem_binParts_iff (by omega) (O.count m) x).mp hx with ⟨k, hxk, hbit⟩
    exact ⟨m, k, hmod, hmem, hxk, hbit⟩
  · rintro ⟨m, k, hmod, hmem, hxk, hbit⟩
    exact ⟨m, (mem_uniqueOdds O m).mpr ⟨hmod, hmem⟩,
      (mem_binParts_iff (by omega) (O.count m) x).mpr ⟨k, hxk, hbit⟩⟩

theorem glaisher_mem_distinctEnum {minP n : Nat} {O : List Nat}
    (hO : O ∈ oddEnum minP n n) :
    glaisher O ∈ distinctEnum n n ∧ ∀ x ∈ glaisher O, minP ≤ x := by
  have ⟨hsum, _, hall⟩ := (mem_oddEnum minP n n O).mp hO
  have hodd : ∀ x ∈ O, x % 2 = 1 := fun x hx => (hall x hx).2
  have hsumG : sumList (glaisher O) = n := by rw [sumList_glaisher hodd, hsum]
  have hnd : Nodup ((uniqueOdds O).flatMap fun m => binParts m (O.count m)) := by
    apply nodup_flatMap (nodup_uniqueOdds O)
    · intro m hm
      have hmod := ((mem_uniqueOdds O m).mp hm).1
      exact nodup_binParts (by omega) (O.count m)
    · intro m₁ hm₁ m₂ hm₂ hne y hy₁ hy₂
      have hm1 := ((mem_uniqueOdds O m₁).mp hm₁).1
      have hm2 := ((mem_uniqueOdds O m₂).mp hm₂).1
      rcases (mem_binParts_iff (by omega) (O.count m₁) y).mp hy₁ with ⟨k₁, rfl, _⟩
      rcases (mem_binParts_iff (by omega) (O.count m₂) _).mp hy₂ with ⟨k₂, heq, _⟩
      have h1 := (oddPart_two_pow_mul k₁ m₁ hm1).1
      have h2 := (oddPart_two_pow_mul k₂ m₂ hm2).1
      rw [heq] at h1
      exact hne (h1.symm.trans h2)
  refine ⟨(mem_distinctEnum n n (glaisher O)).mpr ⟨hsumG, ?_, ?_⟩, ?_⟩
  · apply strictDesc_sortDesc hnd
    intro x hx
    have hxG : x ∈ glaisher O := (mem_sortDesc x _).mpr hx
    have := mem_le_sumList hxG
    omega
  · intro x hx
    rcases (mem_glaisher_iff x).mp hx with ⟨m, k, hmod, _, rfl, _⟩
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    exact Nat.mul_pos (by omega) (by omega)
  · intro x hx
    rcases (mem_glaisher_iff x).mp hx with ⟨m, k, _, hmem, rfl, _⟩
    have hmin : minP ≤ m := (hall m hmem).1
    have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    have : m ≤ 2 ^ k * m := Nat.le_mul_of_pos_left m hpow
    omega

theorem count_flatMap (f : α → List Nat) (xs : List α) (y : Nat) :
    (xs.flatMap f).count y = sumList (xs.map (fun x => (f x).count y)) := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, List.count_append, ih]

theorem count_replicate (k a y : Nat) :
    (List.replicate k a).count y = if a == y then k else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.replicate_succ, List.count_cons, ih]
    cases h : (a == y) <;> simp <;> omega

theorem sumList_two_pow_binParts {m : Nat} (hm : m % 2 = 1) (c : Nat) :
    sumList ((binParts m c).map (fun x => 2 ^ twoExp x)) = c := by
  have h1 : ∀ x ∈ binParts m c, m * 2 ^ twoExp x = x := by
    intro x hx
    rcases (mem_binParts_iff (by omega) c x).mp hx with ⟨k, rfl, _⟩
    rw [(oddPart_two_pow_mul k m hm).2, Nat.mul_comm]
  have h2 : m * sumList ((binParts m c).map (fun x => 2 ^ twoExp x)) = sumList (binParts m c) := by
    have haux : ∀ (L : List Nat), (∀ x ∈ L, m * 2 ^ twoExp x = x) →
        m * sumList (L.map (fun x => 2 ^ twoExp x)) = sumList L := by
      intro L hL
      induction L with
      | nil => simp
      | cons a tl ih =>
        simp only [List.map_cons, sumList_cons, Nat.mul_add]
        rw [hL a (List.mem_cons_self ..), ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
    exact haux (binParts m c) h1
  rw [sumList_binParts] at h2
  have hm_pos : 0 < m := by omega
  exact Nat.eq_of_mul_eq_mul_left hm_pos h2

theorem count_glaisherInv (D : List Nat) (y : Nat) :
    (glaisherInv D).count y =
      sumList (D.map (fun x => if oddPart x == y then 2 ^ twoExp x else 0)) := by
  unfold glaisherInv
  rw [count_sortDesc, count_flatMap]
  congr 1
  apply List.map_congr_left
  intro x _
  exact count_replicate (2 ^ twoExp x) (oddPart x) y

theorem sumList_map_if_filter (p : Nat → Bool) (f : Nat → Nat) (xs : List Nat) :
    sumList (xs.map (fun x => if p x then f x else 0)) =
      sumList ((xs.filter p).map f) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, List.filter_cons]
    cases p a <;> simp [ih]

theorem strictDesc_filter {b : Nat} (p : Nat → Bool) {xs : List Nat}
    (h : StrictDesc b xs) : StrictDesc b (xs.filter p) := by
  induction xs generalizing b with
  | nil => trivial
  | cons a xs ih =>
    simp only [List.filter_cons]
    cases p a
    · exact ih (strictDesc_mono h.1 h.2.2)
    · refine ⟨h.1, ?_, ih h.2.2⟩
      intro y hy
      exact h.2.1 y (List.mem_filter.mp hy).1

theorem glaisherInv_glaisher {n : Nat} {O : List Nat} (hO : O ∈ oddEnum 1 n n) :
    glaisherInv (glaisher O) = O := by
  have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum 1 n n O).mp hO
  have hG := (glaisher_mem_distinctEnum hO).1
  have ⟨hsumG, hdescG, hposG⟩ := (mem_distinctEnum n n (glaisher O)).mp hG
  have hdescInv : WeakDesc n (glaisherInv (glaisher O)) := by
    apply weakDesc_sortDesc
    intro y hy
    rcases List.mem_flatMap.mp hy with ⟨x, hx, hyx⟩
    have hy_eq : y = oddPart x := List.eq_of_mem_replicate hyx
    subst hy_eq
    have hx_pos := hposG x hx
    have hle1 : oddPart x ≤ x := by
      have h1 := twoExp_mul_oddPart hx_pos
      have h2 : 1 ≤ 2 ^ twoExp x := Nat.one_le_pow _ 2 (by omega)
      have h3 : oddPart x ≤ 2 ^ twoExp x * oddPart x := Nat.le_mul_of_pos_left _ h2
      omega
    have hle2 : x ≤ n := strictDesc_le_bound hdescG x hx
    omega
  apply weakDesc_eq_of_count_eq hdescInv hdesc
  intro y
  rw [count_glaisherInv, sumList_map_if_filter]
  by_cases hy : y % 2 = 1 ∧ y ∈ O
  · rcases hy with ⟨hymod, hymem⟩
    let F := (glaisher O).filter (fun x => oddPart x == y)
    have hsdF : StrictDesc n F := strictDesc_filter _ hdescG
    let B := sortDesc (binParts y (O.count y))
    have hsdB : StrictDesc n B := by
      apply strictDesc_sortDesc (nodup_binParts (by omega) (O.count y))
      intro x hx
      have hxG : x ∈ glaisher O := by
        rcases (mem_binParts_iff (by omega) (O.count y) x).mp hx with ⟨k, hxk, hbit⟩
        exact (mem_glaisher_iff x).mpr ⟨y, k, hymod, hymem, hxk, hbit⟩
      exact strictDesc_le_bound hdescG x hxG
    have hmem_eq : ∀ x, x ∈ F ↔ x ∈ B := by
      intro x
      simp only [F, B, List.mem_filter, beq_iff_eq, mem_sortDesc, mem_glaisher_iff,
        mem_binParts_iff (show 1 ≤ y by omega)]
      constructor
      · rintro ⟨⟨m, k, hmod, hmem, rfl, hbit⟩, hodd_eq⟩
        have hm_eq : m = y := by rw [(oddPart_two_pow_mul k m hmod).1] at hodd_eq; exact hodd_eq
        subst hm_eq
        exact ⟨k, rfl, hbit⟩
      · rintro ⟨k, rfl, hbit⟩
        exact ⟨⟨y, k, hymod, hymem, rfl, hbit⟩, (oddPart_two_pow_mul k y hymod).1⟩
    have hFB : F = B := strictDesc_eq_of_mem_iff hsdF hsdB hmem_eq
    change sumList (F.map (fun x => 2 ^ twoExp x)) = O.count y
    rw [hFB]
    have hsum_sort : ∀ (f : Nat → Nat) (L : List Nat),
        sumList ((sortDesc L).map f) = sumList (L.map f) := by
      intro f L
      induction L with
      | nil => rfl
      | cons a tl ih =>
        have hins : ∀ (u : Nat) (M : List Nat),
            sumList ((insertDesc u M).map f) = f u + sumList (M.map f) := by
          intro u M
          induction M with
          | nil => simp [insertDesc]
          | cons v M ihm =>
            simp only [insertDesc]
            split
            · simp
            · simp [ihm]; omega
        simp only [sortDesc, hins, List.map_cons, sumList_cons, ih]
    rw [hsum_sort]
    exact sumList_two_pow_binParts hymod (O.count y)
  · have hcnt0 : O.count y = 0 := by
      apply List.count_eq_zero.mpr
      intro hmem
      exact hy ⟨(hall y hmem).2, hmem⟩
    rw [hcnt0]
    have hnil : (glaisher O).filter (fun x => oddPart x == y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro x hx
      have ⟨hxG, hodd_eq⟩ := List.mem_filter.mp hx
      have hodd_eq' : oddPart x = y := beq_iff_eq.mp hodd_eq
      rcases (mem_glaisher_iff x).mp hxG with ⟨m, k, hmod, hmem, rfl, _⟩
      rw [(oddPart_two_pow_mul k m hmod).1] at hodd_eq'
      subst hodd_eq'
      exact hy ⟨hmod, hmem⟩
    simp [hnil]

theorem glaisherInv_mem_oddEnum {n : Nat} {D : List Nat} (hD : D ∈ distinctEnum n n) :
    glaisherInv D ∈ oddEnum 1 n n := by
  have ⟨hsum, hdesc, hpos⟩ := (mem_distinctEnum n n D).mp hD
  apply (mem_oddEnum 1 n n _).mpr
  have hsumInv : sumList (glaisherInv D) = n := by
    unfold glaisherInv
    rw [sumList_sortDesc, sumList_flatMap]
    have h1 : D.map (fun x => sumList (List.replicate (2 ^ twoExp x) (oddPart x))) = D := by
      have haux : ∀ (L : List Nat), (∀ x ∈ L, 1 ≤ x) →
          L.map (fun x => sumList (List.replicate (2 ^ twoExp x) (oddPart x))) = L := by
        intro L hL
        induction L with
        | nil => rfl
        | cons a tl ih =>
          rw [List.map_cons, sumList_replicate,
            twoExp_mul_oddPart (hL a (List.mem_cons_self ..)),
            ih (fun x hx => hL x (List.mem_cons_of_mem a hx))]
      exact haux D hpos
    rw [h1, hsum]
  refine ⟨hsumInv, ?_, ?_⟩
  · apply weakDesc_sortDesc
    intro y hy
    rcases List.mem_flatMap.mp hy with ⟨x, hx, hyx⟩
    have hy_eq : y = oddPart x := List.eq_of_mem_replicate hyx
    subst hy_eq
    have hx_pos := hpos x hx
    have h1 := twoExp_mul_oddPart hx_pos
    have h2 : 1 ≤ 2 ^ twoExp x := Nat.one_le_pow _ 2 (by omega)
    have h3 : oddPart x ≤ 2 ^ twoExp x * oddPart x := Nat.le_mul_of_pos_left _ h2
    have h4 : x ≤ n := strictDesc_le_bound hdesc x hx
    omega
  · intro y hy
    unfold glaisherInv at hy
    rw [mem_sortDesc, List.mem_flatMap] at hy
    rcases hy with ⟨x, hx, hyx⟩
    have hy_eq : y = oddPart x := List.eq_of_mem_replicate hyx
    subst hy_eq
    exact ⟨oddPart_pos (hpos x hx), oddPart_odd (hpos x hx)⟩

/-- Binary uniqueness: for a strictly decreasing list of exponents `ks`, bit `k` of `∑ 2^j` is 1 iff `k ∈ ks`. -/
theorem bit_sum_two_pow {b : Nat} {ks : List Nat} (h : StrictDesc b ks) (k : Nat) :
    (sumList (ks.map (2 ^ ·)) / 2 ^ k) % 2 = 1 ↔ k ∈ ks := by
  induction ks generalizing b k with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, sumList_cons, List.mem_cons]
    have hsum_lt : sumList (tl.map (2 ^ ·)) < 2 ^ a := by
      have haux : ∀ (u : Nat) (L : List Nat), StrictDesc u L → (∀ x ∈ L, x < u) →
          sumList (L.map (2 ^ ·)) < 2 ^ u := by
        intro u L hL hlt
        induction L generalizing u with
        | nil => simp; exact Nat.pow_pos (by omega)
        | cons v L ihL =>
          simp only [List.map_cons, sumList_cons]
          have hv : v < u := hlt v (List.mem_cons_self ..)
          have hrec := ihL v hL.2.2 hL.2.1
          have hpow : 2 ^ v + 2 ^ v ≤ 2 ^ u := by
            have h1 : 2 ^ v + 2 ^ v = 2 ^ (v + 1) := by rw [Nat.pow_succ]; omega
            rw [h1]
            exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
      exact haux a tl h.2.2 h.2.1
    by_cases hka : k = a
    · subst hka
      have hdiv : (2 ^ k + sumList (tl.map (2 ^ ·))) / 2 ^ k = 1 := by
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        rw [Nat.add_div_left _ hpos, Nat.div_eq_of_lt hsum_lt]
      simp [hdiv]
    · by_cases hlt : a < k
      · have htot : 2 ^ a + sumList (tl.map (2 ^ ·)) < 2 ^ k := by
          have h1 : 2 ^ a + 2 ^ a = 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
          have h2 : 2 ^ (a + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          omega
        rw [Nat.div_eq_of_lt htot, Nat.zero_mod]
        constructor
        · intro h0; cases h0
        · rintro (rfl | hk)
          · exact absurd rfl hka
          · have := h.2.1 k hk; omega
      · have hgt : k < a := by omega
        have hdvd : 2 ^ (k + 1) ∣ 2 ^ a := Nat.pow_dvd_pow 2 (by omega)
        rcases hdvd with ⟨q, hq⟩
        have hdiv : (2 ^ a + sumList (tl.map (2 ^ ·))) / 2 ^ k =
            2 * q + sumList (tl.map (2 ^ ·)) / 2 ^ k := by
          have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
          have hmul : 2 ^ a = 2 ^ k * (2 * q) := by
            rw [hq, Nat.pow_succ]; ac_rfl
          rw [hmul, Nat.mul_add_div hpos]
        rw [hdiv]
        have hmod : (2 * q + sumList (tl.map (2 ^ ·)) / 2 ^ k) % 2 =
            (sumList (tl.map (2 ^ ·)) / 2 ^ k) % 2 := by omega
        rw [hmod, ih h.2.2 k]
        simp [hka]

theorem strictDesc_map_twoExp {b m : Nat} {L : List Nat}
    (hL : StrictDesc b L) (hall : ∀ z ∈ L, 1 ≤ z ∧ oddPart z = m) :
    StrictDesc b (L.map twoExp) := by
  have hlt_exp : ∀ w z, 1 ≤ w → 1 ≤ z → oddPart w = m → oddPart z = m → w < z → twoExp w < twoExp z := by
    intro w z hw1 hz1 hwm hzm hwz
    have hzw : 2 ^ twoExp w * m < 2 ^ twoExp z * m := by
      have h1 := twoExp_mul_oddPart hw1; rw [hwm] at h1
      have h2 := twoExp_mul_oddPart hz1; rw [hzm] at h2
      omega
    have hpow_lt : 2 ^ twoExp w < 2 ^ twoExp z := by
      apply Nat.lt_of_not_le
      intro hle
      have := Nat.mul_le_mul_right m hle
      omega
    apply Nat.lt_of_not_le
    intro hle
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega
  have haux : ∀ (c u : Nat) (M : List Nat), StrictDesc c M →
      (∀ z ∈ M, 1 ≤ z ∧ oddPart z = m ∧ twoExp z ≤ u) →
      StrictDesc u (M.map twoExp) := by
    intro c u M hM hM_all
    induction M generalizing c u with
    | nil => trivial
    | cons z tl ih =>
      simp only [List.map_cons]
      have ⟨hz1, hzm, hzu⟩ := hM_all z (List.mem_cons_self ..)
      refine ⟨hzu, ?_, ?_⟩
      · intro e he
        rcases List.mem_map.mp he with ⟨w, hw, rfl⟩
        have ⟨hw1, hwm, _⟩ := hM_all w (List.mem_cons_of_mem z hw)
        exact hlt_exp w z hw1 hz1 hwm hzm (hM.2.1 w hw)
      · exact ih z (twoExp z) hM.2.2 (fun w hw =>
          let ⟨hw1, hwm, _⟩ := hM_all w (List.mem_cons_of_mem z hw)
          ⟨hw1, hwm, Nat.le_of_lt (hlt_exp w z hw1 hz1 hwm hzm (hM.2.1 w hw))⟩)
  exact haux b b L hL (fun z hz => by
    have ⟨hz1, hzm⟩ := hall z hz
    have h1 := twoExp_mul_oddPart hz1
    have h2 : twoExp z < 2 ^ twoExp z := Nat.lt_two_pow_self
    have h3 : 2 ^ twoExp z ≤ 2 ^ twoExp z * oddPart z :=
      Nat.le_mul_of_pos_right _ (oddPart_pos hz1)
    have h4 : z ≤ b := strictDesc_le_bound hL z hz
    exact ⟨hz1, hzm, by omega⟩)

theorem glaisher_glaisherInv {n : Nat} {D : List Nat} (hD : D ∈ distinctEnum n n) :
    glaisher (glaisherInv D) = D := by
  have hO := glaisherInv_mem_oddEnum hD
  have hG := (glaisher_mem_distinctEnum hO).1
  have ⟨_, hdescG, _⟩ := (mem_distinctEnum n n _).mp hG
  have ⟨_, hdescD, hposD⟩ := (mem_distinctEnum n n D).mp hD
  apply strictDesc_eq_of_mem_iff hdescG hdescD
  intro x
  rw [mem_glaisher_iff]
  constructor
  · rintro ⟨m, k, hmod, hmem, rfl, hbit⟩
    rw [count_glaisherInv, sumList_map_if_filter] at hbit
    let Fm := D.filter (fun z => oddPart z == m)
    have hsd_ks : StrictDesc n (Fm.map twoExp) :=
      strictDesc_map_twoExp (strictDesc_filter _ hdescD) (fun z hz =>
        let ⟨hzD, hzm⟩ := List.mem_filter.mp hz
        ⟨hposD z hzD, beq_iff_eq.mp hzm⟩)
    have hmap : Fm.map (fun z => 2 ^ twoExp z) = (Fm.map twoExp).map (2 ^ ·) := by
      rw [List.map_map]; rfl
    rw [hmap] at hbit
    have hk_mem : k ∈ Fm.map twoExp := (bit_sum_two_pow hsd_ks k).mp hbit
    rcases List.mem_map.mp hk_mem with ⟨z, hz, hkz⟩
    have ⟨hzD, hzm⟩ := List.mem_filter.mp hz
    have hzm' : oddPart z = m := beq_iff_eq.mp hzm
    have hzeq : 2 ^ k * m = z := by
      rw [← hkz, ← hzm', twoExp_mul_oddPart (hposD z hzD)]
    rw [hzeq]; exact hzD
  · intro hxD
    let m := oddPart x
    let k := twoExp x
    have hxpos := hposD x hxD
    have hmod : m % 2 = 1 := oddPart_odd hxpos
    have hxm : x = 2 ^ k * m := (twoExp_mul_oddPart hxpos).symm
    have hm_mem : m ∈ glaisherInv D := by
      unfold glaisherInv
      rw [mem_sortDesc, List.mem_flatMap]
      refine ⟨x, hxD, List.mem_replicate.mpr ⟨Nat.ne_of_gt (Nat.pow_pos (a := 2) (n := k) (by omega)), rfl⟩⟩
    refine ⟨m, k, hmod, hm_mem, hxm, ?_⟩
    rw [count_glaisherInv, sumList_map_if_filter]
    let Fm := D.filter (fun z => oddPart z == m)
    have hsd_ks : StrictDesc n (Fm.map twoExp) :=
      strictDesc_map_twoExp (strictDesc_filter _ hdescD) (fun z hz =>
        let ⟨hzD, hzm⟩ := List.mem_filter.mp hz
        ⟨hposD z hzD, beq_iff_eq.mp hzm⟩)
    have hmap : Fm.map (fun z => 2 ^ twoExp z) = (Fm.map twoExp).map (2 ^ ·) := by
      rw [List.map_map]; rfl
    rw [hmap]
    apply (bit_sum_two_pow hsd_ks k).mpr
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hxD, beq_iff_eq.mpr rfl⟩, rfl⟩

/-- Glaisher's theorem: `d n = p_o n` for all `n`. -/
theorem d_eq_p_o (n : Nat) : d n = p_o n := by
  apply length_eq_of_bij_nodup glaisherInv glaisher (nodup_distinctEnum n n) (nodup_oddEnum 1 n n)
  · intro D hD; exact glaisherInv_mem_oddEnum hD
  · intro O hO; exact (glaisher_mem_distinctEnum hO).1
  · intro D hD; exact glaisher_glaisherInv hD
  · intro O hO; exact glaisherInv_glaisher hO

/-! ### 3. Odd-Ramp Lower Bounds for `p_ou_ed_BW n` -/

/-- Add the strictly decreasing odd ramp `[2t-1, 2t-3, ..., 1]` to a list of length `t`. -/
def addOddRamp : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | t + 1, a :: xs => (a + (2 * t + 1)) :: addOddRamp t xs

/-- Subtract the strictly decreasing odd ramp `[2t-1, 2t-3, ..., 1]` from a list of length `t`. -/
def subOddRamp : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | t + 1, e :: xs => (e - (2 * t + 1)) :: subOddRamp t xs

theorem length_addOddRamp (t : Nat) (xs : List Nat) (h : xs.length = t) :
    (addOddRamp t xs).length = t := by
  induction t generalizing xs with
  | zero => simp [addOddRamp]
  | succ t ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      simp only [List.length_cons] at h
      simp [addOddRamp, ih xs (by omega)]

theorem subOddRamp_addOddRamp (t : Nat) (xs : List Nat) (h : xs.length = t) :
    subOddRamp t (addOddRamp t xs) = xs := by
  induction t generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons _ _ => simp at h
  | succ t ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      simp only [List.length_cons] at h
      simp [addOddRamp, subOddRamp, ih xs (by omega)]

theorem sumList_addOddRamp (t : Nat) (xs : List Nat) (h : xs.length = t) :
    sumList (addOddRamp t xs) = sumList xs + t * t := by
  induction t generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [addOddRamp]
    | cons _ _ => simp at h
  | succ t ih =>
    cases xs with
    | nil => simp at h
    | cons a xs =>
      simp only [List.length_cons] at h
      simp only [addOddRamp, sumList_cons, ih xs (by omega)]
      have : (t + 1) * (t + 1) = t * t + 2 * t + 1 := by
        rw [Nat.mul_add, Nat.add_mul, Nat.add_mul]; omega
      omega

theorem addOddRamp_props (t b : Nat) (xs : List Nat)
    (hlen : xs.length = t)
    (hdesc : WeakDesc b xs)
    (hodd : ∀ x ∈ xs, 1 ≤ x ∧ x % 2 = 1) :
    StrictDesc (b + 2 * t) (addOddRamp t xs) ∧
    (∀ e ∈ addOddRamp t xs, 2 ≤ e ∧ e % 2 = 0) ∧
    (∀ e ∈ addOddRamp t xs, ∀ y, (∀ x ∈ xs, y ≤ x) → y < e) := by
  induction t generalizing b xs with
  | zero =>
    cases xs with
    | nil => exact ⟨trivial, (fun _ h => by cases h), (fun _ h => by cases h)⟩
    | cons _ _ => simp at hlen
  | succ t ih =>
    cases xs with
    | nil => simp at hlen
    | cons a xs =>
      simp only [List.length_cons] at hlen
      have ⟨hsd, hev, hmin⟩ := ih a xs (by omega) hdesc.2
        (fun x hx => hodd x (List.mem_cons_of_mem a hx))
      have ha := hodd a (List.mem_cons_self ..)
      simp only [addOddRamp]
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨by have := hdesc.1; omega, ?_, strictDesc_mono (by omega) hsd⟩
        intro y hy
        have hyle : y ≤ a + 2 * t := strictDesc_le_bound hsd y hy
        omega
      · intro e he
        cases he with
        | head => omega
        | tail _ h => exact hev e h
      · intro e he y hy
        cases he with
        | head =>
          have := hy a (List.mem_cons_self ..)
          omega
        | tail _ h =>
          exact hmin e h y (fun x hx => hy x (List.mem_cons_of_mem a hx))

/-- Map an odd partition `xs` of `n - t^2` with `xs.length ≥ t` into `P_{ou}^{ed,(BW)}(n)`. -/
def pouRampMap (t : Nat) (xs : List Nat) : List Nat × List Nat :=
  (addOddRamp t (xs.take t), xs.drop t)

theorem pouRampMap_mem {t n : Nat} {xs : List Nat}
    (ht : t * t ≤ n)
    (hxs : xs ∈ oddEnum 1 (n - t * t) (n - t * t))
    (hlen : t ≤ xs.length) :
    pouRampMap t xs ∈ pouEdBWEnum n ∧ (pouRampMap t xs).1.length = t := by
  have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum 1 (n - t * t) (n - t * t) xs).mp hxs
  have htake_len : (xs.take t).length = t := by simp [List.length_take, Nat.min_eq_left hlen]
  have hsplit : xs.take t ++ xs.drop t = xs := List.take_append_drop t xs
  have hsum_split : sumList (xs.take t) + sumList (xs.drop t) = n - t * t := by
    rw [← sumList_append, hsplit, hsum]
  have hwd_take : WeakDesc (n - t * t) (xs.take t) := by
    have haux : ∀ (b : Nat) (us vs : List Nat), WeakDesc b (us ++ vs) → WeakDesc b us := by
      intro b us vs h
      induction us generalizing b with
      | nil => trivial
      | cons a us ih => exact ⟨h.1, ih a h.2⟩
    exact haux _ _ _ (hsplit.symm ▸ hdesc)
  have hwd_drop : WeakDesc (n - t * t) (xs.drop t) := by
    have haux : ∀ (b : Nat) (us vs : List Nat), WeakDesc b (us ++ vs) → WeakDesc b vs := by
      intro b us vs h
      induction us generalizing b with
      | nil => exact h
      | cons a us ih => exact weakDesc_mono h.1 (ih a h.2)
    exact haux _ _ _ (hsplit.symm ▸ hdesc)
  have htake_ge_drop : ∀ y ∈ xs.drop t, ∀ x ∈ xs.take t, y ≤ x := by
    have haux : ∀ (b : Nat) (us vs : List Nat), WeakDesc b (us ++ vs) →
        ∀ y ∈ vs, ∀ x ∈ us, y ≤ x := by
      intro b us vs h
      induction us generalizing b with
      | nil => intro y _ x hx; cases hx
      | cons a us ih =>
        intro y hy x hx
        cases hx with
        | head =>
          have hvs : WeakDesc a vs := by
            have h2 : ∀ (c : Nat) (ws : List Nat), WeakDesc c (ws ++ vs) → WeakDesc c vs := by
              intro c ws hw
              induction ws generalizing c with
              | nil => exact hw
              | cons w ws ihw => exact weakDesc_mono hw.1 (ihw w hw.2)
            exact h2 a us h.2
          exact weakDesc_le_bound hvs y hy
        | tail _ h' => exact ih a h.2 y hy x h'
    exact haux _ _ _ (hsplit.symm ▸ hdesc)
  have hall_take : ∀ x ∈ xs.take t, 1 ≤ x ∧ x % 2 = 1 :=
    fun x hx => hall x (hsplit ▸ List.mem_append_left _ hx)
  have hall_drop : ∀ x ∈ xs.drop t, 1 ≤ x ∧ x % 2 = 1 :=
    fun x hx => hall x (hsplit ▸ List.mem_append_right _ hx)
  have ⟨hsd, hev, hmin⟩ := addOddRamp_props t (n - t * t) (xs.take t) htake_len hwd_take hall_take
  have hsum_ev : sumList (addOddRamp t (xs.take t)) = sumList (xs.take t) + t * t :=
    sumList_addOddRamp t (xs.take t) htake_len
  have hsum_tot : sumList (addOddRamp t (xs.take t)) + sumList (xs.drop t) = n := by omega
  refine ⟨(mem_pouEdBWEnum n _).mpr ⟨hsum_tot, ?_, hev, weakDesc_mono (by omega) hwd_drop, hall_drop, ?_⟩,
    length_addOddRamp t _ htake_len⟩
  · cases h : addOddRamp t (xs.take t) with
    | nil => trivial
    | cons e tl =>
      rw [h] at hsd hsum_tot
      exact ⟨by simp at hsum_tot; omega, hsd.2.1, hsd.2.2⟩
  · intro e he o ho
    exact hmin e he o (htake_ge_drop o ho)

theorem pouRampMap_inj {t : Nat} {xs ys : List Nat}
    (hx : t ≤ xs.length) (hy : t ≤ ys.length)
    (heq : pouRampMap t xs = pouRampMap t ys) : xs = ys := by
  have h1 : addOddRamp t (xs.take t) = addOddRamp t (ys.take t) := (Prod.mk.inj heq).1
  have h2 : xs.drop t = ys.drop t := (Prod.mk.inj heq).2
  have htx : (xs.take t).length = t := by simp [List.length_take, Nat.min_eq_left hx]
  have hty : (ys.take t).length = t := by simp [List.length_take, Nat.min_eq_left hy]
  have htake : xs.take t = ys.take t := by
    have := congrArg (subOddRamp t) h1
    rwa [subOddRamp_addOddRamp t _ htx, subOddRamp_addOddRamp t _ hty] at this
  rw [← List.take_append_drop t xs, ← List.take_append_drop t ys, htake, h2]

/-- Count of `P_{ou}^{ed,(BW)}(n)` with `evs.length = t`. -/
def pouLayer (n t : Nat) : List (List Nat × List Nat) :=
  (pouEdBWEnum n).filter (fun p => p.1.length == t)

theorem weakDesc_append_replicate_one (k b : Nat) (us : List Nat)
    (hd : WeakDesc b us) (hu : ∀ x ∈ us, 1 ≤ x) (hb : 1 ≤ b) :
    WeakDesc b (us ++ List.replicate k 1) := by
  induction us generalizing b with
  | nil =>
    clear hd hu
    induction k generalizing b with
    | zero => trivial
    | succ k ihk => exact ⟨hb, ihk 1 (Nat.le_refl 1)⟩
  | cons a us ih =>
    exact ⟨hd.1, ih a hd.2 (fun x hx => hu x (List.mem_cons_of_mem a hx))
      (hu a (List.mem_cons_self ..))⟩

theorem pouLayer_ge_t {n t : Nat} (ht : t * t + t ≤ n) :
    p_o (n - t * t - t) ≤ (pouLayer n t).length := by
  let m := n - t * t - t
  let f : List Nat → List Nat × List Nat := fun ys => pouRampMap t (ys ++ List.replicate t 1)
  apply length_le_of_inj_nodup f (nodup_oddEnum 1 m m)
  · intro ys hys
    have ⟨hsum, hdesc, hall⟩ := (mem_oddEnum 1 m m ys).mp hys
    have hxs : ys ++ List.replicate t 1 ∈ oddEnum 1 (n - t * t) (n - t * t) := by
      apply (mem_oddEnum 1 (n - t * t) (n - t * t) _).mpr
      refine ⟨by rw [sumList_append, sumList_replicate, hsum]; omega, ?_, ?_⟩
      · by_cases ht0 : t = 0
        · subst ht0; simpa [m] using hdesc
        · exact weakDesc_append_replicate_one t (n - t * t) ys (weakDesc_mono (by omega) hdesc)
            (fun x hx => (hall x hx).1) (by omega)
      · intro x hx
        rcases List.mem_append.mp hx with h | h
        · exact hall x h
        · have hx1 := List.eq_of_mem_replicate h; subst hx1; omega
    have hlen : t ≤ (ys ++ List.replicate t 1).length := by simp
    have ⟨hmem, hlen1⟩ := pouRampMap_mem (n := n) (by omega) hxs hlen
    exact List.mem_filter.mpr ⟨hmem, beq_iff_eq.mpr hlen1⟩
  · intro y₁ _ y₂ _ heq
    have h1 := pouRampMap_inj (by simp) (by simp) heq
    exact List.append_cancel_right h1

theorem pouLayer_0 (n : Nat) : p_o n ≤ (pouLayer n 0).length := by
  have h := pouLayer_ge_t (n := n) (t := 0) (by omega)
  simpa using h

theorem pouLayer_1 {n : Nat} (hn : 2 ≤ n) : p_o (n - 1) ≤ (pouLayer n 1).length := by
  apply length_le_of_inj_nodup (pouRampMap 1) (nodup_oddEnum 1 (n - 1) (n - 1))
  · intro xs hxs
    have ⟨hsum, _, _⟩ := (mem_oddEnum 1 (n - 1) (n - 1) xs).mp hxs
    have hlen : 1 ≤ xs.length := by
      cases xs with
      | nil => simp at hsum; omega
      | cons _ _ => simp
    have ⟨hmem, hlen1⟩ := pouRampMap_mem (t := 1) (n := n) (by omega) (by simpa using hxs) hlen
    exact List.mem_filter.mpr ⟨hmem, beq_iff_eq.mpr hlen1⟩
  · intro x₁ hx₁ x₂ hx₂ heq
    have hlen1 : 1 ≤ x₁.length := by
      have ⟨hsum, _, _⟩ := (mem_oddEnum 1 (n - 1) (n - 1) x₁).mp hx₁
      cases x₁ with | nil => simp at hsum; omega | cons _ _ => simp
    have hlen2 : 1 ≤ x₂.length := by
      have ⟨hsum, _, _⟩ := (mem_oddEnum 1 (n - 1) (n - 1) x₂).mp hx₂
      cases x₂ with | nil => simp at hsum; omega | cons _ _ => simp
    exact pouRampMap_inj hlen1 hlen2 heq

theorem pouLayer_2 {n : Nat} (hn : 5 ≤ n) :
    p_o (n - 4) ≤ (pouLayer n 2).length + n % 2 := by
  let L := oddEnum 1 (n - 4) (n - 4)
  let pred : List Nat → Bool := fun xs => decide (2 ≤ xs.length)
  have hsplit := length_filter_add_not pred L
  have h1 : (L.filter pred).length ≤ (pouLayer n 2).length := by
    apply length_le_of_inj_nodup (pouRampMap 2) (nodup_filter _ (nodup_oddEnum 1 (n - 4) (n - 4)))
    · intro xs hxs
      have ⟨hmem, hp⟩ := List.mem_filter.mp hxs
      have hlen : 2 ≤ xs.length := of_decide_eq_true hp
      have ⟨hmem', hlen2⟩ := pouRampMap_mem (t := 2) (n := n) (by omega) (by simpa using hmem) hlen
      exact List.mem_filter.mpr ⟨hmem', beq_iff_eq.mpr hlen2⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      have hlen1 : 2 ≤ x₁.length := of_decide_eq_true (List.mem_filter.mp hx₁).2
      have hlen2 : 2 ≤ x₂.length := of_decide_eq_true (List.mem_filter.mp hx₂).2
      exact pouRampMap_inj hlen1 hlen2 heq
  have h2 : (L.filter (fun xs => !pred xs)).length ≤ n % 2 := by
    have hsub : ∀ xs ∈ L.filter (fun xs => !pred xs), xs ∈ (if n % 2 = 1 then [[n - 4]] else []) := by
      intro xs hxs
      have ⟨hmem, hnp⟩ := List.mem_filter.mp hxs
      have ⟨hsum, _, hall⟩ := (mem_oddEnum 1 (n - 4) (n - 4) xs).mp hmem
      have hlt : xs.length < 2 := by
        simp only [pred, Bool.not_eq_true', decide_eq_false_iff_not] at hnp; omega
      cases xs with
      | nil => simp at hsum; omega
      | cons a tl =>
        cases tl with
        | nil =>
          simp only [sumList_cons, sumList_nil, Nat.add_zero] at hsum
          have hodd := (hall a (List.mem_cons_self ..)).2
          have hnodd : n % 2 = 1 := by omega
          simp [hnodd, hsum]
        | cons _ _ => simp at hlt; omega
    have hle := length_le_of_subset_nodup (nodup_filter _ (nodup_oddEnum 1 (n - 4) (n - 4))) hsub
    change (L.filter (fun xs => !pred xs)).length ≤ (if n % 2 = 1 then [[n - 4]] else []).length at hle
    split at hle <;> simp only [List.length_cons, List.length_nil] at hle <;> omega
  have hL : p_o (n - 4) = L.length := rfl
  omega

theorem sum_pouLayers_le {n : Nat} (ts : List Nat) (hnd : Nodup ts) :
    sumList (ts.map (fun t => (pouLayer n t).length)) ≤ p_ou_ed_BW n := by
  have h1 : (ts.flatMap (pouLayer n)).length = sumList (ts.map (fun t => (pouLayer n t).length)) :=
    length_flatMap_sum (pouLayer n) ts
  rw [← h1]
  apply length_le_of_subset_nodup
  · apply nodup_flatMap hnd
    · intro t _; exact nodup_filter _ (nodup_pouEdBWEnum n)
    · intro t₁ _ t₂ _ hne p hp₁ hp₂
      have h1 := beq_iff_eq.mp (List.mem_filter.mp hp₁).2
      have h2 := beq_iff_eq.mp (List.mem_filter.mp hp₂).2
      exact hne (h1.symm.trans h2)
  · intro p hp
    rcases List.mem_flatMap.mp hp with ⟨t, _, hpt⟩
    exact (List.mem_filter.mp hpt).1

theorem p_ou_ed_BW_lower_42 {n : Nat} (hn : 42 ≤ n) :
    p_o n + p_o (n - 1) + p_o (n - 4) +
      p_o (n - 12) + p_o (n - 20) + p_o (n - 30) + p_o (n - 42) ≤
      p_ou_ed_BW n + n % 2 := by
  have hts : Nodup [0, 1, 2, 3, 4, 5, 6] := by simp [Nodup]
  have hsum := sum_pouLayers_le (n := n) [0, 1, 2, 3, 4, 5, 6] hts
  simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero] at hsum
  have h0 := pouLayer_0 n
  have h1 := pouLayer_1 (n := n) (by omega)
  have h2 := pouLayer_2 (n := n) (by omega)
  have h3 := pouLayer_ge_t (n := n) (t := 3) (by omega)
  have h4 := pouLayer_ge_t (n := n) (t := 4) (by omega)
  have h5 := pouLayer_ge_t (n := n) (t := 5) (by omega)
  have h6 := pouLayer_ge_t (n := n) (t := 6) (by omega)
  simp only [Nat.sub_sub, Nat.reduceMul, Nat.reduceAdd] at h3 h4 h5 h6
  omega

theorem p_ou_ed_BW_lower_72 {n : Nat} (hn : 72 ≤ n) :
    p_o n + p_o (n - 1) + p_o (n - 4) +
      p_o (n - 12) + p_o (n - 20) + p_o (n - 30) + p_o (n - 42) +
      p_o (n - 56) + p_o (n - 72) ≤
      p_ou_ed_BW n + n % 2 := by
  have hts : Nodup [0, 1, 2, 3, 4, 5, 6, 7, 8] := by simp [Nodup]
  have hsum := sum_pouLayers_le (n := n) [0, 1, 2, 3, 4, 5, 6, 7, 8] hts
  simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero] at hsum
  have h0 := pouLayer_0 n
  have h1 := pouLayer_1 (n := n) (by omega)
  have h2 := pouLayer_2 (n := n) (by omega)
  have h3 := pouLayer_ge_t (n := n) (t := 3) (by omega)
  have h4 := pouLayer_ge_t (n := n) (t := 4) (by omega)
  have h5 := pouLayer_ge_t (n := n) (t := 5) (by omega)
  have h6 := pouLayer_ge_t (n := n) (t := 6) (by omega)
  have h7 := pouLayer_ge_t (n := n) (t := 7) (by omega)
  have h8 := pouLayer_ge_t (n := n) (t := 8) (by omega)
  simp only [Nat.sub_sub, Nat.reduceMul, Nat.reduceAdd] at h3 h4 h5 h6 h7 h8
  omega

/-! ### 4. Disjoint Shifted Glaisher Injections `Ψ₁`, `Ψ₂` and the 39-Term Remainder `R n` -/

/-- The 39 remainder terms (plus `n % 2`) left after cancelling `t = 0, 1, 2` against `2 p_o(n) + p_o(n - 4)`. -/
def R (n : Nat) : Nat :=
  n % 2 +
  p_o_ge 3 n + 2 * p_o_ge 3 (n - 2) +
  2 * (p_o_ge 5 (n - 4) + p_o_ge 5 (n - 6)) +
  2 * (p_o_ge 7 (n - 6) + p_o_ge 7 (n - 8) + p_o_ge 7 (n - 10) + p_o_ge 7 (n - 12)) +
  (p_o_ge 9 (n - 8) + p_o_ge 9 (n - 10) + p_o_ge 9 (n - 12) + 2 * p_o_ge 9 (n - 14) +
   p_o_ge 9 (n - 16) + p_o_ge 9 (n - 18) + p_o_ge 9 (n - 20)) +
  (p_o_ge 11 (n - 10) + p_o_ge 11 (n - 12) + p_o_ge 11 (n - 14) + 2 * p_o_ge 11 (n - 16) +
   2 * p_o_ge 11 (n - 18) + 2 * p_o_ge 11 (n - 20) + 2 * p_o_ge 11 (n - 22) +
   2 * p_o_ge 11 (n - 24) + p_o_ge 11 (n - 26) + p_o_ge 11 (n - 28) + p_o_ge 11 (n - 30))

/-- Shifted Glaisher injection `Ψ₁` (for `e₁ ≥ 8`): `G(O) ∪ {e₁ - 5} ∪ tail ∪ {1} ∈ D(n - 4)`. -/
def psi1 : List Nat × List Nat → List Nat
  | (odds, e1 :: tail) => sortDesc (glaisher odds ++ (e1 - 5) :: tail ++ [1])
  | (_, []) => []

/-- Shifted Glaisher injection `Ψ₂` (for `e₁ ≥ 12`): `G(O) ∪ {e₁ - 7} ∪ tail ∪ {3} ∈ D(n - 4)`. -/
def psi2 : List Nat × List Nat → List Nat
  | (odds, e1 :: tail) => sortDesc (glaisher odds ++ (e1 - 7) :: tail ++ [3])
  | (_, []) => []

/-- Extract the second smallest odd element of a list `D` (descending):
    reverse `D`, filter odd elements, take index 1. -/
def secondSmallestOdd (D : List Nat) : Nat :=
  match (D.filter (fun x => x % 2 == 1)).reverse with
  | _ :: b :: _ => b
  | _ => 0

theorem secondSmallestOdd_eq {b : Nat} {D : List Nat} (hsd : StrictDesc b D)
    {u v : Nat} (huv : u < v) (hu : u ∈ D ∧ u % 2 = 1) (hv : v ∈ D ∧ v % 2 = 1)
    (hnone : ∀ x ∈ D, x % 2 = 1 → x = u ∨ v ≤ x) :
    secondSmallestOdd D = v := by
  let Os := D.filter (fun x => x % 2 == 1)
  have hsdO : StrictDesc b Os := strictDesc_filter _ hsd
  have huO : u ∈ Os := List.mem_filter.mpr ⟨hu.1, beq_iff_eq.mpr hu.2⟩
  have hvO : v ∈ Os := List.mem_filter.mpr ⟨hv.1, beq_iff_eq.mpr hv.2⟩
  have hge : ∀ x ∈ Os, x = u ∨ v ≤ x := fun x hx =>
    let ⟨hxD, hx1⟩ := List.mem_filter.mp hx
    hnone x hxD (beq_iff_eq.mp hx1)
  have haux : ∀ (c : Nat) (L : List Nat), StrictDesc c L → u ∈ L → v ∈ L →
      (∀ x ∈ L, x = u ∨ v ≤ x) →
      ∃ pre, L = pre ++ [v, u] := by
    intro c L hL huL hvL hgeL
    induction L generalizing c with
    | nil => cases huL
    | cons a tl ih =>
      cases tl with
      | nil =>
        simp only [List.mem_singleton] at huL hvL
        omega
      | cons d tl' =>
        by_cases htl_v : v ∈ d :: tl'
        · have htl_u : u ∈ d :: tl' := by
            cases huL with
            | head =>
              have := hL.2.1 v htl_v; omega
            | tail _ h => exact h
          rcases ih a hL.2.2 htl_u htl_v (fun x hx => hgeL x (List.mem_cons_of_mem a hx)) with ⟨pre, hpre⟩
          exact ⟨a :: pre, by simp [hpre]⟩
        · have hav : a = v := by
            cases hvL with
            | head => rfl
            | tail _ h => exact absurd h htl_v
          subst a
          have hd_lt : d < v := hL.2.1 d (List.mem_cons_self ..)
          have hdu : d = u := by
            rcases hgeL d (List.mem_cons_of_mem v (List.mem_cons_self ..)) with h | h
            · exact h
            · omega
          subst d
          cases tl' with
          | nil => exact ⟨[], rfl⟩
          | cons e tl'' =>
            have he_lt : e < u := hL.2.2.2.1 e (List.mem_cons_self ..)
            rcases hgeL e (List.mem_cons_of_mem v (List.mem_cons_of_mem u (List.mem_cons_self ..))) with h | h
            · omega
            · omega
  rcases haux b Os hsdO huO hvO hge with ⟨pre, hpre⟩
  unfold secondSmallestOdd
  change (match Os.reverse with | _ :: b :: _ => b | _ => 0) = v
  rw [hpre, List.reverse_append]
  rfl

theorem psi1_mem_and_inj {n : Nat} :
    (∀ p ∈ pedOuBWEnum n, (match p.2 with | e1 :: _ => 8 ≤ e1 | [] => False) →
      psi1 p ∈ distinctEnum (n - 4) (n - 4) ∧ 1 ∈ psi1 p) ∧
    (∀ p₁ ∈ pedOuBWEnum n, ∀ p₂ ∈ pedOuBWEnum n,
      (match p₁.2 with | e1 :: _ => 8 ≤ e1 | [] => False) →
      (match p₂.2 with | e1 :: _ => 8 ≤ e1 | [] => False) →
      psi1 p₁ = psi1 p₂ → p₁ = p₂) := by
  have hcore : ∀ p ∈ pedOuBWEnum n, ∀ e1 tail, p.2 = e1 :: tail → 8 ≤ e1 →
      psi1 p ∈ distinctEnum (n - 4) (n - 4) ∧ 1 ∈ psi1 p ∧
      secondSmallestOdd (psi1 p) = e1 - 5 ∧
      (psi1 p).filter (fun x => x < e1 && x % 2 == 0) = tail ∧
      (psi1 p).filter (fun x => e1 < x) = glaisher p.1 := by
    intro ⟨odds, evs⟩ hp e1 tail hevs he1
    dsimp only at hevs; subst hevs
    have ⟨hsum, hdo, halo, hde, hale, hsep⟩ := (mem_pedOuBWEnum n _).mp hp
    have hO_mem : odds ∈ oddEnum (e1 + 1) (sumList odds) (sumList odds) := by
      apply (mem_oddEnum _ _ _ _).mpr
      refine ⟨rfl, ?_, fun o ho => ⟨by have := hsep o ho e1 (List.mem_cons_self ..); omega, (halo o ho).2⟩⟩
      cases odds with
      | nil => trivial
      | cons o tl => exact ⟨by simp, hdo.2⟩
    have ⟨hG_mem, hG_ge⟩ := glaisher_mem_distinctEnum hO_mem
    have ⟨hG_sum, hG_sd, hG_pos⟩ := (mem_distinctEnum _ _ _).mp hG_mem
    have hnd_G : Nodup (glaisher odds) := by
      have haux : ∀ (b : Nat) (L : List Nat), StrictDesc b L → Nodup L := by
        intro b L hL
        induction L generalizing b with
        | nil => trivial
        | cons a tl ih => exact ⟨fun h => by have := hL.2.1 a h; omega, ih a hL.2.2⟩
      exact haux _ _ hG_sd
    have hnd_tail : Nodup tail := by
      have haux : ∀ (b : Nat) (L : List Nat), StrictDesc b L → Nodup L := by
        intro b L hL
        induction L generalizing b with
        | nil => trivial
        | cons a tl ih => exact ⟨fun h => by have := hL.2.1 a h; omega, ih a hL.2.2⟩
      exact haux _ _ hde.2.2
    have htail_ev : ∀ t ∈ tail, 2 ≤ t ∧ t % 2 = 0 ∧ t < e1 := fun t ht =>
      ⟨(hale t (List.mem_cons_of_mem e1 ht)).1, (hale t (List.mem_cons_of_mem e1 ht)).2, hde.2.1 t ht⟩
    have h1_ev : e1 % 2 = 0 := (hale e1 (List.mem_cons_self ..)).2
    let raw := glaisher odds ++ (e1 - 5) :: tail ++ [1]
    have hnd_raw : Nodup raw := by
      apply nodup_append
      · apply nodup_append hnd_G
        · refine ⟨?_, hnd_tail⟩
          intro hm; have := (htail_ev (e1 - 5) hm).2.1; omega
        · intro x hxG hx2
          have hx_ge : e1 + 1 ≤ x := hG_ge x hxG
          cases hx2 with
          | head => omega
          | tail _ ht => have := (htail_ev x ht).2.2; omega
      · simp [Nodup]
      · intro x hx h1
        simp only [List.mem_singleton] at h1; subst h1
        rcases List.mem_append.mp hx with hxG | hx2
        · have := hG_ge 1 hxG; omega
        · rcases List.mem_cons.mp hx2 with h_eq | ht
          · omega
          · have := (htail_ev 1 ht).1; omega
    have hsum_raw : sumList (psi1 (odds, e1 :: tail)) = n - 4 := by
      simp only [psi1, sumList_sortDesc, sumList_append, sumList_cons, sumList_nil, hG_sum]
      simp only [sumList_cons] at hsum
      omega
    have hsd_psi : StrictDesc (n - 4) (psi1 (odds, e1 :: tail)) := by
      apply strictDesc_sortDesc hnd_raw
      intro x hx
      have hx' : x ∈ psi1 (odds, e1 :: tail) := (mem_sortDesc x raw).mpr hx
      have := mem_le_sumList hx'
      omega
    have hpos_psi : ∀ x ∈ psi1 (odds, e1 :: tail), 1 ≤ x := by
      intro x hx
      rw [psi1, mem_sortDesc] at hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with hxG | hx2
        · exact hG_pos x hxG
        · cases hx2 with
          | head => omega
          | tail _ ht => have := (htail_ev x ht).1; omega
      · simp at h; omega
    have hmem_dist : psi1 (odds, e1 :: tail) ∈ distinctEnum (n - 4) (n - 4) :=
      (mem_distinctEnum _ _ _).mpr ⟨hsum_raw, hsd_psi, hpos_psi⟩
    have h1_in : 1 ∈ psi1 (odds, e1 :: tail) := by
      rw [psi1, mem_sortDesc]; simp
    have he15_in : e1 - 5 ∈ psi1 (odds, e1 :: tail) := by
      rw [psi1, mem_sortDesc]; simp
    have hsec : secondSmallestOdd (psi1 (odds, e1 :: tail)) = e1 - 5 := by
      apply secondSmallestOdd_eq hsd_psi (by omega) ⟨h1_in, rfl⟩ ⟨he15_in, by omega⟩
      intro x hx hxodd
      rw [psi1, mem_sortDesc] at hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with hxG | hx2
        · right; have := hG_ge x hxG; omega
        · cases hx2 with
          | head => right; exact Nat.le_refl _
          | tail _ ht => have := (htail_ev x ht).2.1; omega
      · left; simp at h; exact h
    have hfilt_tail : (psi1 (odds, e1 :: tail)).filter (fun x => x < e1 && x % 2 == 0) = tail := by
      apply strictDesc_eq_of_mem_iff (strictDesc_filter _ hsd_psi) hde.2.2
      intro x
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, psi1, mem_sortDesc]
      constructor
      · rintro ⟨hx, hlt, hev⟩
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with hxG | hx2
          · have := hG_ge x hxG; omega
          · cases hx2 with
            | head => omega
            | tail _ ht => exact ht
        · simp at h; omega
      · intro ht
        have ⟨_, hev, hlt⟩ := htail_ev x ht
        exact ⟨by simp [ht], hlt, hev⟩
    have hfilt_G : (psi1 (odds, e1 :: tail)).filter (fun x => e1 < x) = glaisher odds := by
      apply strictDesc_eq_of_mem_iff (strictDesc_filter _ hsd_psi) hG_sd
      intro x
      simp only [List.mem_filter, decide_eq_true_eq, psi1, mem_sortDesc]
      constructor
      · rintro ⟨hx, hgt⟩
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with hxG | hx2
          · exact hxG
          · cases hx2 with
            | head => omega
            | tail _ ht => have := (htail_ev x ht).2.2; omega
        · simp at h; omega
      · intro hxG
        have := hG_ge x hxG
        exact ⟨by simp [hxG], by omega⟩
    exact ⟨hmem_dist, h1_in, hsec, hfilt_tail, hfilt_G⟩
  constructor
  · intro ⟨odds, evs⟩ hp
    cases evs with
    | nil => intro hf; cases hf
    | cons e1 tail =>
      intro he1
      have ⟨h1, h2, _, _, _⟩ := hcore (odds, e1 :: tail) hp e1 tail rfl he1
      exact ⟨h1, h2⟩
  · intro ⟨o₁, ev₁⟩ hp₁ ⟨o₂, ev₂⟩ hp₂ hge₁ hge₂ heq
    cases ev₁ with
    | nil => cases hge₁
    | cons e₁ t₁ =>
      cases ev₂ with
      | nil => cases hge₂
      | cons e₂ t₂ =>
        have ⟨_, _, hs₁, ht₁, hg₁⟩ := hcore (o₁, e₁ :: t₁) hp₁ e₁ t₁ rfl hge₁
        have ⟨_, _, hs₂, ht₂, hg₂⟩ := hcore (o₂, e₂ :: t₂) hp₂ e₂ t₂ rfl hge₂
        have he12 : e₁ = e₂ := by
          have : secondSmallestOdd (psi1 (o₁, e₁ :: t₁)) = secondSmallestOdd (psi1 (o₂, e₂ :: t₂)) :=
            congrArg secondSmallestOdd heq
          omega
        subst he12
        have ht12 : t₁ = t₂ := by rw [← ht₁, ← ht₂, heq]
        subst ht12
        have hg12 : glaisher o₁ = glaisher o₂ := by rw [← hg₁, ← hg₂, heq]
        have ho₁_mem : o₁ ∈ oddEnum 1 (sumList o₁) (sumList o₁) := by
          have ⟨_, hdo, halo, _, _, _⟩ := (mem_pedOuBWEnum n _).mp hp₁
          apply (mem_oddEnum _ _ _ _).mpr
          refine ⟨rfl, ?_, halo⟩
          cases o₁ with | nil => trivial | cons a tl => exact ⟨by simp, hdo.2⟩
        have ho₂_mem : o₂ ∈ oddEnum 1 (sumList o₂) (sumList o₂) := by
          have ⟨_, hdo, halo, _, _, _⟩ := (mem_pedOuBWEnum n _).mp hp₂
          apply (mem_oddEnum _ _ _ _).mpr
          refine ⟨rfl, ?_, halo⟩
          cases o₂ with | nil => trivial | cons a tl => exact ⟨by simp, hdo.2⟩
        have ho12 : o₁ = o₂ := by
          rw [← glaisherInv_glaisher ho₁_mem, ← glaisherInv_glaisher ho₂_mem, hg12]
        subst ho12; rfl

theorem psi2_mem_and_inj {n : Nat} :
    (∀ p ∈ pedOuBWEnum n, (match p.2 with | e1 :: _ => 12 ≤ e1 | [] => False) →
      psi2 p ∈ distinctEnum (n - 4) (n - 4) ∧ 1 ∉ psi2 p) ∧
    (∀ p₁ ∈ pedOuBWEnum n, ∀ p₂ ∈ pedOuBWEnum n,
      (match p₁.2 with | e1 :: _ => 12 ≤ e1 | [] => False) →
      (match p₂.2 with | e1 :: _ => 12 ≤ e1 | [] => False) →
      psi2 p₁ = psi2 p₂ → p₁ = p₂) := by
  have hcore : ∀ p ∈ pedOuBWEnum n, ∀ e1 tail, p.2 = e1 :: tail → 12 ≤ e1 →
      psi2 p ∈ distinctEnum (n - 4) (n - 4) ∧ 1 ∉ psi2 p ∧
      secondSmallestOdd (psi2 p) = e1 - 7 ∧
      (psi2 p).filter (fun x => x < e1 && x % 2 == 0) = tail ∧
      (psi2 p).filter (fun x => e1 < x) = glaisher p.1 := by
    intro ⟨odds, evs⟩ hp e1 tail hevs he1
    dsimp only at hevs; subst hevs
    have ⟨hsum, hdo, halo, hde, hale, hsep⟩ := (mem_pedOuBWEnum n _).mp hp
    have hO_mem : odds ∈ oddEnum (e1 + 1) (sumList odds) (sumList odds) := by
      apply (mem_oddEnum _ _ _ _).mpr
      refine ⟨rfl, ?_, fun o ho => ⟨by have := hsep o ho e1 (List.mem_cons_self ..); omega, (halo o ho).2⟩⟩
      cases odds with
      | nil => trivial
      | cons o tl => exact ⟨by simp, hdo.2⟩
    have ⟨hG_mem, hG_ge⟩ := glaisher_mem_distinctEnum hO_mem
    have ⟨hG_sum, hG_sd, hG_pos⟩ := (mem_distinctEnum _ _ _).mp hG_mem
    have hnd_G : Nodup (glaisher odds) := by
      have haux : ∀ (b : Nat) (L : List Nat), StrictDesc b L → Nodup L := by
        intro b L hL
        induction L generalizing b with
        | nil => trivial
        | cons a tl ih => exact ⟨fun h => by have := hL.2.1 a h; omega, ih a hL.2.2⟩
      exact haux _ _ hG_sd
    have hnd_tail : Nodup tail := by
      have haux : ∀ (b : Nat) (L : List Nat), StrictDesc b L → Nodup L := by
        intro b L hL
        induction L generalizing b with
        | nil => trivial
        | cons a tl ih => exact ⟨fun h => by have := hL.2.1 a h; omega, ih a hL.2.2⟩
      exact haux _ _ hde.2.2
    have htail_ev : ∀ t ∈ tail, 2 ≤ t ∧ t % 2 = 0 ∧ t < e1 := fun t ht =>
      ⟨(hale t (List.mem_cons_of_mem e1 ht)).1, (hale t (List.mem_cons_of_mem e1 ht)).2, hde.2.1 t ht⟩
    have h1_ev : e1 % 2 = 0 := (hale e1 (List.mem_cons_self ..)).2
    let raw := glaisher odds ++ (e1 - 7) :: tail ++ [3]
    have hnd_raw : Nodup raw := by
      apply nodup_append
      · apply nodup_append hnd_G
        · refine ⟨?_, hnd_tail⟩
          intro hm; have := (htail_ev (e1 - 7) hm).2.1; omega
        · intro x hxG hx2
          have hx_ge : e1 + 1 ≤ x := hG_ge x hxG
          cases hx2 with
          | head => omega
          | tail _ ht => have := (htail_ev x ht).2.2; omega
      · simp [Nodup]
      · intro x hx h3
        simp only [List.mem_singleton] at h3; subst h3
        rcases List.mem_append.mp hx with hxG | hx2
        · have := hG_ge 3 hxG; omega
        · rcases List.mem_cons.mp hx2 with h_eq | ht
          · omega
          · have := (htail_ev 3 ht).2.1; omega
    have hsum_raw : sumList (psi2 (odds, e1 :: tail)) = n - 4 := by
      simp only [psi2, sumList_sortDesc, sumList_append, sumList_cons, sumList_nil, hG_sum]
      simp only [sumList_cons] at hsum
      omega
    have hsd_psi : StrictDesc (n - 4) (psi2 (odds, e1 :: tail)) := by
      apply strictDesc_sortDesc hnd_raw
      intro x hx
      have hx' : x ∈ psi2 (odds, e1 :: tail) := (mem_sortDesc x raw).mpr hx
      have := mem_le_sumList hx'
      omega
    have hpos_psi : ∀ x ∈ psi2 (odds, e1 :: tail), 1 ≤ x := by
      intro x hx
      rw [psi2, mem_sortDesc] at hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with hxG | hx2
        · exact hG_pos x hxG
        · cases hx2 with
          | head => omega
          | tail _ ht => have := (htail_ev x ht).1; omega
      · simp at h; omega
    have hmem_dist : psi2 (odds, e1 :: tail) ∈ distinctEnum (n - 4) (n - 4) :=
      (mem_distinctEnum _ _ _).mpr ⟨hsum_raw, hsd_psi, hpos_psi⟩
    have h1_not : 1 ∉ psi2 (odds, e1 :: tail) := by
      rw [psi2, mem_sortDesc]
      intro h1
      rcases List.mem_append.mp h1 with h | h
      · rcases List.mem_append.mp h with hxG | hx2
        · have := hG_ge 1 hxG; omega
        · rcases List.mem_cons.mp hx2 with h_eq | ht
          · omega
          · have := (htail_ev 1 ht).1; omega
      · simp at h
    have h3_in : 3 ∈ psi2 (odds, e1 :: tail) := by
      rw [psi2, mem_sortDesc]; simp
    have he17_in : e1 - 7 ∈ psi2 (odds, e1 :: tail) := by
      rw [psi2, mem_sortDesc]; simp
    have hsec : secondSmallestOdd (psi2 (odds, e1 :: tail)) = e1 - 7 := by
      apply secondSmallestOdd_eq hsd_psi (by omega) ⟨h3_in, rfl⟩ ⟨he17_in, by omega⟩
      intro x hx hxodd
      rw [psi2, mem_sortDesc] at hx
      rcases List.mem_append.mp hx with h | h
      · rcases List.mem_append.mp h with hxG | hx2
        · right; have := hG_ge x hxG; omega
        · cases hx2 with
          | head => right; exact Nat.le_refl _
          | tail _ ht => have := (htail_ev x ht).2.1; omega
      · left; simp at h; exact h
    have hfilt_tail : (psi2 (odds, e1 :: tail)).filter (fun x => x < e1 && x % 2 == 0) = tail := by
      apply strictDesc_eq_of_mem_iff (strictDesc_filter _ hsd_psi) hde.2.2
      intro x
      simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, psi2, mem_sortDesc]
      constructor
      · rintro ⟨hx, hlt, hev⟩
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with hxG | hx2
          · have := hG_ge x hxG; omega
          · cases hx2 with
            | head => omega
            | tail _ ht => exact ht
        · simp at h; omega
      · intro ht
        have ⟨_, hev, hlt⟩ := htail_ev x ht
        exact ⟨by simp [ht], hlt, hev⟩
    have hfilt_G : (psi2 (odds, e1 :: tail)).filter (fun x => e1 < x) = glaisher odds := by
      apply strictDesc_eq_of_mem_iff (strictDesc_filter _ hsd_psi) hG_sd
      intro x
      simp only [List.mem_filter, decide_eq_true_eq, psi2, mem_sortDesc]
      constructor
      · rintro ⟨hx, hgt⟩
        rcases List.mem_append.mp hx with h | h
        · rcases List.mem_append.mp h with hxG | hx2
          · exact hxG
          · cases hx2 with
            | head => omega
            | tail _ ht => have := (htail_ev x ht).2.2; omega
        · simp at h; omega
      · intro hxG
        have := hG_ge x hxG
        exact ⟨by simp [hxG], by omega⟩
    exact ⟨hmem_dist, h1_not, hsec, hfilt_tail, hfilt_G⟩
  constructor
  · intro ⟨odds, evs⟩ hp
    cases evs with
    | nil => intro hf; cases hf
    | cons e1 tail =>
      intro he1
      have ⟨h1, h2, _, _, _⟩ := hcore (odds, e1 :: tail) hp e1 tail rfl he1
      exact ⟨h1, h2⟩
  · intro ⟨o₁, ev₁⟩ hp₁ ⟨o₂, ev₂⟩ hp₂ hge₁ hge₂ heq
    cases ev₁ with
    | nil => cases hge₁
    | cons e₁ t₁ =>
      cases ev₂ with
      | nil => cases hge₂
      | cons e₂ t₂ =>
        have ⟨_, _, hs₁, ht₁, hg₁⟩ := hcore (o₁, e₁ :: t₁) hp₁ e₁ t₁ rfl hge₁
        have ⟨_, _, hs₂, ht₂, hg₂⟩ := hcore (o₂, e₂ :: t₂) hp₂ e₂ t₂ rfl hge₂
        have he12 : e₁ = e₂ := by
          have : secondSmallestOdd (psi2 (o₁, e₁ :: t₁)) = secondSmallestOdd (psi2 (o₂, e₂ :: t₂)) :=
            congrArg secondSmallestOdd heq
          omega
        subst he12
        have ht12 : t₁ = t₂ := by rw [← ht₁, ← ht₂, heq]
        subst ht12
        have hg12 : glaisher o₁ = glaisher o₂ := by rw [← hg₁, ← hg₂, heq]
        have ho₁_mem : o₁ ∈ oddEnum 1 (sumList o₁) (sumList o₁) := by
          have ⟨_, hdo, halo, _, _, _⟩ := (mem_pedOuBWEnum n _).mp hp₁
          apply (mem_oddEnum _ _ _ _).mpr
          refine ⟨rfl, ?_, halo⟩
          cases o₁ with | nil => trivial | cons a tl => exact ⟨by simp, hdo.2⟩
        have ho₂_mem : o₂ ∈ oddEnum 1 (sumList o₂) (sumList o₂) := by
          have ⟨_, hdo, halo, _, _, _⟩ := (mem_pedOuBWEnum n _).mp hp₂
          apply (mem_oddEnum _ _ _ _).mpr
          refine ⟨rfl, ?_, halo⟩
          cases o₂ with | nil => trivial | cons a tl => exact ⟨by simp, hdo.2⟩
        have ho12 : o₁ = o₂ := by
          rw [← glaisherInv_glaisher ho₁_mem, ← glaisherInv_glaisher ho₂_mem, hg12]
        subst ho12; rfl

/-- Helper: count of `p ∈ pedOuBWEnum n` with a fixed `evs` is bounded by `p_o_ge minO (n - sumList evs)`. -/
theorem pedFixedEvs_le (n : Nat) (evs : List Nat) (minO : Nat)
    (hmin : match evs with | [] => minO = 1 | e :: _ => minO = e + 1) :
    ((pedOuBWEnum n).filter (fun p => p.2 == evs)).length ≤ p_o_ge minO (n - sumList evs) := by
  apply length_le_of_inj_nodup Prod.fst (nodup_filter _ (nodup_pedOuBWEnum n))
  · intro ⟨odds, evs'⟩ hp
    have ⟨hmem, heq⟩ := List.mem_filter.mp hp
    have hevs : evs' = evs := beq_iff_eq.mp heq
    subst evs'
    have ⟨hsum, hdo, halo, _, _, hsep⟩ := (mem_pedOuBWEnum n _).mp hmem
    apply (mem_oddEnum minO (n - sumList evs) (n - sumList evs) odds).mpr
    refine ⟨by omega, ?_, ?_⟩
    · cases odds with
      | nil => trivial
      | cons o tl => exact ⟨by simp at hsum; omega, hdo.2⟩
    · intro o ho
      cases evs with
      | nil => subst hmin; exact halo o ho
      | cons e tl =>
        subst hmin
        have hlt := hsep o ho e (List.mem_cons_self ..)
        exact ⟨by omega, (halo o ho).2⟩
  · intro ⟨o₁, ev₁⟩ h₁ ⟨o₂, ev₂⟩ h₂ ho
    dsimp only at ho
    have he₁ : ev₁ = evs := beq_iff_eq.mp (List.mem_filter.mp h₁).2
    have he₂ : ev₂ = evs := beq_iff_eq.mp (List.mem_filter.mp h₂).2
    subst ho; subst ev₁; subst ev₂; rfl

/-- Helper: if every `p ∈ L` has `p.2 ∈ cand`, then `L.length ≤ ∑_{e ∈ cand} (L.filter (·.2 == e)).length`. -/
theorem length_le_sum_by_snd {L : List (List Nat × List Nat)} {cand : List (List Nat)}
    (hnd : Nodup L)
    (hcov : ∀ p ∈ L, p.2 ∈ cand) :
    L.length ≤ sumList (cand.map (fun e => (L.filter (fun p => p.2 == e)).length)) := by
  have hsub : ∀ p ∈ L, p ∈ cand.flatMap (fun e => L.filter (fun p => p.2 == e)) := by
    intro p hp
    exact List.mem_flatMap.mpr ⟨p.2, hcov p hp, List.mem_filter.mpr ⟨hp, beq_iff_eq.mpr rfl⟩⟩
  have hle := length_le_of_subset_nodup hnd hsub
  rwa [length_flatMap_sum] at hle

/-- Classify `evs` of `p ∈ pedOuBWEnum n` with `evs = e1 :: tail` for `e1 ∈ {2, 4, 6, 8, 10}`. -/
theorem evs_sub_2 {n : Nat} {evs : List Nat}
    (hsd : StrictDesc n evs) (hev : ∀ e ∈ evs, 2 ≤ e ∧ e % 2 = 0)
    (hh : evs.head? = some 2) : evs ∈ [[2]] := by
  cases evs with
  | nil => simp at hh
  | cons e tl =>
    simp at hh; subst hh
    cases tl with
    | nil => simp
    | cons b _ =>
      have h1 := hsd.2.1 b (List.mem_cons_self ..)
      have h2 := (hev b (List.mem_cons_of_mem 2 (List.mem_cons_self ..))).1
      omega

theorem evs_sub_4 {n : Nat} {evs : List Nat}
    (hsd : StrictDesc n evs) (hev : ∀ e ∈ evs, 2 ≤ e ∧ e % 2 = 0)
    (hh : evs.head? = some 4) : evs ∈ [[4], [4, 2]] := by
  cases evs with
  | nil => simp at hh
  | cons e tl =>
    simp at hh; subst hh
    cases tl with
    | nil => simp
    | cons b tl' =>
      have h1 := hsd.2.1 b (List.mem_cons_self ..)
      have h2 := hev b (List.mem_cons_of_mem 4 (List.mem_cons_self ..))
      have hb : b = 2 := by omega
      subst hb
      cases tl' with
      | nil => simp
      | cons c _ =>
        have h3 := hsd.2.2.2.1 c (List.mem_cons_self ..)
        have h4 := (hev c (List.mem_cons_of_mem 4 (List.mem_cons_of_mem 2 (List.mem_cons_self ..)))).1
        omega

theorem evs_sub_6 {n : Nat} {evs : List Nat}
    (hsd : StrictDesc n evs) (hev : ∀ e ∈ evs, 2 ≤ e ∧ e % 2 = 0)
    (hh : evs.head? = some 6) : evs ∈ [[6], [6, 2], [6, 4], [6, 4, 2]] := by
  cases evs with
  | nil => simp at hh
  | cons e tl =>
    simp at hh; subst hh
    cases tl with
    | nil => simp
    | cons b tl' =>
      have h1 := hsd.2.1 b (List.mem_cons_self ..)
      have h2 := hev b (List.mem_cons_of_mem 6 (List.mem_cons_self ..))
      have hbc : b = 2 ∨ b = 4 := by omega
      rcases hbc with rfl | rfl
      · have htl := evs_sub_2 (n := 6) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 6 hx)) rfl
        simp at htl; simp [htl]
      · have htl := evs_sub_4 (n := 6) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 6 hx)) rfl
        simp at htl
        rcases htl with h | h <;> simp [h]

theorem evs_sub_8 {n : Nat} {evs : List Nat}
    (hsd : StrictDesc n evs) (hev : ∀ e ∈ evs, 2 ≤ e ∧ e % 2 = 0)
    (hh : evs.head? = some 8) :
    evs ∈ [[8], [8, 2], [8, 4], [8, 4, 2], [8, 6], [8, 6, 2], [8, 6, 4], [8, 6, 4, 2]] := by
  cases evs with
  | nil => simp at hh
  | cons e tl =>
    simp at hh; subst hh
    cases tl with
    | nil => simp
    | cons b tl' =>
      have h1 := hsd.2.1 b (List.mem_cons_self ..)
      have h2 := hev b (List.mem_cons_of_mem 8 (List.mem_cons_self ..))
      have hbc : b = 2 ∨ b = 4 ∨ b = 6 := by omega
      rcases hbc with rfl | rfl | rfl
      · have htl := evs_sub_2 (n := 8) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 8 hx)) rfl
        simp at htl; simp [htl]
      · have htl := evs_sub_4 (n := 8) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 8 hx)) rfl
        simp at htl; rcases htl with h | h <;> simp [h]
      · have htl := evs_sub_6 (n := 8) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 8 hx)) rfl
        simp at htl; rcases htl with h | h | h | h <;> simp [h]

theorem evs_sub_10 {n : Nat} {evs : List Nat}
    (hsd : StrictDesc n evs) (hev : ∀ e ∈ evs, 2 ≤ e ∧ e % 2 = 0)
    (hh : evs.head? = some 10) :
    evs ∈ [[10], [10, 2], [10, 4], [10, 4, 2], [10, 6], [10, 6, 2], [10, 6, 4], [10, 6, 4, 2],
           [10, 8], [10, 8, 2], [10, 8, 4], [10, 8, 4, 2], [10, 8, 6], [10, 8, 6, 2],
           [10, 8, 6, 4], [10, 8, 6, 4, 2]] := by
  cases evs with
  | nil => simp at hh
  | cons e tl =>
    simp at hh; subst hh
    cases tl with
    | nil => simp
    | cons b tl' =>
      have h1 := hsd.2.1 b (List.mem_cons_self ..)
      have h2 := hev b (List.mem_cons_of_mem 10 (List.mem_cons_self ..))
      have hbc : b = 2 ∨ b = 4 ∨ b = 6 ∨ b = 8 := by omega
      rcases hbc with rfl | rfl | rfl | rfl
      · have htl := evs_sub_2 (n := 10) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 10 hx)) rfl
        simp at htl; simp [htl]
      · have htl := evs_sub_4 (n := 10) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 10 hx)) rfl
        simp at htl; rcases htl with h | h <;> simp [h]
      · have htl := evs_sub_6 (n := 10) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 10 hx)) rfl
        simp at htl; rcases htl with h | h | h | h <;> simp [h]
      · have htl := evs_sub_8 (n := 10) hsd.2.2 (fun x hx => hev x (List.mem_cons_of_mem 10 hx)) rfl
        simp at htl
        rcases htl with h | h | h | h | h | h | h | h <;> simp [h]

/-- Master upper bound on `2 * p_ed_ou_BW n` using `Ψ₁` and `Ψ₂`. -/
theorem two_ped_upper (n : Nat) :
    2 * p_ed_ou_BW n + p_o_ge 3 n + n % 2 ≤ 2 * p_o n + p_o (n - 4) + R n := by
  let L := pedOuBWEnum n
  have hndL : Nodup L := nodup_pedOuBWEnum n
  let L0 := L.filter (fun p => p.2.isEmpty)
  let L2 := L.filter (fun p => p.2.head? == some 2)
  let L4 := L.filter (fun p => p.2.head? == some 4)
  let L6 := L.filter (fun p => p.2.head? == some 6)
  let L8 := L.filter (fun p => p.2.head? == some 8)
  let L10 := L.filter (fun p => p.2.head? == some 10)
  let Lge8 := L.filter (fun p => match p.2 with | e1 :: _ => decide (8 ≤ e1) | [] => false)
  let Lge12 := L.filter (fun p => match p.2 with | e1 :: _ => decide (12 ≤ e1) | [] => false)
  have hpart1 : L.length ≤ L0.length + L2.length + L4.length + L6.length + Lge8.length := by
    have hsub : ∀ p ∈ L, p ∈ L0 ++ L2 ++ L4 ++ L6 ++ Lge8 := by
      intro ⟨odds, evs⟩ hp
      have ⟨_, _, _, _, hale, _⟩ := (mem_pedOuBWEnum n _).mp hp
      cases evs with
      | nil =>
        simp only [List.mem_append]; left; left; left; left
        exact List.mem_filter.mpr ⟨hp, rfl⟩
      | cons e1 tl =>
        have he := hale e1 (List.mem_cons_self ..)
        by_cases h8 : 8 ≤ e1
        · simp only [List.mem_append]; right
          exact List.mem_filter.mpr ⟨hp, decide_eq_true h8⟩
        · have hcase : e1 = 2 ∨ e1 = 4 ∨ e1 = 6 := by omega
          rcases hcase with rfl | rfl | rfl
          · simp only [List.mem_append]; left; left; left; right
            exact List.mem_filter.mpr ⟨hp, rfl⟩
          · simp only [List.mem_append]; left; left; right
            exact List.mem_filter.mpr ⟨hp, rfl⟩
          · simp only [List.mem_append]; left; right
            exact List.mem_filter.mpr ⟨hp, rfl⟩
    have hle := length_le_of_subset_nodup hndL hsub
    simp only [List.length_append] at hle
    omega
  have hpart2 : Lge8.length ≤ L8.length + L10.length + Lge12.length := by
    have hsub : ∀ p ∈ Lge8, p ∈ L8 ++ L10 ++ Lge12 := by
      intro ⟨odds, evs⟩ hp
      have ⟨hmem, hge⟩ := List.mem_filter.mp hp
      have ⟨_, _, _, _, hale, _⟩ := (mem_pedOuBWEnum n _).mp hmem
      cases evs with
      | nil => simp at hge
      | cons e1 tl =>
        have h8 : 8 ≤ e1 := of_decide_eq_true hge
        have he := hale e1 (List.mem_cons_self ..)
        by_cases h12 : 12 ≤ e1
        · simp only [List.mem_append]; right
          exact List.mem_filter.mpr ⟨hmem, decide_eq_true h12⟩
        · have hcase : e1 = 8 ∨ e1 = 10 := by omega
          rcases hcase with rfl | rfl
          · simp only [List.mem_append]; left; left
            exact List.mem_filter.mpr ⟨hmem, rfl⟩
          · simp only [List.mem_append]; left; right
            exact List.mem_filter.mpr ⟨hmem, rfl⟩
    have hle := length_le_of_subset_nodup (nodup_filter _ hndL) hsub
    simp only [List.length_append] at hle
    omega
  have hinj_bound : Lge8.length + Lge12.length ≤ p_o (n - 4) := by
    rw [← d_eq_p_o (n - 4)]
    apply length_add_le_of_disjoint_inj psi1 psi2 (nodup_filter _ hndL) (nodup_filter _ hndL)
    · intro p hp
      have ⟨hm, h8⟩ := List.mem_filter.mp hp
      have h8' : match p.2 with | e1 :: _ => 8 ≤ e1 | [] => False := by
        cases h : p.2 with
        | nil => rw [h] at h8; simp at h8
        | cons e1 tl => rw [h] at h8; exact of_decide_eq_true h8
      exact (psi1_mem_and_inj.1 p hm h8').1
    · intro p hp
      have ⟨hm, h12⟩ := List.mem_filter.mp hp
      have h12' : match p.2 with | e1 :: _ => 12 ≤ e1 | [] => False := by
        cases h : p.2 with
        | nil => rw [h] at h12; simp at h12
        | cons e1 tl => rw [h] at h12; exact of_decide_eq_true h12
      exact (psi2_mem_and_inj.1 p hm h12').1
    · intro p₁ hp₁ p₂ hp₂ heq
      have ⟨hm₁, h8₁⟩ := List.mem_filter.mp hp₁
      have ⟨hm₂, h8₂⟩ := List.mem_filter.mp hp₂
      have h8₁' : match p₁.2 with | e1 :: _ => 8 ≤ e1 | [] => False := by
        cases h : p₁.2 with | nil => rw [h] at h8₁; simp at h8₁ | cons _ _ => rw [h] at h8₁; exact of_decide_eq_true h8₁
      have h8₂' : match p₂.2 with | e1 :: _ => 8 ≤ e1 | [] => False := by
        cases h : p₂.2 with | nil => rw [h] at h8₂; simp at h8₂ | cons _ _ => rw [h] at h8₂; exact of_decide_eq_true h8₂
      exact psi1_mem_and_inj.2 p₁ hm₁ p₂ hm₂ h8₁' h8₂' heq
    · intro p₁ hp₁ p₂ hp₂ heq
      have ⟨hm₁, h12₁⟩ := List.mem_filter.mp hp₁
      have ⟨hm₂, h12₂⟩ := List.mem_filter.mp hp₂
      have h12₁' : match p₁.2 with | e1 :: _ => 12 ≤ e1 | [] => False := by
        cases h : p₁.2 with | nil => rw [h] at h12₁; simp at h12₁ | cons _ _ => rw [h] at h12₁; exact of_decide_eq_true h12₁
      have h12₂' : match p₂.2 with | e1 :: _ => 12 ≤ e1 | [] => False := by
        cases h : p₂.2 with | nil => rw [h] at h12₂; simp at h12₂ | cons _ _ => rw [h] at h12₂; exact of_decide_eq_true h12₂
      exact psi2_mem_and_inj.2 p₁ hm₁ p₂ hm₂ h12₁' h12₂' heq
    · intro p₁ hp₁ p₂ hp₂ heq
      have ⟨hm₁, h8₁⟩ := List.mem_filter.mp hp₁
      have ⟨hm₂, h12₂⟩ := List.mem_filter.mp hp₂
      have h8₁' : match p₁.2 with | e1 :: _ => 8 ≤ e1 | [] => False := by
        cases h : p₁.2 with | nil => rw [h] at h8₁; simp at h8₁ | cons _ _ => rw [h] at h8₁; exact of_decide_eq_true h8₁
      have h12₂' : match p₂.2 with | e1 :: _ => 12 ≤ e1 | [] => False := by
        cases h : p₂.2 with | nil => rw [h] at h12₂; simp at h12₂ | cons _ _ => rw [h] at h12₂; exact of_decide_eq_true h12₂
      have h1_in := (psi1_mem_and_inj.1 p₁ hm₁ h8₁').2
      have h1_not := (psi2_mem_and_inj.1 p₂ hm₂ h12₂').2
      exact h1_not (heq ▸ h1_in)
  have hfilt_le : ∀ (sub : List (List Nat × List Nat)) (e : List Nat) (minO : Nat),
      (∀ p ∈ sub, p ∈ L) → Nodup sub →
      (match e with | [] => minO = 1 | e1 :: _ => minO = e1 + 1) →
      (sub.filter (fun p => p.2 == e)).length ≤ p_o_ge minO (n - sumList e) := by
    intro sub e minO hsub hnd hmin
    have h1 : (sub.filter (fun p => p.2 == e)).length ≤ (L.filter (fun p => p.2 == e)).length := by
      apply length_le_of_subset_nodup (nodup_filter _ hnd)
      intro p hp
      have ⟨hp1, hp2⟩ := List.mem_filter.mp hp
      exact List.mem_filter.mpr ⟨hsub p hp1, hp2⟩
    exact Nat.le_trans h1 (pedFixedEvs_le n e minO hmin)
  have hL0 : L0.length ≤ p_o n := by
    have h1 := length_le_sum_by_snd (L := L0) (cand := [[]]) (nodup_filter _ hndL) (by
      intro p hp
      have hp2 := (List.mem_filter.mp hp).2
      cases h : p.2 with | nil => simp | cons _ _ => simp [h] at hp2)
    have h2 := hfilt_le L0 [] 1 (fun p hp => (List.mem_filter.mp hp).1) (nodup_filter _ hndL) rfl
    simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero, Nat.sub_zero] at h1 h2
    exact Nat.le_trans h1 h2
  have hL2 : L2.length ≤ p_o_ge 3 (n - 2) := by
    have h1 := length_le_sum_by_snd (L := L2) (cand := [[2]]) (nodup_filter _ hndL) (by
      intro p hp
      have ⟨hm, hh⟩ := List.mem_filter.mp hp
      have ⟨_, _, _, hde, hale, _⟩ := (mem_pedOuBWEnum n p).mp hm
      exact evs_sub_2 hde hale (beq_iff_eq.mp hh))
    have h2 := hfilt_le L2 [2] 3 (fun p hp => (List.mem_filter.mp hp).1) (nodup_filter _ hndL) rfl
    simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero] at h1 h2
    exact Nat.le_trans h1 h2
  have hL4 : L4.length ≤ p_o_ge 5 (n - 4) + p_o_ge 5 (n - 6) := by
    have h1 := length_le_sum_by_snd (L := L4) (cand := [[4], [4, 2]]) (nodup_filter _ hndL) (by
      intro p hp
      have ⟨hm, hh⟩ := List.mem_filter.mp hp
      have ⟨_, _, _, hde, hale, _⟩ := (mem_pedOuBWEnum n p).mp hm
      exact evs_sub_4 hde hale (beq_iff_eq.mp hh))
    have ha := hfilt_le L4 [4] 5 (fun p hp => (List.mem_filter.mp hp).1) (nodup_filter _ hndL) rfl
    have hb := hfilt_le L4 [4, 2] 5 (fun p hp => (List.mem_filter.mp hp).1) (nodup_filter _ hndL) rfl
    simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero, Nat.reduceAdd] at h1 ha hb
    omega
  have hL6 : L6.length ≤ p_o_ge 7 (n - 6) + p_o_ge 7 (n - 8) + p_o_ge 7 (n - 10) + p_o_ge 7 (n - 12) := by
    have h1 := length_le_sum_by_snd (L := L6) (cand := [[6], [6, 2], [6, 4], [6, 4, 2]]) (nodup_filter _ hndL) (by
      intro p hp
      have ⟨hm, hh⟩ := List.mem_filter.mp hp
      have ⟨_, _, _, hde, hale, _⟩ := (mem_pedOuBWEnum n p).mp hm
      exact evs_sub_6 hde hale (beq_iff_eq.mp hh))
    have hf : ∀ e, e.head? = some 6 → (L6.filter (fun p => p.2 == e)).length ≤ p_o_ge 7 (n - sumList e) := by
      intro e he
      cases e with | nil => simp at he | cons a tl =>
        simp at he; subst he
        exact hfilt_le L6 (6 :: tl) 7 (fun p hp => (List.mem_filter.mp hp).1) (nodup_filter _ hndL) rfl
    have ha := hf [6] rfl
    have hb := hf [6, 2] rfl
    have hc := hf [6, 4] rfl
    have hd := hf [6, 4, 2] rfl
    simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero, Nat.reduceAdd] at h1 ha hb hc hd
    omega
  have hL8 : L8.length ≤
      p_o_ge 9 (n - 8) + p_o_ge 9 (n - 10) + p_o_ge 9 (n - 12) + 2 * p_o_ge 9 (n - 14) +
      p_o_ge 9 (n - 16) + p_o_ge 9 (n - 18) + p_o_ge 9 (n - 20) := by
    have h1 := length_le_sum_by_snd (L := L8)
      (cand := [[8], [8, 2], [8, 4], [8, 4, 2], [8, 6], [8, 6, 2], [8, 6, 4], [8, 6, 4, 2]])
      (nodup_filter _ hndL) (by
        intro p hp
        have ⟨hm, hh⟩ := List.mem_filter.mp hp
        have ⟨_, _, _, hde, hale, _⟩ := (mem_pedOuBWEnum n p).mp hm
        exact evs_sub_8 hde hale (beq_iff_eq.mp hh))
    have hf : ∀ e, e.head? = some 8 → (L8.filter (fun p => p.2 == e)).length ≤ p_o_ge 9 (n - sumList e) := by
      intro e he
      cases e with | nil => simp at he | cons a tl =>
        simp at he; subst he
        exact hfilt_le L8 (8 :: tl) 9 (fun p hp => (List.mem_filter.mp hp).1) (nodup_filter _ hndL) rfl
    have h_a := hf [8] rfl; have h_b := hf [8, 2] rfl; have h_c := hf [8, 4] rfl
    have h_d := hf [8, 4, 2] rfl; have h_e := hf [8, 6] rfl; have h_f := hf [8, 6, 2] rfl
    have h_g := hf [8, 6, 4] rfl; have h_h := hf [8, 6, 4, 2] rfl
    simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero, Nat.reduceAdd] at h1 h_a h_b h_c h_d h_e h_f h_g h_h
    omega
  have hL10 : L10.length ≤
      p_o_ge 11 (n - 10) + p_o_ge 11 (n - 12) + p_o_ge 11 (n - 14) + 2 * p_o_ge 11 (n - 16) +
      2 * p_o_ge 11 (n - 18) + 2 * p_o_ge 11 (n - 20) + 2 * p_o_ge 11 (n - 22) +
      2 * p_o_ge 11 (n - 24) + p_o_ge 11 (n - 26) + p_o_ge 11 (n - 28) + p_o_ge 11 (n - 30) := by
    have h1 := length_le_sum_by_snd (L := L10)
      (cand := [[10], [10, 2], [10, 4], [10, 4, 2], [10, 6], [10, 6, 2], [10, 6, 4], [10, 6, 4, 2],
                [10, 8], [10, 8, 2], [10, 8, 4], [10, 8, 4, 2], [10, 8, 6], [10, 8, 6, 2],
                [10, 8, 6, 4], [10, 8, 6, 4, 2]])
      (nodup_filter _ hndL) (by
        intro p hp
        have ⟨hm, hh⟩ := List.mem_filter.mp hp
        have ⟨_, _, _, hde, hale, _⟩ := (mem_pedOuBWEnum n p).mp hm
        exact evs_sub_10 hde hale (beq_iff_eq.mp hh))
    have hf : ∀ e, e.head? = some 10 → (L10.filter (fun p => p.2 == e)).length ≤ p_o_ge 11 (n - sumList e) := by
      intro e he
      cases e with | nil => simp at he | cons a tl =>
        simp at he; subst he
        exact hfilt_le L10 (10 :: tl) 11 (fun p hp => (List.mem_filter.mp hp).1) (nodup_filter _ hndL) rfl
    have h01 := hf [10] rfl; have h02 := hf [10, 2] rfl; have h03 := hf [10, 4] rfl
    have h04 := hf [10, 4, 2] rfl; have h05 := hf [10, 6] rfl; have h06 := hf [10, 6, 2] rfl
    have h07 := hf [10, 6, 4] rfl; have h08 := hf [10, 6, 4, 2] rfl
    have h09 := hf [10, 8] rfl; have h10 := hf [10, 8, 2] rfl; have h11 := hf [10, 8, 4] rfl
    have h12 := hf [10, 8, 4, 2] rfl; have h13 := hf [10, 8, 6] rfl; have h14 := hf [10, 8, 6, 2] rfl
    have h15 := hf [10, 8, 6, 4] rfl; have h16 := hf [10, 8, 6, 4, 2] rfl
    simp only [List.map_cons, List.map_nil, sumList_cons, sumList_nil, Nat.add_zero, Nat.reduceAdd] at h1 h01 h02 h03 h04 h05 h06 h07 h08 h09 h10 h11 h12 h13 h14 h15 h16
    omega
  have hdef : p_ed_ou_BW n = L.length := rfl
  unfold R
  omega

/-- Reduction for Regime 1b (`n ≥ 42`, using pools `t = 3, 4, 5, 6`). -/
theorem main_reduction_42 {n : Nat} (hn : 42 ≤ n)
    (hgt : R n < p_o (n - 12) + p_o (n - 20) + p_o (n - 30) + p_o (n - 42)) :
    2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  have hlow := p_ou_ed_BW_lower_42 hn
  have hup := two_ped_upper n
  have hrec := p_o_rec n (by omega)
  omega

/-- Reduction for Regimes 2 and 3 (`n ≥ 72`, using pools `t = 3..8`). -/
theorem main_reduction_72 {n : Nat} (hn : 72 ≤ n)
    (hgt : R n < p_o (n - 12) + p_o (n - 20) + p_o (n - 30) + p_o (n - 42) +
                 p_o (n - 56) + p_o (n - 72)) :
    2 * p_ed_ou_BW n < p_ou_ed_BW n := by
  have hlow := p_ou_ed_BW_lower_72 hn
  have hup := two_ped_upper n
  have hrec := p_o_rec n (by omega)
  omega

end AlanaziParityPartitions
