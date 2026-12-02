namespace ZakerBMonotoneGrundy

/-- Explicit elementary upper bound for 2-color Ramsey numbers: `R(a, b) ≤ ramseyBound a b`. -/
def ramseyBound : Nat → Nat → Nat
  | 0, _ => 0
  | _, 0 => 0
  | 1, _ => 1
  | _, 1 => 1
  | a + 2, b + 2 => ramseyBound (a + 1) (b + 2) + ramseyBound (a + 2) (b + 1)

theorem ramseyBound_pos {a b : Nat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ ramseyBound a b := by
  match a, b with
  | 0, _ => omega
  | _, 0 => omega
  | 1, _ + 1 => simp [ramseyBound]
  | _ + 2, 1 => simp [ramseyBound]
  | a + 2, b + 2 =>
    simp only [ramseyBound]
    have h1 := ramseyBound_pos (a := a + 1) (b := b + 2) (by omega) (by omega)
    omega

/-- Partition a list into elements satisfying `P` and elements not satisfying `P`
    (classically, without requiring decidability of `P`). -/
theorem list_partition_sublists {α : Type} (P : α → Prop) (l : List α) :
    ∃ lYes lNo : List α,
      List.Sublist lYes l ∧
      List.Sublist lNo l ∧
      (∀ x ∈ lYes, P x) ∧
      (∀ x ∈ lNo, ¬P x) ∧
      lYes.length + lNo.length = l.length := by
  induction l with
  | nil =>
    exact ⟨[], [], List.Sublist.slnil, List.Sublist.slnil,
           fun _ h => absurd h (List.not_mem_nil),
           fun _ h => absurd h (List.not_mem_nil), rfl⟩
  | cons x xs ih =>
    obtain ⟨lYes, lNo, hSubY, hSubN, hY, hN, hLen⟩ := ih
    by_cases hx : P x
    · refine ⟨x :: lYes, lNo, List.Sublist.cons_cons x hSubY, List.Sublist.cons x hSubN, ?_, hN, ?_⟩
      · intro y hy
        cases List.mem_cons.mp hy with
        | inl heq => subst heq; exact hx
        | inr hmem => exact hY y hmem
      · simp only [List.length_cons]; omega
    · refine ⟨lYes, x :: lNo, List.Sublist.cons x hSubY, List.Sublist.cons_cons x hSubN, hY, ?_, ?_⟩
      · intro y hy
        cases List.mem_cons.mp hy with
        | inl heq => subst heq; exact hx
        | inr hmem => exact hN y hmem
      · simp only [List.length_cons]; omega

/-- Ordered-list finite 2-color Ramsey's theorem:
    For any list `L` of length at least `ramseyBound a b` and any binary relation `P`,
    either `L` has a sublist of length `a` pairwise satisfying `P` (in list order),
    or a sublist of length `b` pairwise satisfying `¬P` (in list order). -/
theorem ramsey_ordered {α : Type} (P : α → α → Prop) :
    ∀ (s : Nat) (a b : Nat), a + b = s →
      ∀ (L : List α), ramseyBound a b ≤ L.length →
        (∃ A : List α, List.Sublist A L ∧ A.length = a ∧ A.Pairwise P) ∨
        (∃ B : List α, List.Sublist B L ∧ B.length = b ∧ B.Pairwise (fun x y => ¬P x y)) := by
  intro s
  induction s with
  | zero =>
    intro a b hab L _
    have ha : a = 0 := by omega
    subst ha
    exact Or.inl ⟨[], List.nil_sublist L, rfl, List.Pairwise.nil⟩
  | succ s ih =>
    intro a b hab L hlen
    match a, b with
    | 0, _ =>
      exact Or.inl ⟨[], List.nil_sublist L, rfl, List.Pairwise.nil⟩
    | _, 0 =>
      exact Or.inr ⟨[], List.nil_sublist L, rfl, List.Pairwise.nil⟩
    | 1, _ + 1 =>
      cases L with
      | nil => simp [ramseyBound] at hlen
      | cons x xs =>
        exact Or.inl ⟨[x], List.Sublist.cons_cons x (List.nil_sublist xs), rfl,
                      List.pairwise_singleton P x⟩
    | _ + 2, 1 =>
      cases L with
      | nil => simp [ramseyBound] at hlen
      | cons x xs =>
        exact Or.inr ⟨[x], List.Sublist.cons_cons x (List.nil_sublist xs), rfl,
                      List.pairwise_singleton _ x⟩
    | a + 2, b + 2 =>
      cases L with
      | nil =>
        have hpos := ramseyBound_pos (a := a + 2) (b := b + 2) (by omega) (by omega)
        simp at hlen
        omega
      | cons x xs =>
        simp only [ramseyBound, List.length_cons] at hlen
        obtain ⟨lYes, lNo, hSubY, hSubN, hY, hN, hLenSplit⟩ :=
          list_partition_sublists (fun y => P x y) xs
        by_cases hYbig : ramseyBound (a + 1) (b + 2) ≤ lYes.length
        · have hrec := ih (a + 1) (b + 2) (by omega) lYes hYbig
          cases hrec with
          | inl hA =>
            obtain ⟨A, hSubA, hLenA, hPairA⟩ := hA
            left
            refine ⟨x :: A, List.Sublist.cons_cons x (hSubA.trans hSubY), ?_, ?_⟩
            · simp [hLenA]
            · exact List.Pairwise.cons (fun y hy => hY y (hSubA.subset hy)) hPairA
          | inr hB =>
            obtain ⟨B, hSubB, hLenB, hPairB⟩ := hB
            right
            exact ⟨B, List.Sublist.cons x (hSubB.trans hSubY), hLenB, hPairB⟩
        · have hNbig : ramseyBound (a + 2) (b + 1) ≤ lNo.length := by omega
          have hrec := ih (a + 2) (b + 1) (by omega) lNo hNbig
          cases hrec with
          | inl hA =>
            obtain ⟨A, hSubA, hLenA, hPairA⟩ := hA
            left
            exact ⟨A, List.Sublist.cons x (hSubA.trans hSubN), hLenA, hPairA⟩
          | inr hB =>
            obtain ⟨B, hSubB, hLenB, hPairB⟩ := hB
            right
            refine ⟨x :: B, List.Sublist.cons_cons x (hSubB.trans hSubN), ?_, ?_⟩
            · simp [hLenB]
            · exact List.Pairwise.cons (fun y hy => hN y (hSubB.subset hy)) hPairB

/-- Direct wrapper for `ramsey_ordered` without passing the sum parameter `s`. -/
theorem ramsey_list {α : Type} (P : α → α → Prop) (a b : Nat) (L : List α)
    (hlen : ramseyBound a b ≤ L.length) :
    (∃ A : List α, List.Sublist A L ∧ A.length = a ∧ A.Pairwise P) ∨
    (∃ B : List α, List.Sublist B L ∧ B.length = b ∧ B.Pairwise (fun x y => ¬P x y)) :=
  ramsey_ordered P (a + b) a b rfl L hlen

end ZakerBMonotoneGrundy
