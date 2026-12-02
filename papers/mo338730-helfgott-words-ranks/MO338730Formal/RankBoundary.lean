import MO338730Formal.ChordDiagram

/-!
# Kernel Cardinality Bound and End-to-End Boundary Theorem

Pure Lean 4.36.0 (zero Mathlib) proof of:
1. `rankLe_ker_card_bound`: If `A : Fin n → Fin n → Bool` satisfies `rankLe A s`,
   then `2 ^ n ≤ 2 ^ s * |ker A|`.
2. `helfgott_mo338730_boundary_theorem`: End-to-end combination of Theorem 1
   (`offDiagRankLe_implies_diag_rankLe`), `countBetween_mod_two` (`A'(w) mod 2 = M(w)`),
   `rankLe_ker_card_bound`, and Theorem 2 (`kerToColoring` / `coloringToKer` bijection):
   For any `w : ChordDiagram n` whose `A'(w) mod 2` has off-diagonal `F₂`-rank `≤ r`,
   there exists a twist vector `d : Fin n → Bool` and a nodup list of at least
   `2 ^ (n - 3 * r)` distinct normalized boundary colorings `IsBoundaryColoring w d`
   (specifically `2 ^ n ≤ 2 ^ (3 * r) * |BoundaryColorings(w, d)|`, hence if `(w, d)`
   has `b` boundary components with `2 ^ (b - 1)` normalized colorings, then
   `n + 1 ≤ b + 3 * r`, i.e., Euler genus `n + 1 - b ≤ 3 * r`).
-/

namespace MO338730Formal

/-- Dot product of two `F₂` vectors `u, v : Fin n → Bool`. -/
def dotF2 {n : Nat} (u v : Fin n → Bool) : Bool :=
  xorList ((List.finRange n).map fun j => u j && v j)

theorem dotF2_xor_right {n : Nat} (u x y : Fin n → Bool) :
    dotF2 u (vecXor x y) = xor (dotF2 u x) (dotF2 u y) := by
  unfold dotF2 vecXor
  have hmap : ((List.finRange n).map fun j => u j && xor (x j) (y j)) =
              ((List.finRange n).map fun j => xor (u j && x j) (u j && y j)) := by
    apply List.map_congr_left
    intro j _
    cases u j <;> cases x j <;> cases y j <;> rfl
  rw [hmap, xorList_map_xor]

theorem dotF2_xor_left {n : Nat} (u v x : Fin n → Bool) :
    dotF2 (vecXor u v) x = xor (dotF2 u x) (dotF2 v x) := by
  unfold dotF2 vecXor
  have hmap : ((List.finRange n).map fun j => xor (u j) (v j) && x j) =
              ((List.finRange n).map fun j => xor (u j && x j) (v j && x j)) := by
    apply List.map_congr_left
    intro j _
    cases u j <;> cases v j <;> cases x j <;> rfl
  rw [hmap, xorList_map_xor]

theorem dotF2_zero_left {n : Nat} (x : Fin n → Bool) :
    dotF2 (vecZero n) x = false := by
  unfold dotF2 vecZero
  apply xorList_all_false
  intro b hb
  rw [List.mem_map] at hb
  rcases hb with ⟨_, _, rfl⟩
  rfl

/-- Projection of `x : Fin n → Bool` onto a list of basis vectors `B`. -/
def projB {n : Nat} (B : List (Fin n → Bool)) (x : Fin n → Bool) : List Bool :=
  B.map fun b => dotF2 b x

theorem dotF2_linComb_eq_false {n : Nat} (x : Fin n → Bool) :
    ∀ (pairs : List (Bool × (Fin n → Bool))),
      (∀ p ∈ pairs, dotF2 p.2 x = false) →
      dotF2 (linComb pairs) x = false
  | [], _ => dotF2_zero_left x
  | (c, v) :: rest, h => by
    have hv : dotF2 v x = false := h (c, v) (List.Mem.head _)
    have hrest : dotF2 (linComb rest) x = false :=
      dotF2_linComb_eq_false x rest (fun p hp => h p (List.Mem.tail _ hp))
    cases c
    · simp only [linComb, Bool.false_eq_true, ite_false]
      exact hrest
    · simp only [linComb, ite_true]
      rw [dotF2_xor_left, hv, hrest]
      rfl

/-- If `projB B x = projB B y` and `rankLe A` via `B`, then `vecXor x y ∈ ker A`. -/
theorem vecXor_in_ker_of_projB_eq {n : Nat} (A : Fin n → Fin n → Bool)
    (B : List (Fin n → Bool)) (hspan : ∀ i : Fin n, inSpan B (A i))
    (x y : Fin n → Bool) (heq : projB B x = projB B y) :
    matVec A (vecXor x y) = vecZero n := by
  have hBzero : ∀ b ∈ B, dotF2 b (vecXor x y) = false := by
    intro b hb
    rw [dotF2_xor_right]
    have hdot : dotF2 b x = dotF2 b y := map_eq_at_mem hb heq
    rw [hdot, xor_self_b]
  funext i
  change dotF2 (A i) (vecXor x y) = false
  rcases hspan i with ⟨cs, _, hAi⟩
  rw [hAi]
  apply dotF2_linComb_eq_false
  intro p hp
  exact hBzero p.2 (List.of_mem_zip hp).2

/-- Convert a list of `n` booleans to a vector `Fin n → Bool`. -/
def listToVec (n : Nat) (l : List Bool) : Fin n → Bool :=
  fun i => l.getD i.val false

/-- Convert a vector `Fin n → Bool` to a list of `n` booleans. -/
def vecToList {n : Nat} (v : Fin n → Bool) : List Bool :=
  (List.finRange n).map v

theorem vecToList_length {n : Nat} (v : Fin n → Bool) : (vecToList v).length = n := by
  simp [vecToList]

theorem listToVec_vecToList {n : Nat} (v : Fin n → Bool) : listToVec n (vecToList v) = v := by
  funext i
  unfold listToVec vecToList
  rw [List.getD_eq_getElem?_getD]
  have hlt : i.val < ((List.finRange n).map v).length := by simp [i.isLt]
  rw [List.getElem?_eq_getElem hlt]
  simp

theorem vecToList_listToVec {n : Nat} (l : List Bool) (hl : l.length = n) :
    vecToList (listToVec n l) = l := by
  apply List.ext_getElem
  · simp [vecToList, hl]
  · intro i h1 h2
    simp [vecToList, listToVec, List.getD_eq_getElem?_getD, h2]

/-- Decidable check for `matVec A x = vecZero n` (by comparing `vecToList`). -/
def inKerList {n : Nat} (A : Fin n → Fin n → Bool) (l : List Bool) : Bool :=
  decide (vecToList (matVec A (listToVec n l)) = List.replicate n false)

theorem inKerList_iff {n : Nat} (A : Fin n → Fin n → Bool) (l : List Bool) :
    inKerList A l = true ↔ matVec A (listToVec n l) = vecZero n := by
  unfold inKerList
  rw [decide_eq_true_eq]
  constructor
  · intro h
    funext i
    have hget : (vecToList (matVec A (listToVec n l)))[i.val]'(by simp [vecToList, i.isLt]) =
                (List.replicate n false)[i.val]'(by simp [i.isLt]) := by
      simp [h]
    simp only [vecToList, List.getElem_map, List.getElem_finRange, List.getElem_replicate] at hget
    exact hget
  · intro h
    apply List.ext_getElem
    · simp [vecToList]
    · intro i h1 h2
      simp only [vecToList, List.getElem_map, List.getElem_finRange, List.getElem_replicate]
      exact congrFun h ⟨i, by simp at h2; exact h2⟩

/-- The list of all kernel vectors (represented as `List Bool` of length `n`). -/
def kerList {n : Nat} (A : Fin n → Fin n → Bool) : List (List Bool) :=
  (allBoolLists n).filter (inKerList A)

theorem mem_kerList {n : Nat} (A : Fin n → Fin n → Bool) (l : List Bool) :
    l ∈ kerList A ↔ l.length = n ∧ matVec A (listToVec n l) = vecZero n := by
  unfold kerList
  rw [List.mem_filter, ← mem_allBoolLists, inKerList_iff]

private theorem filter_filter_length_le {α : Type} (S : List α) (p q : α → Bool) :
    ((S.filter p).filter q).length ≤ (S.filter q).length := by
  induction S with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases p a <;> cases hq : q a <;>
      simp only [hq, List.filter_cons, List.length_cons, Bool.false_eq_true, ite_false, ite_true] <;>
      omega

/-- Pigeonhole on fibers: for any `f : α → β`, if every element of `S` maps into `T`
    and every fiber `{x ∈ S | f x = y}` has length `≤ M`, then `S.length ≤ T.length * M`. -/
theorem length_le_mul_of_fiber_bound {α β : Type} [DecidableEq β]
    (S : List α) (T : List β) (f : α → β) (M : Nat)
    (hmem : ∀ x ∈ S, f x ∈ T)
    (hfiber : ∀ y ∈ T, (S.filter fun x => decide (f x = y)).length ≤ M) :
    S.length ≤ T.length * M := by
  induction T generalizing S with
  | nil =>
    cases S with
    | nil => simp
    | cons x _ =>
      have := hmem x (List.Mem.head _)
      cases this
  | cons y ys ih =>
    let S_y := S.filter (fun x => decide (f x = y))
    let S_rest := S.filter (fun x => decide (f x ≠ y))
    have hsplit : S.length = S_y.length + S_rest.length := by
      clear ih hmem hfiber
      induction S with
      | nil => simp [S_y, S_rest]
      | cons a as iha =>
        simp only [S_y, S_rest, List.filter_cons, List.length_cons]
        by_cases hfa : f a = y
        · simp [hfa, iha]; omega
        · simp [hfa, iha]; omega
    have hSy : S_y.length ≤ M := hfiber y (List.Mem.head _)
    have hrest_mem : ∀ x ∈ S_rest, f x ∈ ys := by
      intro x hx
      rw [List.mem_filter] at hx
      have hne : f x ≠ y := of_decide_eq_true hx.2
      have hm := hmem x hx.1
      cases hm with
      | head => exact absurd rfl hne
      | tail _ hm2 => exact hm2
    have hrest_fib : ∀ z ∈ ys, (S_rest.filter fun x => decide (f x = z)).length ≤ M := by
      intro z hz
      have hle_sub := filter_filter_length_le S (fun x => decide (f x ≠ y)) (fun x => decide (f x = z))
      exact Nat.le_trans hle_sub (hfiber z (List.Mem.tail _ hz))
    have hrest_le := ih S_rest hrest_mem hrest_fib
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- **Kernel Cardinality Bound**: If `rankLe A s`, then `2 ^ n ≤ 2 ^ s * (kerList A).length`. -/
theorem rankLe_ker_card_bound {n s : Nat} (A : Fin n → Fin n → Bool) (hrank : rankLe A s) :
    2 ^ n ≤ 2 ^ s * (kerList A).length := by
  rcases hrank with ⟨B, hBlen, hspan⟩
  let S := allBoolLists n
  let T := allBoolLists B.length
  let f : List Bool → List Bool := fun l => projB B (listToVec n l)
  have hf_mem : ∀ l ∈ S, f l ∈ T := by
    intro l _
    rw [← mem_allBoolLists]
    simp [f, projB]
  have hf_fib : ∀ y ∈ T, (S.filter fun l => decide (f l = y)).length ≤ (kerList A).length := by
    intro y _
    let fib := S.filter (fun l => decide (f l = y))
    change fib.length ≤ (kerList A).length
    cases hfib : fib with
    | nil => exact Nat.zero_le _
    | cons l0 ls =>
      -- Every `l ∈ fib` maps injectively into `kerList A` via `l ↦ vecToList (vecXor (listToVec n l0) (listToVec n l))`
      let g : List Bool → List Bool := fun l => vecToList (vecXor (listToVec n l0) (listToVec n l))
      have hfib_nodup : fib.Nodup := (allBoolLists_nodup n).filter _
      have hl0_mem : l0 ∈ fib := by rw [hfib]; exact List.Mem.head _
      have hl0_f : f l0 = y := of_decide_eq_true (List.mem_filter.mp hl0_mem).2
      have hg_inj : ∀ a ∈ fib, ∀ b ∈ fib, g a = g b → a = b := by
        intro a ha b hb hgab
        have haS : a.length = n := (mem_allBoolLists a).mpr (List.mem_filter.mp ha).1
        have hbS : b.length = n := (mem_allBoolLists b).mpr (List.mem_filter.mp hb).1
        have hvec : vecXor (listToVec n l0) (listToVec n a) = vecXor (listToVec n l0) (listToVec n b) := by
          have := congrArg (listToVec n) hgab
          rw [listToVec_vecToList, listToVec_vecToList] at this
          exact this
        have hab_vec : listToVec n a = listToVec n b := by
          funext i
          have hi := congrFun hvec i
          unfold vecXor at hi
          cases ha' : listToVec n l0 i <;> cases hb' : listToVec n a i <;>
            cases hc' : listToVec n b i <;> simp [ha', hb', hc'] at hi ⊢
        have := congrArg vecToList hab_vec
        rw [vecToList_listToVec a haS, vecToList_listToVec b hbS] at this
        exact this
      have hg_sub : ∀ z ∈ fib.map g, z ∈ kerList A := by
        intro z hz
        rw [List.mem_map] at hz
        rcases hz with ⟨l, hl, rfl⟩
        rw [mem_kerList]
        refine ⟨vecToList_length _, ?_⟩
        rw [listToVec_vecToList]
        have hl_f : f l = y := of_decide_eq_true (List.mem_filter.mp hl).2
        exact vecXor_in_ker_of_projB_eq A B hspan (listToVec n l0) (listToVec n l) (hl0_f.trans hl_f.symm)
      have hnodup_map : (fib.map g).Nodup := nodup_map_of_inj_on fib g hfib_nodup hg_inj
      have hle := nodup_length_le_of_subset (fib.map g) (kerList A) hnodup_map hg_sub
      rw [List.length_map] at hle
      rw [hfib] at hle
      exact hle
  have hmain := length_le_mul_of_fiber_bound S T f (kerList A).length hf_mem hf_fib
  rw [allBoolLists_length n, allBoolLists_length B.length] at hmain
  have hpow : 2 ^ B.length ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hBlen
  have hmul : 2 ^ B.length * (kerList A).length ≤ 2 ^ s * (kerList A).length :=
    Nat.mul_le_mul_right (kerList A).length hpow
  exact Nat.le_trans hmain hmul

/-- **End-to-End Unified Core Theorem for Helfgott's `mo-338730` (Problems 1 & 2)**:
    Given ANY chord diagram `w : ChordDiagram n` whose Problem-2 matrix `A'(w) mod 2`
    (`fun i j => decide (countBetween w i j % 2 = 1)`) has off-diagonal `F₂`-rank `≤ r`,
    there exists a twist vector `d : Fin n → Bool` and a nodup list `C` of normalized
    boundary colorings of `(w, d)` (each satisfying `IsBoundaryColoring w d`) such that
    `2 ^ n ≤ 2 ^ (3 * r) * C.length`. -/
theorem helfgott_mo338730_boundary_theorem {n r : Nat} (w : ChordDiagram n)
    (hoff : offDiagRankLe (fun i j => decide (countBetween w i j % 2 = 1)) r) :
    ∃ (d : Fin n → Bool) (C : List (Fin (4 * n) → Bool)),
      C.Nodup ∧
      (∀ f ∈ C, IsBoundaryColoring w d f) ∧
      2 ^ n ≤ 2 ^ (3 * r) * C.length := by
  -- Step 1: Rewrite `countBetween w i j % 2 = 1` as `interlaces w i j`
  have hoff' : offDiagRankLe (interlaces w) r := by
    have heq : (fun i j => decide (countBetween w i j % 2 = 1)) = interlaces w := by
      funext i j; exact countBetween_mod_two w i j
    rw [← heq]
    exact hoff
  -- Step 2: Apply Theorem 1 (Schur complement diagonalization)
  rcases offDiagRankLe_implies_diag_rankLe (interlaces w) hoff' with ⟨d, hrank⟩
  -- Step 3: Apply Kernel Cardinality Bound
  have hker_bound := rankLe_ker_card_bound (addDiag (interlaces w) d) hrank
  -- Step 4: Map `kerList (addDiag (interlaces w) d)` injectively via `kerToColoring w`
  let K := kerList (addDiag (interlaces w) d)
  let phi : List Bool → (Fin (4 * n) → Bool) := fun l => kerToColoring w (listToVec n l)
  let C := K.map phi
  have hK_nodup : K.Nodup := (allBoolLists_nodup n).filter _
  have hphi_inj : ∀ a ∈ K, ∀ b ∈ K, phi a = phi b → a = b := by
    intro a ha b hb hab
    have ha_len : a.length = n := (mem_kerList _ a).mp ha |>.1
    have hb_len : b.length = n := (mem_kerList _ b).mp hb |>.1
    have hvec : listToVec n a = listToVec n b := by
      have := congrArg (coloringToKer w) hab
      dsimp only [phi] at this
      rw [coloringToKer_left_inv, coloringToKer_left_inv] at this
      exact this
    have := congrArg vecToList hvec
    rw [vecToList_listToVec a ha_len, vecToList_listToVec b hb_len] at this
    exact this
  refine ⟨d, C, nodup_map_of_inj_on K phi hK_nodup hphi_inj, ?_, ?_⟩
  · intro f hf
    rw [List.mem_map] at hf
    rcases hf with ⟨l, hl, rfl⟩
    have hker_l := ((mem_kerList _ l).mp hl).2
    exact kerToColoring_valid w d (listToVec n l) hker_l
  · simp only [C, List.length_map]
    exact hker_bound

/-- Immediate Euler-genus corollary: if `(w, d)` has `b ≥ 1` boundary components so that
    every nodup list of normalized boundary colorings has length `≤ 2 ^ (b - 1)`, then
    `n + 1 ≤ b + 3 * r` (i.e., Euler genus `γ(w, d) = n + 1 - b ≤ 3 * r`). -/
theorem euler_genus_le_three_r {n r b : Nat} (hb : 1 ≤ b)
    (hcard : ∃ C_len : Nat, C_len ≤ 2 ^ (b - 1) ∧ 2 ^ n ≤ 2 ^ (3 * r) * C_len) :
    n + 1 ≤ b + 3 * r := by
  rcases hcard with ⟨C_len, hle, hbound⟩
  have h1 : 2 ^ n ≤ 2 ^ (3 * r) * 2 ^ (b - 1) :=
    Nat.le_trans hbound (Nat.mul_le_mul_left (2 ^ (3 * r)) hle)
  rw [← Nat.pow_add] at h1
  have hexp : n ≤ 3 * r + (b - 1) := by
    by_cases h : n ≤ 3 * r + (b - 1)
    · exact h
    · exfalso
      have hgt : 3 * r + (b - 1) < n := by omega
      have hpow_lt : 2 ^ (3 * r + (b - 1)) < 2 ^ n :=
        Nat.pow_lt_pow_right (by decide : 1 < 2) hgt
      omega
  omega

end MO338730Formal

#print axioms MO338730Formal.rankLe_ker_card_bound
#print axioms MO338730Formal.helfgott_mo338730_boundary_theorem
#print axioms MO338730Formal.euler_genus_le_three_r
