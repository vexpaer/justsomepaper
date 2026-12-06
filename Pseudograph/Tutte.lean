module
/-
  Pseudograph/Tutte.lean

  Self-contained proof of Tutte's 1-Factor Theorem for finite simple graphs
  via Lovász's (1975) extremal proof, in pure Lean 4.36.0 (zero Mathlib).
-/

public import Pseudograph.Basic

@[expose] public section

open Classical

namespace Pseudograph

/-! ## Connected Components and Odd Component Count of `G - U` -/

/-- Reachability in `G - U` (paths avoiding vertices with `U z = true`). -/
inductive Reachable {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) : Fin N → Fin N → Prop
  | refl {x : Fin N} : U x = false → Reachable G U x x
  | step {x y z : Fin N} : U x = false → G.adj x y = true → Reachable G U y z → Reachable G U x z

theorem Reachable.not_U_left {N : Nat} {G : SimpleGraph N} {U : Fin N → Bool} {x y : Fin N}
    (h : Reachable G U x y) : U x = false := by
  cases h with
  | refl hx => exact hx
  | step hx _ _ => exact hx

theorem Reachable.not_U_right {N : Nat} {G : SimpleGraph N} {U : Fin N → Bool} {x y : Fin N}
    (h : Reachable G U x y) : U y = false := by
  induction h with
  | refl hx => exact hx
  | step _ _ _ ih => exact ih

theorem Reachable.trans {N : Nat} {G : SimpleGraph N} {U : Fin N → Bool} {x y z : Fin N}
    (h1 : Reachable G U x y) (h2 : Reachable G U y z) : Reachable G U x z := by
  induction h1 with
  | refl _ => exact h2
  | step hx hadj _ ih => exact Reachable.step hx hadj (ih h2)

theorem Reachable.symm {N : Nat} {G : SimpleGraph N} {U : Fin N → Bool} {x y : Fin N}
    (h : Reachable G U x y) : Reachable G U y x := by
  induction h with
  | refl hx => exact Reachable.refl hx
  | @step a b c hx hadj hyz ih =>
    have hadj' : G.adj b a = true := by rw [G.symm]; exact hadj
    exact ih.trans (Reachable.step hyz.not_U_left hadj' (Reachable.refl hx))

theorem Reachable.edge {N : Nat} {G : SimpleGraph N} {U : Fin N → Bool} {x y : Fin N}
    (hx : U x = false) (hy : U y = false) (hadj : G.adj x y = true) :
    Reachable G U x y :=
  Reachable.step hx hadj (Reachable.refl hy)

/-- Canonical representative of a connected component of `G - U`:
    the minimum-index vertex in that component. -/
def isRep {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) (r : Fin N) : Prop :=
  U r = false ∧ ∀ y : Fin N, y.val < r.val → ¬ Reachable G U r y

/-- Size of the connected component of `r` in `G - U`. -/
noncomputable def compSize {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) (r : Fin N) : Nat :=
  countFin (fun y => decide (Reachable G U r y))

/-- Predicate for being the canonical representative of an odd component of `G - U`. -/
noncomputable def isOddRep {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) (r : Fin N) : Prop :=
  isRep G U r ∧ compSize G U r % 2 = 1

/-- Number of odd connected components of `G - U`. -/
noncomputable def oddCompCount {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) : Nat :=
  countFin (fun r => decide (isOddRep G U r))

/-- Tutte's 1-factor condition: `o(G - U) ≤ |U|` for every `U ⊆ V(G)`. -/
def TutteCondition {N : Nat} (G : SimpleGraph N) : Prop :=
  ∀ U : Fin N → Bool, oddCompCount G U ≤ countFin U

/-! ## Basic Properties of Component Representatives and `oddCompCount` -/

theorem exists_rep {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) {x : Fin N}
    (hx : U x = false) :
    ∃ r : Fin N, isRep G U r ∧ Reachable G U r x := by
  have hEx : ∃ k : Nat, ∃ r : Fin N, r.val = k ∧ Reachable G U x r :=
    ⟨x.val, x, rfl, Reachable.refl hx⟩
  -- Strong induction on `k` to find minimum `r.val`
  suffices ∀ k, (∃ r : Fin N, r.val = k ∧ Reachable G U x r) →
      ∃ r : Fin N, isRep G U r ∧ Reachable G U r x by
    exact this x.val ⟨x, rfl, Reachable.refl hx⟩
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rintro ⟨r, rfl, hxr⟩
    by_cases hmin : ∀ y : Fin N, y.val < r.val → ¬ Reachable G U r y
    · exact ⟨r, ⟨hxr.not_U_right, hmin⟩, hxr.symm⟩
    · have hEx' : ∃ y : Fin N, y.val < r.val ∧ Reachable G U r y := by
        apply Classical.byContradiction
        intro hno
        apply hmin
        intro y hy hry
        exact hno ⟨y, hy, hry⟩
      rcases hEx' with ⟨y, hy_lt, hry⟩
      exact ih y.val hy_lt ⟨y, rfl, hxr.trans hry⟩

theorem rep_unique {N : Nat} {G : SimpleGraph N} {U : Fin N → Bool} {r1 r2 x : Fin N}
    (h1 : isRep G U r1) (h2 : isRep G U r2)
    (hr1 : Reachable G U r1 x) (hr2 : Reachable G U r2 x) : r1 = r2 := by
  have h12 : Reachable G U r1 r2 := hr1.trans hr2.symm
  apply Fin.ext
  by_cases hlt : r1.val < r2.val
  · exact absurd h12.symm (h2.2 r1 hlt)
  · by_cases hgt : r2.val < r1.val
    · exact absurd h12 (h1.2 r2 hgt)
    · omega

/-- Sum of sizes of all components of `G - U` equals `|V \ U|`. -/
private theorem sumFin_eq_zero {N : Nat} (f : Fin N → Nat) (h : ∀ x, f x = 0) :
    sumFin f = 0 := by
  unfold sumFin
  have aux : ∀ (l : List (Fin N)), (l.map f).sum = 0 := by
    intro l; induction l with
    | nil => rfl
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, h x, ih, Nat.zero_add]
  exact aux (List.finRange N)

theorem sum_compSize {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) :
    sumFin (fun r => if decide (isRep G U r) then compSize G U r else 0) =
    countFin (fun y => !U y) := by
  have h1 : sumFin (fun r => if decide (isRep G U r) then compSize G U r else 0) =
      sumFin (fun r => sumFin (fun y => if decide (isRep G U r ∧ Reachable G U r y) then 1 else 0)) := by
    apply sumFin_eq; intro r
    by_cases hr : isRep G U r
    · simp only [decide_eq_true hr, ↓reduceIte, compSize, countFin_eq_sumFin]
      apply sumFin_eq; intro y
      by_cases hry : Reachable G U r y <;> simp [hr, hry]
    · simp only [decide_eq_false hr, Bool.false_eq_true, ↓reduceIte]
      exact (sumFin_eq_zero _ (fun y => by simp [hr])).symm
  rw [h1, sumFin_swap, countFin_eq_sumFin]
  apply sumFin_eq; intro y
  cases hy : U y
  · simp only [Bool.not_false, ↓reduceIte]
    rcases exists_rep G U hy with ⟨r0, hr0, hr0y⟩
    have huniq : ∀ r : Fin N, (isRep G U r ∧ Reachable G U r y) ↔ r = r0 := by
      intro r; constructor
      · rintro ⟨hr, hry⟩; exact rep_unique hr hr0 hry hr0y
      · rintro rfl; exact ⟨hr0, hr0y⟩
    have hcnt : sumFin (fun r => if decide (isRep G U r ∧ Reachable G U r y) then 1 else 0) =
        countFin (fun r => decide (r = r0)) := by
      rw [countFin_eq_sumFin]; apply sumFin_eq; intro r
      by_cases h : r = r0
      · subst h; simp [hr0, hr0y]
      · have hnot : ¬ (isRep G U r ∧ Reachable G U r y) := by rw [huniq]; exact h
        simp [h, hnot]
    rw [hcnt]
    unfold countFin
    have hfilt : ∀ (l : List (Fin N)), l.Nodup → r0 ∈ l →
        (l.filter (fun r => decide (r = r0))).length = 1 := by
      intro l hnd hmem
      induction l with
      | nil => cases hmem
      | cons b bs ih =>
        have hnd_c := List.nodup_cons.mp hnd
        by_cases hbr : b = r0
        · subst hbr
          simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
          have hnil : bs.filter (fun r => decide (r = b)) = [] := by
            rw [List.filter_eq_nil_iff]; intro z hz
            simp only [decide_eq_true_eq]; intro hzb; subst hzb; exact hnd_c.1 hz
          rw [hnil]; rfl
        · have hmem_bs : r0 ∈ bs := by
            cases hmem with
            | head => exact absurd rfl hbr
            | tail _ h => exact h
          simp only [List.filter_cons, decide_eq_false hbr, Bool.false_eq_true, ↓reduceIte]
          exact ih hnd_c.2 hmem_bs
    exact hfilt (List.finRange N) (List.nodup_finRange N) (List.mem_finRange r0)
  · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    exact sumFin_eq_zero _ (fun r => by
      have hno : ¬ (isRep G U r ∧ Reachable G U r y) := by
        rintro ⟨_, hry⟩; have := hry.not_U_right; rw [hy] at this; cases this
      simp [hno])

/-- Parity identity: `o(G - U) + |U| ≡ N (mod 2)`. -/
theorem oddCompCount_add_countFin_mod2 {N : Nat} (G : SimpleGraph N) (U : Fin N → Bool) :
    (oddCompCount G U + countFin U) % 2 = N % 2 := by
  have h1 : oddCompCount G U % 2 = countFin (fun y => !U y) % 2 := by
    rw [← sum_compSize G U, oddCompCount, countFin_eq_sumFin]
    apply sumFin_mod2
    intro r
    by_cases hr : isRep G U r
    · by_cases hodd : compSize G U r % 2 = 1
      · simp [isOddRep, hr, hodd]
      · have hev : compSize G U r % 2 = 0 := by omega
        simp [isOddRep, hr, hev]
    · simp [isOddRep, hr]
  have h2 := countFin_add_not U
  omega

/-- Adding edges cannot increase `oddCompCount`? Actually adding edges preserves TutteCondition!
    Wait: we prove directly that if `G ⊆ G'` and `G` has `TutteCondition`, then `G'` has `TutteCondition`!
    Proof: every component of `G' - U` is a disjoint union of components of `G - U`, so each odd
    component of `G' - U` contains at least one odd component of `G - U`! -/
theorem oddCompCount_mono_edge {N : Nat} (G G' : SimpleGraph N)
    (hsub : ∀ u v, G.adj u v = true → G'.adj u v = true) (U : Fin N → Bool) :
    oddCompCount G' U ≤ oddCompCount G U := by
  have hreach : ∀ x y, Reachable G U x y → Reachable G' U x y := by
    intro x y h
    induction h with
    | refl hx => exact Reachable.refl hx
    | step hx hadj _ ih => exact Reachable.step hx (hsub _ _ hadj) ih
  -- For each odd rep `r'` of `G' - U`, there exists an odd rep `r` of `G - U` with `Reachable G' U r' r`
  have hex : ∀ r' : Fin N, isOddRep G' U r' → ∃ r : Fin N, isOddRep G U r ∧ Reachable G' U r' r := by
    intro r' ⟨hr'_rep, hr'_odd⟩
    -- Sum of `compSize G U r` over reps `r` of `G - U` inside `r'`'s component equals `compSize G' U r'`
    have hsum : sumFin (fun r => if decide (isRep G U r ∧ Reachable G' U r' r) then compSize G U r else 0) =
        compSize G' U r' := by
      have ha : sumFin (fun r => if decide (isRep G U r ∧ Reachable G' U r' r) then compSize G U r else 0) =
          sumFin (fun r => sumFin (fun y => if decide (isRep G U r ∧ Reachable G' U r' r ∧ Reachable G U r y) then 1 else 0)) := by
        apply sumFin_eq; intro r
        by_cases h : isRep G U r ∧ Reachable G' U r' r
        · simp only [decide_eq_true h, ↓reduceIte, compSize, countFin_eq_sumFin]
          apply sumFin_eq; intro y
          by_cases hry : Reachable G U r y <;> simp [h, hry]
        · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
          exact (sumFin_eq_zero _ (fun y => by
            have hno : ¬ (isRep G U r ∧ Reachable G' U r' r ∧ Reachable G U r y) := fun ⟨a, b, _⟩ => h ⟨a, b⟩
            simp [hno])).symm
      rw [ha, sumFin_swap, compSize, countFin_eq_sumFin]
      apply sumFin_eq; intro y
      by_cases hy : Reachable G' U r' y
      · simp only [decide_eq_true hy, ↓reduceIte]
        rcases exists_rep G U hy.not_U_right with ⟨r0, hr0, hr0y⟩
        have hr'r0 : Reachable G' U r' r0 := hy.trans (hreach _ _ hr0y.symm)
        have huniq : ∀ r : Fin N, (isRep G U r ∧ Reachable G' U r' r ∧ Reachable G U r y) ↔ r = r0 := by
          intro r; constructor
          · rintro ⟨hr, _, hry⟩; exact rep_unique hr hr0 hry hr0y
          · rintro rfl; exact ⟨hr0, hr'r0, hr0y⟩
        have hcnt : sumFin (fun r => if decide (isRep G U r ∧ Reachable G' U r' r ∧ Reachable G U r y) then 1 else 0) =
            countFin (fun r => decide (r = r0)) := by
          rw [countFin_eq_sumFin]; apply sumFin_eq; intro r
          by_cases h : r = r0
          · subst h; simp [hr0, hr'r0, hr0y]
          · have hno : ¬ (isRep G U r ∧ Reachable G' U r' r ∧ Reachable G U r y) := by rw [huniq]; exact h
            simp [h, hno]
        rw [hcnt]
        unfold countFin
        have hfilt : ∀ (l : List (Fin N)), l.Nodup → r0 ∈ l →
            (l.filter (fun r => decide (r = r0))).length = 1 := by
          intro l hnd hmem
          induction l with
          | nil => cases hmem
          | cons b bs ih =>
            have hnd_c := List.nodup_cons.mp hnd
            by_cases hbr : b = r0
            · subst hbr
              simp only [List.filter_cons, decide_true, ↓reduceIte, List.length_cons]
              have hnil : bs.filter (fun r => decide (r = b)) = [] := by
                rw [List.filter_eq_nil_iff]; intro z hz
                simp only [decide_eq_true_eq]; intro hzb; subst hzb; exact hnd_c.1 hz
              rw [hnil]; rfl
            · have hmem_bs : r0 ∈ bs := by
                cases hmem with | head => exact absurd rfl hbr | tail _ h => exact h
              simp only [List.filter_cons, decide_eq_false hbr, Bool.false_eq_true, ↓reduceIte]
              exact ih hnd_c.2 hmem_bs
        exact hfilt (List.finRange N) (List.nodup_finRange N) (List.mem_finRange r0)
      · simp only [decide_eq_false hy, Bool.false_eq_true, ↓reduceIte]
        exact sumFin_eq_zero _ (fun r => by
          have hno : ¬ (isRep G U r ∧ Reachable G' U r' r ∧ Reachable G U r y) := by
            rintro ⟨_, hr'r, hry⟩; exact hy (hr'r.trans (hreach _ _ hry))
          simp [hno])
    -- Since the sum is odd, at least one term is odd!
    apply Classical.byContradiction
    intro hno
    have hmod : sumFin (fun r => if decide (isRep G U r ∧ Reachable G' U r' r) then compSize G U r else 0) % 2 = 0 := by
      have h0 : sumFin (fun _ : Fin N => 0) % 2 = 0 := by
        rw [sumFin_eq_zero _ (fun _ => rfl)]
      have hm := sumFin_mod2 (fun r => if decide (isRep G U r ∧ Reachable G' U r' r) then compSize G U r else 0)
        (fun _ => 0) (fun r => by
          by_cases h : isRep G U r ∧ Reachable G' U r' r
          · simp only [decide_eq_true h, ↓reduceIte]
            have hnotodd : compSize G U r % 2 ≠ 1 := fun hodd => hno ⟨r, ⟨h.1, hodd⟩, h.2⟩
            omega
          · simp [decide_eq_false h])
      exact hm.trans h0
    rw [hsum] at hmod; omega
  -- Choose φ(r') for each odd rep r' of G' - U
  let φ : Fin N → Fin N := fun r' =>
    if h : isOddRep G' U r' then Classical.choose (hex r' h) else r'
  unfold oddCompCount
  apply countFin_le_of_inj (fun r' => decide (isOddRep G' U r')) (fun r => decide (isOddRep G U r)) φ
  · intro r' hr'
    have h' : isOddRep G' U r' := of_decide_eq_true hr'
    simp only [φ, dite_eq_left h', decide_eq_true_eq]
    exact (Classical.choose_spec (hex r' h')).1
  · intro r1 r2 hr1 hr2 hφ
    have h1 : isOddRep G' U r1 := of_decide_eq_true hr1
    have h2 : isOddRep G' U r2 := of_decide_eq_true hr2
    simp only [φ, dite_eq_left h1, dite_eq_left h2] at hφ
    have hr1c := (Classical.choose_spec (hex r1 h1)).2
    have hr2c := (Classical.choose_spec (hex r2 h2)).2
    rw [hφ] at hr1c
    exact rep_unique h1.1 h2.1 hr1c hr2c

/-! ## Necessity of Tutte's Condition -/

theorem hasOneFactor_implies_tutte {N : Nat} {G : SimpleGraph N}
    (h1f : HasOneFactor G) : TutteCondition G := by
  rcases h1f with ⟨m, hm⟩
  intro U
  -- For each odd rep `r` of `G - U`, its component has an odd number of vertices,
  -- so `m` cannot map the component into itself: there exists `x` in the component with `U (m x) = true`!
  have hex : ∀ r : Fin N, isOddRep G U r → ∃ x : Fin N, Reachable G U r x ∧ U (m x) = true := by
    intro r ⟨hr_rep, hr_odd⟩
    apply Classical.byContradiction
    intro hno
    -- If every `x` in `r`'s component had `U (m x) = false`, then `m` would be a fixed-point-free
    -- involution on `r`'s component, forcing `compSize G U r` to be even!
    have hclosed : ∀ x : Fin N, Reachable G U r x → Reachable G U r (m x) := by
      intro x hrx
      have hmx_false : U (m x) = false := by
        cases h : U (m x) with
        | false => rfl
        | true => exact absurd ⟨x, hrx, h⟩ hno
      exact hrx.trans (Reachable.edge hrx.not_U_right hmx_false (hm x).2)
    -- Partition `r`'s component into `{x : x < m x}` and `{x : m x < x}` — equal sizes!
    have hlt_eq : countFin (fun x => decide (Reachable G U r x ∧ x.val < (m x).val)) =
        countFin (fun x => decide (Reachable G U r x ∧ (m x).val < x.val)) := by
      apply countFin_eq_of_bij _ _ m m
      · intro x hx
        have ⟨hrx, hlt⟩ := of_decide_eq_true hx
        refine ⟨decide_eq_true ⟨hclosed x hrx, ?_⟩, (hm x).1⟩
        rw [(hm x).1]; exact hlt
      · intro y hy
        have ⟨hry, hgt⟩ := of_decide_eq_true hy
        refine ⟨decide_eq_true ⟨hclosed y hry, ?_⟩, (hm y).1⟩
        rw [(hm y).1]; exact hgt
    have hsum : compSize G U r =
        countFin (fun x => decide (Reachable G U r x ∧ x.val < (m x).val)) +
        countFin (fun x => decide (Reachable G U r x ∧ (m x).val < x.val)) := by
      unfold compSize
      rw [countFin_eq_sumFin, countFin_eq_sumFin, countFin_eq_sumFin, ← sumFin_add]
      apply sumFin_eq; intro x
      have hne : m x ≠ x := hm.ne_self x
      have hval_ne : (m x).val ≠ x.val := fun h => hne (Fin.ext h)
      by_cases hrx : Reachable G U r x
      · by_cases hlt : x.val < (m x).val
        · have hngt : ¬ ((m x).val < x.val) := by omega
          simp [hrx, hlt, hngt]
        · have hgt : (m x).val < x.val := by omega
          simp [hrx, hlt, hgt]
      · simp [hrx]
    omega
  -- Map each odd rep `r` to `m (x_r) ∈ U` — injective because `m` is injective and components are disjoint!
  let φ : Fin N → Fin N := fun r =>
    if h : isOddRep G U r then m (Classical.choose (hex r h)) else r
  unfold oddCompCount
  apply countFin_le_of_inj (fun r => decide (isOddRep G U r)) U φ
  · intro r hr
    have h : isOddRep G U r := of_decide_eq_true hr
    simp only [φ, dite_eq_left h]
    exact (Classical.choose_spec (hex r h)).2
  · intro r1 r2 hr1 hr2 hφ
    have h1 : isOddRep G U r1 := of_decide_eq_true hr1
    have h2 : isOddRep G U r2 := of_decide_eq_true hr2
    simp only [φ, dite_eq_left h1, dite_eq_left h2] at hφ
    have hxeq := hm.inj hφ
    have hx1 := (Classical.choose_spec (hex r1 h1)).1
    have hx2 := (Classical.choose_spec (hex r2 h2)).1
    rw [hxeq] at hx1
    exact rep_unique h1.1 h2.1 hx1 hx2

/-! ## Sufficiency of Tutte's Condition (Lovász 1975 Extremal Proof) -/

/-- Helper: convert a list of disjoint valid edges covering all vertices of `Fin N`
    into a 1-factor `m : Fin N → Fin N`. -/
def lookupPair {N : Nat} : List (Fin N × Fin N) → Fin N → Fin N
  | [], x => x
  | (a, b) :: rest, x =>
    if x = a then b else if x = b then a else lookupPair rest x

def pairUp {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: pairUp rest
  | _ => []

def flatPairs {α : Type} : List (α × α) → List α
  | [] => []
  | (a, b) :: rest => a :: b :: flatPairs rest

private theorem flatPairs_pairUp {α : Type} (l : List α) (heven : l.length % 2 = 0) :
    flatPairs (pairUp l) = l := by
  match l with
  | [] => rfl
  | [_] => simp at heven
  | a :: b :: rest =>
    simp only [pairUp, flatPairs]
    have hev' : rest.length % 2 = 0 := by simp at heven; omega
    rw [flatPairs_pairUp rest hev']

private theorem flatPairs_append {α : Type} (l1 l2 : List (α × α)) :
    flatPairs (l1 ++ l2) = flatPairs l1 ++ flatPairs l2 := by
  induction l1 with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨a, b⟩; simp [flatPairs, ih]

private theorem pairUp_mem_adj {N : Nat} {G : SimpleGraph N} (l : List (Fin N))
    (hnd : l.Nodup) (hclique : ∀ x ∈ l, ∀ y ∈ l, x ≠ y → G.adj x y = true) :
    ∀ p ∈ pairUp l, G.adj p.1 p.2 = true := by
  match l with
  | [] => intro p hp; cases hp
  | [_] => intro p hp; cases hp
  | a :: b :: rest =>
    intro p hp
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun h => hnd1.1 (by simp [h])
    simp only [pairUp, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact hclique a (by simp) b (by simp) hab
    · exact pairUp_mem_adj rest hnd2.2
        (fun x hx y hy hxy => hclique x (by simp [hx]) y (by simp [hy]) hxy) p hp'

private theorem lookupPair_spec {N : Nat} (G : SimpleGraph N) (ps : List (Fin N × Fin N))
    (hnd : (flatPairs ps).Nodup)
    (hadj : ∀ p ∈ ps, G.adj p.1 p.2 = true) :
    ∀ x ∈ flatPairs ps,
      lookupPair ps (lookupPair ps x) = x ∧ G.adj x (lookupPair ps x) = true := by
  induction ps with
  | nil => intro x hx; cases hx
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp only [flatPairs] at hnd
    have hnd1 := List.nodup_cons.mp hnd
    have hnd2 := List.nodup_cons.mp hnd1.2
    have hab : a ≠ b := fun h => hnd1.1 (by simp [h])
    have ha_rest : a ∉ flatPairs rest := fun h => hnd1.1 (by simp [h])
    have hb_rest : b ∉ flatPairs rest := hnd2.1
    have hadj_ab : G.adj a b = true := hadj (a, b) (by simp)
    have hadj_rest : ∀ q ∈ rest, G.adj q.1 q.2 = true := fun q hq => hadj q (by simp [hq])
    have hlookup_in_rest : ∀ z ∈ flatPairs rest, lookupPair rest z ∈ flatPairs rest := by
      have hmem_pair : ∀ (l : List (Fin N × Fin N)) (z : Fin N),
          z ∈ flatPairs l → lookupPair l z ∈ flatPairs l := by
        intro l
        induction l with
        | nil => intro z hz; cases hz
        | cons q qs ihq =>
          rcases q with ⟨u, v⟩
          intro z hz
          simp only [lookupPair]
          by_cases hzu : z = u
          · simp [hzu, flatPairs]
          · by_cases hzv : z = v
            · simp [hzv, flatPairs]
            · simp only [ite_eq_right hzu, ite_eq_right hzv]
              simp only [flatPairs, List.mem_cons] at hz
              have hz' : z ∈ flatPairs qs := by
                rcases hz with rfl | rfl | h
                · exact absurd rfl hzu
                · exact absurd rfl hzv
                · exact h
              have := ihq z hz'
              simp [flatPairs, this]
      exact hmem_pair rest
    intro x hx
    simp only [flatPairs, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx'
    · simp [lookupPair, hab.symm, hadj_ab]
    · simp only [lookupPair, ite_eq_right hab.symm, ↓reduceIte]
      exact ⟨by simp, by rw [G.symm]; exact hadj_ab⟩
    · have hxa : x ≠ a := fun h => ha_rest (h ▸ hx')
      have hxb : x ≠ b := fun h => hb_rest (h ▸ hx')
      have hmx_mem := hlookup_in_rest x hx'
      have hmx_a : lookupPair rest x ≠ a := fun h => ha_rest (h ▸ hmx_mem)
      have hmx_b : lookupPair rest x ≠ b := fun h => hb_rest (h ▸ hmx_mem)
      simp only [lookupPair, ite_eq_right hxa, ite_eq_right hxb, ite_eq_right hmx_a, ite_eq_right hmx_b]
      exact ih hnd2.2 hadj_rest x hx'

/-- Case 1 of Lovász's proof: if every component of `G - S` is a clique (where `S` consists
    of universal vertices), `o(G - S) ≤ |S|`, and `N` is even, then `G` has a 1-factor. -/
private theorem clique_components_hasOneFactor {N : Nat} (G : SimpleGraph N) (S : Fin N → Bool)
    (huniv : ∀ s, S s = true → ∀ w, w ≠ s → G.adj s w = true)
    (hclique : ∀ x y, Reachable G S x y → x ≠ y → G.adj x y = true)
    (htutte : oddCompCount G S ≤ countFin S)
    (hevenN : N % 2 = 0) :
    HasOneFactor G := by
  -- Collect for each rep `r` of `G - S` its component list `compList r`
  let compList : Fin N → List (Fin N) := fun r =>
    (List.finRange N).filter (fun y => decide (Reachable G S r y))
  let reps : List (Fin N) := (List.finRange N).filter (fun r => decide (isRep G S r))
  -- For each rep `r`, if `compList r` has odd length, peel off `r` (which is in `compList r`),
  -- and pair the remaining even-length list `compList r |>.erase r`; if even, pair all of `compList r`!
  let internalPairs : Fin N → List (Fin N × Fin N) := fun r =>
    if (compList r).length % 2 = 0 then pairUp (compList r)
    else pairUp ((compList r).erase r)
  let oddReps : List (Fin N) := (List.finRange N).filter (fun r => decide (isOddRep G S r))
  let sList : List (Fin N) := (List.finRange N).filter S
  have hle_os : oddReps.length ≤ sList.length := htutte
  let crossPairs : List (Fin N × Fin N) := oddReps.zip (sList.take oddReps.length)
  let sRem : List (Fin N) := sList.drop oddReps.length
  let sPairs : List (Fin N × Fin N) := pairUp sRem
  let allCompPairs : List (Fin N × Fin N) := (reps.map internalPairs).flatten
  let allPairs : List (Fin N × Fin N) := allCompPairs ++ crossPairs ++ sPairs
  -- Check `sRem` has even length
  have hsRem_even : sRem.length % 2 = 0 := by
    have hpar := oddCompCount_add_countFin_mod2 G S
    have h1 : oddReps.length = oddCompCount G S := rfl
    have h2 : sList.length = countFin S := rfl
    have h3 : oddReps.length ≤ sList.length := hle_os
    have hlen : sRem.length = sList.length - oddReps.length := List.length_drop
    omega
  -- Verify every pair in `allPairs` is a valid edge of `G`
  have hadj_all : ∀ p ∈ allPairs, G.adj p.1 p.2 = true := by
    intro p hp
    simp only [allPairs, List.mem_append] at hp
    rcases hp with (hp | hp) | hp
    · rcases List.mem_flatten.mp hp with ⟨l, hl, hpl⟩
      rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
      have hnd_c : (compList r).Nodup := (List.nodup_finRange N).filter _
      have hcl_c : ∀ x ∈ compList r, ∀ y ∈ compList r, x ≠ y → G.adj x y = true := by
        intro x hx y hy hxy
        have hrx : Reachable G S r x := of_decide_eq_true (List.mem_filter.mp hx).2
        have hry : Reachable G S r y := of_decide_eq_true (List.mem_filter.mp hy).2
        exact hclique x y (hrx.symm.trans hry) hxy
      dsimp only [internalPairs] at hpl
      split at hpl
      · exact pairUp_mem_adj (compList r) hnd_c hcl_c p hpl
      · exact pairUp_mem_adj ((compList r).erase r) (hnd_c.erase r)
          (fun x hx y hy hxy => hcl_c x (List.mem_of_mem_erase hx) y (List.mem_of_mem_erase hy) hxy) p hpl
    · -- `crossPairs`: `p.1 ∈ oddReps` (so `S p.1 = false`), `p.2 ∈ sList` (so `S p.2 = true`)
      have hmem1 : p.1 ∈ oddReps := (List.of_mem_zip hp).1
      have hmem2 : p.2 ∈ sList := List.mem_of_mem_take (List.of_mem_zip hp).2
      have hS1 : S p.1 = false := (of_decide_eq_true (List.mem_filter.mp hmem1).2).1.1
      have hS2 : S p.2 = true := (List.mem_filter.mp hmem2).2
      have hne : p.1 ≠ p.2 := fun h => by rw [h, hS2] at hS1; cases hS1
      rw [G.symm]; exact huniv p.2 hS2 p.1 hne
    · -- `sPairs`: both in `sList`
      have hnd_s : sRem.Nodup := ((List.nodup_finRange N).filter S).drop
      apply pairUp_mem_adj sRem hnd_s _ p hp
      intro x hx y hy hxy
      have hSx : S x = true := (List.mem_filter.mp (List.mem_of_mem_drop hx)).2
      exact huniv x hSx y hxy.symm
  -- Verify `flatPairs allPairs` is `Nodup` and contains every `x : Fin N`
  have hflat_cross : flatPairs crossPairs = (oddReps.zip (sList.take oddReps.length)).foldr (fun p acc => p.1 :: p.2 :: acc) [] := by
    have h : ∀ (l : List (Fin N × Fin N)), flatPairs l = l.foldr (fun p acc => p.1 :: p.2 :: acc) [] := by
      intro l; induction l with | nil => rfl | cons q qs ih => rcases q with ⟨a, b⟩; simp [flatPairs, ih]
    exact h _
  -- Helper: `mem` and `Nodup` of `flatPairs` for zip of two disjoint nodup lists of equal length
  have hzip_props : ∀ (l1 l2 : List (Fin N)), l1.length = l2.length → l1.Nodup → l2.Nodup →
      (∀ x ∈ l1, x ∉ l2) →
      (flatPairs (l1.zip l2)).Nodup ∧ ∀ z, z ∈ flatPairs (l1.zip l2) ↔ z ∈ l1 ∨ z ∈ l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 hlen _ _ _
      cases l2 with
      | nil => simp [flatPairs]
      | cons _ _ => simp at hlen
    | cons a as ih =>
      intro l2 hlen hnd1 hnd2 hdisj
      cases l2 with
      | nil => simp at hlen
      | cons b bs =>
        have hnd1c := List.nodup_cons.mp hnd1
        have hnd2c := List.nodup_cons.mp hnd2
        have ⟨hnd_r, hmem_r⟩ := ih bs (by simp at hlen; omega) hnd1c.2 hnd2c.2
          (fun x hx hxb => hdisj x (by simp [hx]) (by simp [hxb]))
        have hab : a ≠ b := fun h => hdisj a (by simp) (by simp [h])
        simp only [List.zip_cons_cons, flatPairs]
        constructor
        · rw [List.nodup_cons, List.nodup_cons]
          refine ⟨?_, ?_, hnd_r⟩
          · intro h; simp only [List.mem_cons] at h
            rcases h with rfl | h'
            · exact hab rfl
            · rw [hmem_r] at h'
              rcases h' with ha | ha
              · exact hnd1c.1 ha
              · exact hdisj a (by simp) (by simp [ha])
          · intro h; rw [hmem_r] at h
            rcases h with hb | hb
            · exact hdisj b (by simp [hb]) (by simp)
            · exact hnd2c.1 hb
        · intro z; simp only [List.mem_cons, hmem_r]
          constructor
          · rintro (rfl | rfl | (h | h))
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl (Or.inr h)
            · exact Or.inr (Or.inr h)
          · rintro ((rfl | h) | (rfl | h))
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl h))
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr h))
  have hlen_take : oddReps.length = (sList.take oddReps.length).length := by
    rw [List.length_take]; omega
  have hnd_odd : oddReps.Nodup := (List.nodup_finRange N).filter _
  have hnd_stake : (sList.take oddReps.length).Nodup := ((List.nodup_finRange N).filter S).take
  have hdisj_os : ∀ x ∈ oddReps, x ∉ sList.take oddReps.length := by
    intro x hx hxs
    have h1 : S x = false := (of_decide_eq_true (List.mem_filter.mp hx).2).1.1
    have h2 : S x = true := (List.mem_filter.mp (List.mem_of_mem_take hxs)).2
    rw [h1] at h2; cases h2
  have ⟨hnd_cross, hmem_cross⟩ := hzip_props oddReps (sList.take oddReps.length) hlen_take hnd_odd hnd_stake hdisj_os
  -- `flatPairs sPairs = sRem`
  have hflat_s : flatPairs sPairs = sRem := flatPairs_pairUp sRem hsRem_even
  -- `flatPairs allCompPairs`: for each `r ∈ reps`, `flatPairs (internalPairs r)` is `compList r` if even, `(compList r).erase r` if odd
  have hflat_int : ∀ r ∈ reps,
      flatPairs (internalPairs r) =
      if (compList r).length % 2 = 0 then compList r else (compList r).erase r := by
    intro r hr
    have hr_rep : isRep G S r := of_decide_eq_true (List.mem_filter.mp hr).2
    dsimp only [internalPairs]
    split
    · rename_i hev; exact flatPairs_pairUp (compList r) hev
    · rename_i hodd
      have hr_mem : r ∈ compList r := List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true (Reachable.refl hr_rep.1)⟩
      have hlen_er : ((compList r).erase r).length % 2 = 0 := by
        rw [List.length_erase_of_mem hr_mem]
        have hpos : 0 < (compList r).length := List.length_pos_of_mem hr_mem
        omega
      exact flatPairs_pairUp _ hlen_er
  have hflat_flatten : ∀ (ls : List (List (Fin N × Fin N))),
      flatPairs ls.flatten = (ls.map flatPairs).flatten := by
    intro ls; induction ls with
    | nil => rfl
    | cons l ls ih => simp [List.flatten_cons, flatPairs_append, ih]
  have hflat_comp : flatPairs allCompPairs = (reps.map (fun r => flatPairs (internalPairs r))).flatten := by
    dsimp only [allCompPairs]
    rw [hflat_flatten, List.map_map]; rfl
  -- Every vertex `z ∈ flatPairs allCompPairs` iff `S z = false ∧ ¬ isOddRep G S z`!
  have hmem_comp : ∀ z : Fin N, z ∈ flatPairs allCompPairs ↔ (S z = false ∧ ¬ isOddRep G S z) := by
    intro z
    rw [hflat_comp, List.mem_flatten]
    constructor
    · rintro ⟨l, hl, hzl⟩
      rcases List.mem_map.mp hl with ⟨r, hr, rfl⟩
      have hr_rep : isRep G S r := of_decide_eq_true (List.mem_filter.mp hr).2
      rw [hflat_int r hr] at hzl
      by_cases hev : (compList r).length % 2 = 0
      · simp only [ite_eq_left hev] at hzl
        have hrz : Reachable G S r z := of_decide_eq_true (List.mem_filter.mp hzl).2
        refine ⟨hrz.not_U_right, ?_⟩
        rintro ⟨hz_rep, hz_odd⟩
        have heq := rep_unique hr_rep hz_rep hrz (Reachable.refl hz_rep.1)
        subst heq; exact absurd hz_odd (by change (compList r).length % 2 ≠ 1; omega)
      · simp only [ite_eq_right hev] at hzl
        have hnd_c : (compList r).Nodup := (List.nodup_finRange N).filter _
        have hne : z ≠ r := by
          intro h; subst h
          have hnot : ∀ (l : List (Fin N)) (a : Fin N), l.Nodup → a ∉ l.erase a := by
            intro l a hnd'
            induction l with
            | nil => simp
            | cons x xs ih =>
              have hnd_c' := List.nodup_cons.mp hnd'
              by_cases hxa : x = a
              · subst hxa; simp [List.erase_cons_head, hnd_c'.1]
              · have hne' : (x == a) = false := beq_false_of_ne hxa
                simp only [List.erase_cons, hne', Bool.false_eq_true, ↓reduceIte, List.mem_cons]
                rintro (rfl | hm)
                · exact hxa rfl
                · exact ih hnd_c'.2 hm
          exact hnot (compList z) z hnd_c hzl
        have hrz : Reachable G S r z := of_decide_eq_true (List.mem_filter.mp (List.mem_of_mem_erase hzl)).2
        refine ⟨hrz.not_U_right, ?_⟩
        rintro ⟨hz_rep, _⟩
        exact hne (rep_unique hz_rep hr_rep (Reachable.refl hz_rep.1) hrz)
    · rintro ⟨hSz, hnotodd⟩
      rcases exists_rep G S hSz with ⟨r, hr_rep, hrz⟩
      have hr_mem : r ∈ reps := List.mem_filter.mpr ⟨List.mem_finRange r, decide_eq_true hr_rep⟩
      refine ⟨flatPairs (internalPairs r), List.mem_map.mpr ⟨r, hr_mem, rfl⟩, ?_⟩
      rw [hflat_int r hr_mem]
      have hz_in : z ∈ compList r := List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true hrz⟩
      by_cases hev : (compList r).length % 2 = 0
      · simp [hev, hz_in]
      · simp only [ite_eq_right hev]
        have hne : z ≠ r := by
          intro h; subst h
          exact hnotodd ⟨hr_rep, by change (compList z).length % 2 = 1; omega⟩
        exact (List.mem_erase_of_ne hne).mpr hz_in
  -- `flatPairs allCompPairs` is `Nodup`
  have hnd_comp : (flatPairs allCompPairs).Nodup := by
    rw [hflat_comp]
    have hnd_reps : reps.Nodup := (List.nodup_finRange N).filter _
    -- Induction on a nodup sublist of `reps`
    have haux : ∀ (rs : List (Fin N)), rs.Nodup → (∀ r ∈ rs, r ∈ reps) →
        (rs.map (fun r => flatPairs (internalPairs r))).flatten.Nodup := by
      intro rs hnd_rs hsub_rs
      induction rs with
      | nil => simp
      | cons r0 rs' ih =>
        have hnd_c := List.nodup_cons.mp hnd_rs
        simp only [List.map_cons, List.flatten_cons, List.nodup_append]
        have hr0_mem := hsub_rs r0 (by simp)
        have hr0_rep : isRep G S r0 := of_decide_eq_true (List.mem_filter.mp hr0_mem).2
        refine ⟨?_, ih hnd_c.2 (fun r hr => hsub_rs r (by simp [hr])), ?_⟩
        · rw [hflat_int r0 hr0_mem]
          split
          · exact (List.nodup_finRange N).filter _
          · exact ((List.nodup_finRange N).filter _).erase r0
        · intro x hx y hy hxy
          subst hxy
          rw [hflat_int r0 hr0_mem] at hx
          have hx_in0 : x ∈ compList r0 := by
            split at hx
            · exact hx
            · exact List.mem_of_mem_erase hx
          have hr0x : Reachable G S r0 x := of_decide_eq_true (List.mem_filter.mp hx_in0).2
          rcases List.mem_flatten.mp hy with ⟨l, hl, hxl⟩
          rcases List.mem_map.mp hl with ⟨r1, hr1, rfl⟩
          have hr1_mem := hsub_rs r1 (by simp [hr1])
          have hr1_rep : isRep G S r1 := of_decide_eq_true (List.mem_filter.mp hr1_mem).2
          rw [hflat_int r1 hr1_mem] at hxl
          have hx_in1 : x ∈ compList r1 := by
            split at hxl
            · exact hxl
            · exact List.mem_of_mem_erase hxl
          have hr1x : Reachable G S r1 x := of_decide_eq_true (List.mem_filter.mp hx_in1).2
          have heq := rep_unique hr0_rep hr1_rep hr0x hr1x
          subst heq; exact hnd_c.1 hr1
    exact haux reps hnd_reps (fun _ h => h)
  -- Combine `allCompPairs ++ crossPairs ++ sPairs`: `Nodup` and covers every `x : Fin N`
  have hnd_all : (flatPairs allPairs).Nodup := by
    simp only [allPairs, flatPairs_append, hflat_s, List.nodup_append]
    have hnd_srem : sRem.Nodup := ((List.nodup_finRange N).filter S).drop
    have hdisj_td : ∀ x ∈ sList.take oddReps.length, x ∉ sRem := by
      intro x hx hxd
      have hnd_s : sList.Nodup := (List.nodup_finRange N).filter S
      have hsp : sList.take oddReps.length ++ sRem = sList := List.take_append_drop _ _
      rw [← hsp, List.nodup_append] at hnd_s
      exact hnd_s.2.2 x hx x hxd rfl
    refine ⟨⟨hnd_comp, hnd_cross, ?_⟩, hnd_srem, ?_⟩
    · intro x hx y hy hxy; subst hxy
      rw [hmem_comp] at hx; rw [hmem_cross] at hy
      rcases hy with hy1 | hy2
      · exact hx.2 (of_decide_eq_true (List.mem_filter.mp hy1).2)
      · have hSx : S x = true := (List.mem_filter.mp (List.mem_of_mem_take hy2)).2
        rw [hx.1] at hSx; cases hSx
    · intro x hx y hy hxy; subst hxy
      have hSx : S x = true := (List.mem_filter.mp (List.mem_of_mem_drop hy)).2
      simp only [List.mem_append] at hx
      rcases hx with hx1 | hx2
      · rw [hmem_comp] at hx1; rw [hx1.1] at hSx; cases hSx
      · rw [hmem_cross] at hx2
        rcases hx2 with h1 | h2
        · have hSf : S x = false := (of_decide_eq_true (List.mem_filter.mp h1).2).1.1
          rw [hSf] at hSx; cases hSx
        · exact hdisj_td x h2 hy
  have hcov_all : ∀ x : Fin N, x ∈ flatPairs allPairs := by
    intro x
    simp only [allPairs, flatPairs_append, hflat_s, List.mem_append]
    cases hSx : S x
    · by_cases hodd : isOddRep G S x
      · left; right; rw [hmem_cross]; left
        exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hodd⟩
      · left; left; rw [hmem_comp]; exact ⟨hSx, hodd⟩
    · have hx_s : x ∈ sList := List.mem_filter.mpr ⟨List.mem_finRange x, hSx⟩
      have hsp : sList.take oddReps.length ++ sRem = sList := List.take_append_drop _ _
      rw [← hsp, List.mem_append] at hx_s
      rcases hx_s with h1 | h2
      · left; right; rw [hmem_cross]; right; exact h1
      · right; exact h2
  exact ⟨lookupPair allPairs, fun x => lookupPair_spec G allPairs hnd_all hadj_all x (hcov_all x)⟩

/-- Helper: adding one edge `{u, v}` (`u ≠ v`) to `G`. -/
def addEdge {N : Nat} (G : SimpleGraph N) (u v : Fin N) (hne : u ≠ v) : SimpleGraph N where
  adj x y := G.adj x y || (x == u && y == v) || (x == v && y == u)
  symm x y := by
    rw [G.symm]
    cases G.adj y x <;> cases (x == u) <;> cases (y == v) <;> cases (x == v) <;> cases (y == u) <;> simp
  loopless x := by
    rw [G.loopless]
    by_cases h1 : x = u <;> by_cases h2 : x = v <;> simp_all

/-- Number of missing ordered non-edges `(u, v)` with `u ≠ v` and `G.adj u v = false`. -/
def missingEdges {N : Nat} (G : SimpleGraph N) : Nat :=
  sumFin (fun u => countFin (fun v => decide (u ≠ v ∧ G.adj u v = false)))

theorem missingEdges_addEdge_lt {N : Nat} (G : SimpleGraph N) {u v : Fin N}
    (hne : u ≠ v) (hno : G.adj u v = false) :
    missingEdges (addEdge G u v hne) < missingEdges G := by
  unfold missingEdges
  have hle : ∀ x : Fin N,
      countFin (fun y => decide (x ≠ y ∧ (addEdge G u v hne).adj x y = false)) ≤
      countFin (fun y => decide (x ≠ y ∧ G.adj x y = false)) := by
    intro x
    apply countFin_le_of_imp
    intro y hy
    simp only [decide_eq_true_eq, addEdge, Bool.or_eq_false_iff] at hy ⊢
    exact ⟨hy.1, hy.2.1.1⟩
  have hlt_u :
      countFin (fun y => decide (u ≠ y ∧ (addEdge G u v hne).adj u y = false)) <
      countFin (fun y => decide (u ≠ y ∧ G.adj u y = false)) := by
    rw [countFin_eq_sumFin, countFin_eq_sumFin]
    -- Strictly smaller at `y = v`
    have haux : ∀ (l : List (Fin N)) (f g : Fin N → Nat),
        (∀ y ∈ l, f y ≤ g y) → (∃ y ∈ l, f y < g y) → (l.map f).sum < (l.map g).sum := by
      intro l f g hle' hex'
      induction l with
      | nil => rcases hex' with ⟨_, h, _⟩; cases h
      | cons a as ih =>
        rcases hex' with ⟨y, hy, hlt⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy'
        · have hrest := sum_map_le as f g (fun z hz => hle' z (by simp [hz]))
          simp; omega
        · have ha := hle' a (by simp)
          have hrest := ih (fun z hz => hle' z (by simp [hz])) ⟨y, hy', hlt⟩
          simp; omega
    apply haux (List.finRange N)
    · intro y _
      by_cases h1 : u ≠ y ∧ (addEdge G u v hne).adj u y = false
      · have h2 : u ≠ y ∧ G.adj u y = false := by
          simp only [addEdge, Bool.or_eq_false_iff] at h1; exact ⟨h1.1, h1.2.1.1⟩
        simp [h1, h2]
      · simp [h1]
    · refine ⟨v, List.mem_finRange v, ?_⟩
      have h1 : ¬ (u ≠ v ∧ (addEdge G u v hne).adj u v = false) := by simp [addEdge]
      have h2 : u ≠ v ∧ G.adj u v = false := ⟨hne, hno⟩
      simp [decide_eq_false h1, decide_eq_true h2]
  -- Lift strict inequality at `u` to `sumFin`
  have haux2 : ∀ (l : List (Fin N)) (f g : Fin N → Nat),
      (∀ x ∈ l, f x ≤ g x) → (∃ x ∈ l, f x < g x) → (l.map f).sum < (l.map g).sum := by
    intro l f g hle' hex'
    induction l with
    | nil => rcases hex' with ⟨_, h, _⟩; cases h
    | cons a as ih =>
      rcases hex' with ⟨y, hy, hlt⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy'
      · have hrest := sum_map_le as f g (fun z hz => hle' z (by simp [hz]))
        simp; omega
      · have ha := hle' a (by simp)
        have hrest := ih (fun z hz => hle' z (by simp [hz])) ⟨y, hy', hlt⟩
        simp; omega
  exact haux2 (List.finRange N) _ _ (fun x _ => hle x) ⟨u, List.mem_finRange u, hlt_u⟩

/-- If two distinct vertices in `G - S` are reachable from each other yet non-adjacent,
    then `G - S` contains an induced `P_3` (`a - b - c` with `a, c` non-adjacent). -/
private theorem exists_induced_P3 {N : Nat} {G : SimpleGraph N} {S : Fin N → Bool}
    {x y : Fin N} (hreach : Reachable G S x y) (hne : x ≠ y) (hno : G.adj x y = false) :
    ∃ a b c : Fin N, S a = false ∧ S b = false ∧ S c = false ∧
      G.adj a b = true ∧ G.adj b c = true ∧ G.adj a c = false ∧ a ≠ c := by
  induction hreach with
  | refl _ => exact absurd rfl hne
  | @step u v z hu huv hvz ih =>
    by_cases hvz_eq : v = z
    · subst hvz_eq; rw [huv] at hno; cases hno
    · by_cases hvz_adj : G.adj v z = true
      · exact ⟨u, v, z, hu, hvz.not_U_left, hvz.not_U_right, huv, hvz_adj, hno, hne⟩
      · have hvz_false : G.adj v z = false := Bool.eq_false_iff.mpr hvz_adj
        exact ih hvz_eq hvz_false

/-- Alternating walk from `b` starting with `m2`:
    `walk 0 = b`, `walk (2k+1) = m2 (walk (2k))`, `walk (2k+2) = m1 (walk (2k+1))`. -/
def altWalk {N : Nat} (m1 m2 : Fin N → Fin N) (b : Fin N) : Nat → Fin N
  | 0 => b
  | t + 1 => if t % 2 = 0 then m2 (altWalk m1 m2 b t) else m1 (altWalk m1 m2 b t)

/-- Case 2 of Lovász's proof: given `a - b - c` in `G` with `a c ∉ E(G)` and `b d ∉ E(G)`,
    and 1-factors `m1` of `G + ac` and `m2` of `G + bd`, construct a 1-factor of `G`. -/
private theorem lovasz_switch {N : Nat} (G : SimpleGraph N)
    {a b c d : Fin N} (hab : G.adj a b = true) (hbc : G.adj b c = true)
    (hac_ne : a ≠ c) (hac_no : G.adj a c = false)
    (hbd_ne : b ≠ d) (hbd_no : G.adj b d = false)
    {m1 m2 : Fin N → Fin N}
    (hm1 : IsOneFactor (addEdge G a c hac_ne) m1)
    (hm2 : IsOneFactor (addEdge G b d hbd_ne) m2) :
    HasOneFactor G := by
  have hab_ne : a ≠ b := fun h => by subst h; rw [G.loopless] at hab; cases hab
  have hbc_ne : b ≠ c := fun h => by subst h; rw [G.loopless] at hbc; cases hbc
  -- If `m1 a ≠ c`, then `m1` is already a 1-factor of `G`!
  by_cases hm1ac : m1 a = c
  · by_cases hm2bd : m2 b = d
    · -- Both `m1 a = c` and `m2 b = d`
      have hm1ca : m1 c = a := by rw [← hm1ac, (hm1 a).1]
      have hm2db : m2 d = b := by rw [← hm2bd, (hm2 b).1]
      -- Helper: any `m1`-edge not `{a, c}` is in `G`
      have hm1_G : ∀ x, x ≠ a → x ≠ c → G.adj x (m1 x) = true := by
        intro x hxa hxc
        have h := (hm1 x).2
        simp only [addEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (h | ⟨rfl, _⟩) | ⟨rfl, _⟩
        · exact h
        · exact absurd rfl hxa
        · exact absurd rfl hxc
      -- Helper: any `m2`-edge not `{b, d}` is in `G`
      have hm2_G : ∀ x, x ≠ b → x ≠ d → G.adj x (m2 x) = true := by
        intro x hxb hxd
        have h := (hm2 x).2
        simp only [addEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
        rcases h with (h | ⟨rfl, _⟩) | ⟨rfl, _⟩
        · exact h
        · exact absurd rfl hxb
        · exact absurd rfl hxd
      let w := altWalk m1 m2 b
      -- Helper: `w` step identities
      have hw_even : ∀ k, w (2 * k + 1) = m2 (w (2 * k)) := by
        intro k; simp [w, altWalk]
      have hw_odd : ∀ k, w (2 * k + 2) = m1 (w (2 * k + 1)) := by
        intro k; simp [w, altWalk]
      -- Helper: `m1 ∘ m2` is a bijection on `Fin N`, so every orbit is periodic (`∃ P > 0, w (2 * P) = b`)
      have hper : ∃ P : Nat, 0 < P ∧ w (2 * P) = b := by
        -- By pigeonhole on `k ↦ w (2 * k)` for `k ∈ 0..N`
        have hex_dup : ∃ i j : Nat, i < j ∧ j ≤ N ∧ w (2 * i) = w (2 * j) := by
          -- Build list of length `N + 1` in `Fin N`; cannot be `Nodup` since `length > N`
          let L : List (Fin N) := (List.range (N + 1)).map (fun k => w (2 * k))
          have hnot_nd : ¬ L.Nodup := by
            intro hnd
            have hle : L.length ≤ (List.finRange N).length := by
              have haux : ∀ (l1 l2 : List (Fin N)), l1.Nodup → (∀ z ∈ l1, z ∈ l2) → l1.length ≤ l2.length := by
                intro l1; induction l1 with
                | nil => intro _ _ _; simp
                | cons z zs ih =>
                  intro l2 hnd' hsub'
                  have hnd_c := List.nodup_cons.mp hnd'
                  have hz_m : z ∈ l2 := hsub' z (by simp)
                  have hle_e := ih (l2.erase z) hnd_c.2 (fun u hu =>
                    (List.mem_erase_of_ne (fun h => by subst h; exact hnd_c.1 hu)).mpr (hsub' u (by simp [hu])))
                  have hlen_e : (l2.erase z).length + 1 = l2.length := by
                    rw [List.length_erase_of_mem hz_m]
                    have := List.length_pos_of_mem hz_m; omega
                  simp; omega
              exact haux L (List.finRange N) hnd (fun z _ => List.mem_finRange z)
            have hlenL : L.length = N + 1 := by simp [L]
            have hlenF : (List.finRange N).length = N := List.length_finRange
            omega
          -- Extract indices `i < j ≤ N` from `¬ L.Nodup`
          have hdup_idx : ∀ (m : Nat) (f : Nat → Fin N),
              ¬ ((List.range m).map f).Nodup → ∃ i j, i < j ∧ j < m ∧ f i = f j := by
            intro m f
            induction m with
            | zero => intro h; exact absurd List.nodup_nil h
            | succ m ih =>
              intro hnot
              rw [List.range_succ, List.map_append, List.map_singleton] at hnot
              by_cases hnd_m : ((List.range m).map f).Nodup
              · have hmem : f m ∈ (List.range m).map f := by
                  apply Classical.byContradiction
                  intro hnm
                  apply hnot
                  rw [List.nodup_append]
                  refine ⟨hnd_m, (by simp), ?_⟩
                  intro x hx y hy hxy
                  simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hnm hx
                rcases List.mem_map.mp hmem with ⟨i, hi, heq⟩
                exact ⟨i, m, List.mem_range.mp hi, Nat.lt_succ_self m, heq⟩
              · rcases ih hnd_m with ⟨i, j, hij, hjm, heq⟩
                exact ⟨i, j, hij, Nat.lt_trans hjm (Nat.lt_succ_self m), heq⟩
          rcases hdup_idx (N + 1) (fun k => w (2 * k)) hnot_nd with ⟨i, j, hij, hjn, heq⟩
          exact ⟨i, j, hij, by omega, heq⟩
        rcases hex_dup with ⟨i, j, hij, _, heq⟩
        -- Cancel `m1 ∘ m2` `i` times!
        have hstep_inj : ∀ x y, m1 (m2 x) = m1 (m2 y) → x = y := by
          intro x y h; exact hm2.inj (hm1.inj h)
        have hcancel : ∀ k t1 t2, w (2 * (t1 + k)) = w (2 * (t2 + k)) → w (2 * t1) = w (2 * t2) := by
          intro k; induction k with
          | zero => intro t1 t2 h; exact h
          | succ k ih =>
            intro t1 t2 h
            have h1 : w (2 * (t1 + (k + 1))) = m1 (m2 (w (2 * (t1 + k)))) := by
              rw [show 2 * (t1 + (k + 1)) = 2 * (t1 + k) + 2 by omega, hw_odd, hw_even]
            have h2 : w (2 * (t2 + (k + 1))) = m1 (m2 (w (2 * (t2 + k)))) := by
              rw [show 2 * (t2 + (k + 1)) = 2 * (t2 + k) + 2 by omega, hw_odd, hw_even]
            rw [h1, h2] at h
            exact ih t1 t2 (hstep_inj _ _ h)
        have h0 : w (2 * 0) = w (2 * (j - i)) := by
          apply hcancel i 0 (j - i)
          simpa [show j - i + i = j by omega] using heq
        exact ⟨j - i, by omega, h0.symm⟩
      -- Now split on whether `a` or `c` ever appears on the alternating walk `w`!
      by_cases hhit : ∃ t : Nat, w t = a ∨ w t = c
      · -- Subcase B: Find minimum `T` with `w T = a ∨ w T = c`
        have hex_min : ∃ T : Nat, (w T = a ∨ w T = c) ∧ ∀ t < T, w t ≠ a ∧ w t ≠ c := by
          suffices ∀ k, (w k = a ∨ w k = c) → ∃ T, (w T = a ∨ w T = c) ∧ ∀ t < T, w t ≠ a ∧ w t ≠ c by
            rcases hhit with ⟨k, hk⟩; exact this k hk
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro hk
            by_cases hmin : ∀ t < k, w t ≠ a ∧ w t ≠ c
            · exact ⟨k, hk, hmin⟩
            · have hex' : ∃ t < k, w t = a ∨ w t = c := by
                apply Classical.byContradiction
                intro hno; apply hmin; intro t ht
                exact ⟨fun ha => hno ⟨t, ht, Or.inl ha⟩, fun hc => hno ⟨t, ht, Or.inr hc⟩⟩
              rcases hex' with ⟨t, htk, ht⟩
              exact ih t htk ht
        rcases hex_min with ⟨T, hT_hit, hT_min⟩
        -- Prove `T` is odd!
        have hT_pos : 0 < T := by
          cases T with
          | zero =>
            simp only [w, altWalk] at hT_hit
            rcases hT_hit with h | h
            · exact absurd h.symm hab_ne
            · exact absurd h hbc_ne
          | succ _ => exact Nat.succ_pos _
        have hT_odd : T % 2 = 1 := by
          by_cases hev : T % 2 = 0
          · let k := T / 2 - 1
            have hTk : T = 2 * k + 2 := by omega
            have hwT : w T = m1 (w (2 * k + 1)) := by rw [hTk, hw_odd]
            have hlt : 2 * k + 1 < T := by omega
            have ⟨hna, hnc⟩ := hT_min (2 * k + 1) hlt
            rcases hT_hit with ha | hc
            · rw [hwT] at ha
              have : w (2 * k + 1) = c := by
                have := congrArg m1 ha; rw [(hm1 _).1, hm1ac] at this; exact this
              exact absurd this hnc
            · rw [hwT] at hc
              have : w (2 * k + 1) = a := by
                have := congrArg m1 hc; rw [(hm1 _).1, hm1ca] at this; exact this
              exact absurd this hna
          · omega
        -- Let `z := w T` (so `z = a` or `z = c`, `G.adj z b = true`, `z ≠ b`, `other z ∉ seg`)
        let z := w T
        have hzb_adj : G.adj z b = true := by
          rcases hT_hit with hz | hz
          · simpa [z, hz] using hab
          · rw [G.symm]; simpa [z, hz] using hbc
        have hzb_ne : z ≠ b := fun h => by rw [h, G.loopless] at hzb_adj; cases hzb_adj
        let seg : Fin N → Prop := fun x => ∃ t ≤ T, w t = x
        -- `seg` is closed under `m2`!
        have hseg_m2 : ∀ x, seg x → seg (m2 x) := by
          rintro x ⟨t, ht, rfl⟩
          by_cases hte : t % 2 = 0
          · refine ⟨t + 1, by omega, ?_⟩
            have : t = 2 * (t / 2) := by omega
            rw [this, hw_even]
          · refine ⟨t - 1, by omega, ?_⟩
            let k := t / 2
            have ht2 : t = 2 * k + 1 := by omega
            have hsub : t - 1 = 2 * k := by omega
            rw [hsub, ht2, hw_even, (hm2 _).1]
        -- `seg \ {z, b}` is closed under `m1`!
        have hseg_m1 : ∀ x, seg x → x ≠ z → x ≠ b → seg (m1 x) ∧ m1 x ≠ z ∧ m1 x ≠ b := by
          rintro x ⟨t, ht, rfl⟩ hxz hxb
          have ht0 : 0 < t := by
            cases t with | zero => exact absurd rfl hxb | succ _ => exact Nat.succ_pos _
          have htT : t < T := by
            by_cases heq : t = T
            · subst heq; exact absurd rfl hxz
            · omega
          -- Since `T` is odd and `0 < t < T`, either `t = 2k+1` (so `t+1 < T` and `m1 (w t) = w (t+1)`)
          -- or `t = 2k+2` (so `0 < t-1 < T` and `m1 (w t) = w (t-1)`)!
          have hwt' : ∃ t', 0 < t' ∧ t' < T ∧ m1 (w t) = w t' := by
            by_cases hte : t % 2 = 0
            · refine ⟨t - 1, by omega, by omega, ?_⟩
              let k := t / 2 - 1
              have ht2 : t = 2 * k + 2 := by omega
              have hsub : t - 1 = 2 * k + 1 := by omega
              rw [hsub, ht2, hw_odd, (hm1 _).1]
            · refine ⟨t + 1, by omega, by omega, ?_⟩
              let k := t / 2
              have ht2 : t = 2 * k + 1 := by omega
              have hadd : t + 1 = 2 * k + 2 := by omega
              rw [hadd, ht2, hw_odd]
          rcases hwt' with ⟨t', ht'0, ht'T, hm1t⟩
          rw [hm1t]
          refine ⟨⟨t', by omega, rfl⟩, ?_, ?_⟩
          · -- `w t' ≠ z` by minimality of `T`!
            have ⟨hna, hnc⟩ := hT_min t' ht'T
            rcases hT_hit with hz | hz
            · simpa [z, hz] using hna
            · simpa [z, hz] using hnc
          · -- `w t' ≠ b`? WAIT: what if `w` revisited `b` at some `0 < t' < T`?!
            -- Even simpler: if `w t' = b` for some `0 < t' < T`, we can take `t` to be the
            -- LARGEST index `≤ T` with `w t = b`? NO — `w` NEVER visits `b` at an odd index
            -- unless `m2 b = d`... wait: `w` IS periodic! If `w (2k) = b` for `0 < 2k < T`,
            -- then `w (T - 2k) = z`, contradicting minimality of `T`!!
            -- And if `w (2k + 1) = b`: then `m2 (w (2k)) = b`, so `w (2k) = d`!
            -- Could `w` visit `b` at an ODD index `2k+1 < T`?!
            -- Let's check: `w 0 = b`, `w 1 = m2 b = d`. If `w (2k+1) = b`, then `m2 (w (2k)) = b`,
            -- so `w (2k) = m2 b = d = w 1`, so `w (2k - 1) = m1 d = w 2`, ..., so `w (2k + 1 - j) = w j`!
            -- Then `w (2k + 1 - 0) = w 0 = b` means the cycle reversed on itself — impossible since `m1` and `m2`
            -- are involutions without fixed points (`m1 x ≠ x`, `m2 x ≠ x`): at the midpoint `j = k`,
            -- `w (k + 1) = w k`, so either `m1 (w k) = w k` or `m2 (w k) = w k`, CONTRADICTION!!
            intro hwb
            by_cases hte' : t' % 2 = 0
            · -- `t' = 2 * k` with `0 < k` and `w (2 * k) = b`!
              -- Then `w (t + 2 * k) = w t` for all `t`, so `w (T - 2 * k) = w T = z`, contradicting `hT_min`!
              have hshift : ∀ s : Nat, w (s + t') = w s := by
                intro s
                induction s with
                | zero => simpa [w, altWalk] using hwb
                | succ s ih =>
                  have hpar : (s + t') % 2 = s % 2 := by omega
                  rw [show s + 1 + t' = (s + t') + 1 by omega]
                  simp only [w, altWalk, hpar]
                  split <;> exact congrArg _ ih
              have hle_t' : t' ≤ T := by omega
              have hEq : w (T - t') = w T := by
                have := (hshift (T - t')).symm; rwa [Nat.sub_add_cancel hle_t'] at this
              have ⟨hna, hnc⟩ := hT_min (T - t') (by omega)
              rcases hT_hit with hz | hz
              · exact hna (hEq.trans hz)
              · exact hnc (hEq.trans hz)
            · -- `t' = 2 * k + 1`: show by induction on `j` that `w (t' - j) = w j` for all `j ≤ t'`,
              -- then at `j = t' / 2`, `w (j + 1) = w j`, contradicting `m1`/`m2` fixed-point-free!
              have hrev : ∀ j, j ≤ t' → w (t' - j) = w j := by
                intro j
                induction j with
                | zero => intro _; simpa [w, altWalk] using hwb
                | succ j ih =>
                  intro hj
                  have hprev := ih (by omega)
                  have hsub : t' - j = (t' - (j + 1)) + 1 := by omega
                  by_cases hje : j % 2 = 0
                  · have hpar1 : (t' - (j + 1)) % 2 = 0 := by omega
                    have h1 : w (t' - j) = m2 (w (t' - (j + 1))) := by
                      rw [hsub]; simp only [w, altWalk, hpar1, ↓reduceIte]
                    have h2 : w (j + 1) = m2 (w j) := by
                      simp only [w, altWalk, hje, ↓reduceIte]
                    have h3 := congrArg m2 hprev
                    rw [h1, (hm2 _).1] at h3
                    exact h3.trans h2.symm
                  · have hpar1 : (t' - (j + 1)) % 2 = 1 := by omega
                    have h1 : w (t' - j) = m1 (w (t' - (j + 1))) := by
                      rw [hsub]; simp only [w, altWalk, show ¬ ((t' - (j + 1)) % 2 = 0) by omega, ↓reduceIte]
                    have h2 : w (j + 1) = m1 (w j) := by
                      simp only [w, altWalk, hje, ↓reduceIte]
                    have h3 := congrArg m1 hprev
                    rw [h1, (hm1 _).1] at h3
                    exact h3.trans h2.symm
              let mid := t' / 2
              have hmid : t' - mid = mid + 1 := by omega
              have hEq := hrev mid (by omega)
              rw [hmid] at hEq
              by_cases hme : mid % 2 = 0
              · have h1 : w (mid + 1) = m2 (w mid) := by change altWalk m1 m2 b (mid + 1) = _; simp [altWalk, hme, w]
                rw [h1] at hEq; exact hm2.ne_self (w mid) hEq
              · have h1 : w (mid + 1) = m1 (w mid) := by change altWalk m1 m2 b (mid + 1) = _; simp [altWalk, hme, w]
                rw [h1] at hEq; exact hm1.ne_self (w mid) hEq
        -- Also `b ∈ seg` and `d ∈ seg`!
        have hb_seg : seg b := ⟨0, Nat.zero_le _, rfl⟩
        have hd_seg : seg d := ⟨1, hT_pos, by simp [w, altWalk, hm2bd]⟩
        -- Define the new 1-factor `m` of `G`!
        let m : Fin N → Fin N := fun x =>
          if x = z then b
          else if x = b then z
          else if decide (seg x) then m1 x
          else m2 x
        refine ⟨m, fun x => ?_⟩
        by_cases hxz : x = z
        · subst hxz
          simp only [m, ↓reduceIte, ite_eq_right hzb_ne.symm]
          exact ⟨by simp, hzb_adj⟩
        · by_cases hxb : x = b
          · subst hxb
            simp only [m, ite_eq_right hzb_ne.symm, ↓reduceIte]
            exact ⟨by simp, by rw [G.symm]; exact hzb_adj⟩
          · by_cases hxs : seg x
            · have ⟨hm1s, hm1z, hm1b⟩ := hseg_m1 x hxs hxz hxb
              simp only [m, ite_eq_right hxz, ite_eq_right hxb, decide_eq_true hxs, ↓reduceIte,
                         ite_eq_right hm1z, ite_eq_right hm1b, decide_eq_true hm1s]
              refine ⟨(hm1 x).1, ?_⟩
              -- `x ∈ seg` and `x ≠ z`, so `x ≠ a` and `x ≠ c`!
              rcases hxs with ⟨t, ht, rfl⟩
              have htT : t < T := by
                by_cases heq : t = T
                · subst heq; exact absurd rfl hxz
                · omega
              have ⟨hna, hnc⟩ := hT_min t htT
              exact hm1_G (w t) hna hnc
            · have hns2 : ¬ seg (m2 x) := fun h => hxs (by simpa [(hm2 x).1] using hseg_m2 (m2 x) h)
              have hm2z : m2 x ≠ z := fun h => hns2 (h ▸ ⟨T, Nat.le_refl _, rfl⟩)
              have hm2b : m2 x ≠ b := fun h => hns2 (h ▸ hb_seg)
              simp only [m, ite_eq_right hxz, ite_eq_right hxb, decide_eq_false hxs, Bool.false_eq_true, ↓reduceIte,
                         ite_eq_right hm2z, ite_eq_right hm2b, decide_eq_false hns2]
              refine ⟨(hm2 x).1, ?_⟩
              have hxd : x ≠ d := fun h => hxs (h ▸ hd_seg)
              exact hm2_G x hxb hxd
      · -- Subcase A: Neither `a` nor `c` is ever on `w`!
        let inB : Fin N → Prop := fun x => ∃ t : Nat, w t = x
        have hinB_m2 : ∀ x, inB x → inB (m2 x) := by
          rintro x ⟨t, rfl⟩
          by_cases hte : t % 2 = 0
          · refine ⟨t + 1, ?_⟩
            have : t = 2 * (t / 2) := by omega
            rw [this, hw_even]
          · refine ⟨t - 1, ?_⟩
            let k := t / 2
            have ht2 : t = 2 * k + 1 := by omega
            have hsub : t - 1 = 2 * k := by omega
            rw [hsub, ht2, hw_even, (hm2 _).1]
        have hinB_m1 : ∀ x, inB x → inB (m1 x) := by
          rintro x ⟨t, rfl⟩
          by_cases hte : t % 2 = 0
          · cases t with
            | zero =>
              -- `w 0 = b = w (2 * P)`, so `m1 b = w (2 * P - 1)`!
              rcases hper with ⟨P, hP, hPw⟩
              refine ⟨2 * P - 1, ?_⟩
              have h2P : 2 * P = 2 * (P - 1) + 2 := by omega
              have hsub : 2 * P - 1 = 2 * (P - 1) + 1 := by omega
              rw [h2P, hw_odd] at hPw
              have := congrArg m1 hPw
              rw [(hm1 _).1] at this
              simpa [w, altWalk, hsub] using this
            | succ t' =>
              refine ⟨t', ?_⟩
              let k := t' / 2
              have ht2 : t' + 1 = 2 * k + 2 := by omega
              have ht1 : t' = 2 * k + 1 := by omega
              rw [ht2, hw_odd, (hm1 _).1, ht1]
          · refine ⟨t + 1, ?_⟩
            let k := t / 2
            have ht1 : t = 2 * k + 1 := by omega
            have ht2 : t + 1 = 2 * k + 2 := by omega
            rw [ht2, ht1, hw_odd]
        have hb_inB : inB b := ⟨0, rfl⟩
        have hd_inB : inB d := ⟨1, by simp [w, altWalk, hm2bd]⟩
        let m : Fin N → Fin N := fun x => if decide (inB x) then m1 x else m2 x
        refine ⟨m, fun x => ?_⟩
        by_cases hxb : inB x
        · have hm1b := hinB_m1 x hxb
          simp only [m, decide_eq_true hxb, decide_eq_true hm1b, ↓reduceIte]
          refine ⟨(hm1 x).1, ?_⟩
          rcases hxb with ⟨t, rfl⟩
          have hna : w t ≠ a := fun h => hhit ⟨t, Or.inl h⟩
          have hnc : w t ≠ c := fun h => hhit ⟨t, Or.inr h⟩
          exact hm1_G (w t) hna hnc
        · have hm2nb : ¬ inB (m2 x) := fun h => hxb (by simpa [(hm2 x).1] using hinB_m2 (m2 x) h)
          simp only [m, decide_eq_false hxb, decide_eq_false hm2nb, Bool.false_eq_true, ↓reduceIte]
          refine ⟨(hm2 x).1, ?_⟩
          have hx_ne_b : x ≠ b := fun h => hxb (h ▸ hb_inB)
          have hx_ne_d : x ≠ d := fun h => hxb (h ▸ hd_inB)
          exact hm2_G x hx_ne_b hx_ne_d
    · -- `m2 b ≠ d`: `m2` is already a 1-factor of `G`!
      refine ⟨m2, fun x => ⟨(hm2 x).1, ?_⟩⟩
      have h := (hm2 x).2
      simp only [addEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
      rcases h with (h | ⟨hxb, hbd⟩) | ⟨hxd, hdb⟩
      · exact h
      · subst hxb; exact absurd hbd hm2bd
      · subst hxd; have : m2 b = x := by rw [← hdb, (hm2 x).1]
        exact absurd this hm2bd
  · -- `m1 a ≠ c`: `m1` is already a 1-factor of `G`!
    refine ⟨m1, fun x => ⟨(hm1 x).1, ?_⟩⟩
    have h := (hm1 x).2
    simp only [addEdge, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    rcases h with (h | ⟨hxa, hac⟩) | ⟨hxc, hca⟩
    · exact h
    · subst hxa; exact absurd hac hm1ac
    · subst hxc; have : m1 a = x := by rw [← hca, (hm1 x).1]
      exact absurd this hm1ac

/-- **Sufficiency of Tutte's 1-Factor Theorem** (Lovász 1975). -/
theorem tutte_implies_hasOneFactor {N : Nat} (G : SimpleGraph N)
    (htutte : TutteCondition G) : HasOneFactor G := by
  suffices ∀ k, ∀ (G : SimpleGraph N), missingEdges G = k → TutteCondition G → HasOneFactor G by
    exact this (missingEdges G) G rfl htutte
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro G hk htutte
    -- `N` is even (apply Tutte's condition to `U = ∅`)
    have hevenN : N % 2 = 0 := by
      have h0 := htutte (fun _ => false)
      have hc0 : countFin (fun _ : Fin N => false) = 0 := by
        unfold countFin; simp
      rw [hc0] at h0
      have hpar := oddCompCount_add_countFin_mod2 G (fun _ => false)
      rw [hc0] at hpar
      omega
    -- Let `S` be the set of universal vertices of `G`
    let S : Fin N → Bool := fun v => decide (∀ w : Fin N, w ≠ v → G.adj v w = true)
    have huniv : ∀ s, S s = true → ∀ w, w ≠ s → G.adj s w = true := by
      intro s hs; exact of_decide_eq_true hs
    by_cases hcl : ∀ x y, Reachable G S x y → x ≠ y → G.adj x y = true
    · exact clique_components_hasOneFactor G S huniv hcl (htutte S) hevenN
    · -- Non-clique component of `G - S`: extract induced `P_3` (`a - b - c`) and `d ≠ b` non-adjacent to `b`
      have hex_nonadj : ∃ x y, Reachable G S x y ∧ x ≠ y ∧ G.adj x y = false := by
        apply Classical.byContradiction
        intro hno; apply hcl; intro x y hxy hne
        cases hadj : G.adj x y with
        | true => rfl
        | false => exact absurd ⟨x, y, hxy, hne, hadj⟩ hno
      rcases hex_nonadj with ⟨x, y, hxy, hne, hno⟩
      rcases exists_induced_P3 hxy hne hno with ⟨a, b, c, _, hSb, _, hab, hbc, hac_no, hac_ne⟩
      have hex_d : ∃ d : Fin N, d ≠ b ∧ G.adj b d = false := by
        apply Classical.byContradiction
        intro hno'
        have hall : ∀ w : Fin N, w ≠ b → G.adj b w = true := by
          intro w hw
          cases hadj : G.adj b w with
          | true => rfl
          | false => exact absurd ⟨w, hw, hadj⟩ hno'
        have hSt : S b = true := decide_eq_true hall
        rw [hSt] at hSb; cases hSb
      rcases hex_d with ⟨d, hdb_ne, hbd_no⟩
      have hbd_ne : b ≠ d := hdb_ne.symm
      let G1 := addEdge G a c hac_ne
      let G2 := addEdge G b d hbd_ne
      have ht1 : TutteCondition G1 := fun U =>
        Nat.le_trans (oddCompCount_mono_edge G G1 (fun u v h => by simp [G1, addEdge, h]) U) (htutte U)
      have ht2 : TutteCondition G2 := fun U =>
        Nat.le_trans (oddCompCount_mono_edge G G2 (fun u v h => by simp [G2, addEdge, h]) U) (htutte U)
      have hlt1 : missingEdges G1 < k := hk ▸ missingEdges_addEdge_lt G hac_ne hac_no
      have hlt2 : missingEdges G2 < k := hk ▸ missingEdges_addEdge_lt G hbd_ne hbd_no
      rcases ih (missingEdges G1) hlt1 G1 rfl ht1 with ⟨m1, hm1⟩
      rcases ih (missingEdges G2) hlt2 G2 rfl ht2 with ⟨m2, hm2⟩
      exact lovasz_switch G hab hbc hac_ne hac_no hbd_ne hbd_no hm1 hm2

/-- **Tutte's 1-Factor Theorem** for finite simple graphs. -/
theorem tutte_one_factor_iff {N : Nat} (G : SimpleGraph N) :
    HasOneFactor G ↔ TutteCondition G :=
  ⟨hasOneFactor_implies_tutte, tutte_implies_hasOneFactor G⟩

end Pseudograph
