/-
MO513798/BubbleOrbit.lean
Exact orbit count of pairingPerm for bubbleWord (2 * m + 1):
  orbitCount (pairingPerm (2 * m + 1) (bubbleWord (2 * m + 1))) = m * (m + 1).
Pure Lean 4.36.0 (zero Mathlib, autoImplicit = false).
-/

import MO513798.PairingGraph
import MO513798.BubbleCycles
import MO513798.OrbitCount

namespace MO513798

theorem lineHalfEdgesAux_append (n l : Nat) (u v xs : List Nat) :
    lineHalfEdgesAux n l (u ++ v) xs =
      lineHalfEdgesAux n l u xs ++ lineHalfEdgesAux n l v (applySwaps u xs) := by
  induction u generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    dsimp [lineHalfEdgesAux, applySwaps]
    by_cases hk : k + 1 < xs.length
    · simp only [hk, ↓reduceDIte]
      cases stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) with
      | none => exact ih (swapAdj k xs)
      | some e =>
        rw [ih (swapAdj k xs)]
        rfl
    · simp only [hk, ↓reduceDIte]
      exact ih (swapAdj k xs)

theorem swapAdj_append_left (k : Nat) (xs ys : List Nat) (hk : k + 1 < xs.length) :
    swapAdj k (xs ++ ys) = swapAdj k xs ++ ys := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases rest with
    | nil => simp at hk
    | cons y rest' =>
      cases k with
      | zero => rfl
      | succ k =>
        change swapAdj (k + 1) (x :: ((y :: rest') ++ ys)) = swapAdj (k + 1) (x :: (y :: rest')) ++ ys
        rw [swapAdj_succ_cons_of_ne_nil k x (by simp), swapAdj_succ_cons_of_ne_nil k x (by simp)]
        rw [ih k (by simp at hk ⊢; omega)]
        rfl

theorem applySwaps_append_left {m : Nat} (w xs ys : List Nat)
    (hlen : xs.length = m) (hw : ValidWord m w) :
    applySwaps w (xs ++ ys) = applySwaps w xs ++ ys := by
  induction w generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    dsimp [applySwaps]
    have hk : k + 1 < xs.length := by rw [hlen]; exact hw.1
    rw [swapAdj_append_left k xs ys hk]
    exact ih (swapAdj k xs) (by rw [swapAdj_length, hlen]) hw.2

def castHE (n m : Nat) (h : n ≤ m) (x : Fin (n * (n - 1))) : Fin (m * (m - 1)) :=
  ⟨x.val, Nat.lt_of_lt_of_le x.isLt (Nat.mul_le_mul h (Nat.sub_le_sub_right h 1))⟩

theorem castHE_inj {n m : Nat} (h : n ≤ m) {x y : Fin (n * (n - 1))}
    (heq : castHE n m h x = castHE n m h y) : x = y := by
  have hval : (castHE n m h x).val = (castHE n m h y).val := congrArg Fin.val heq
  exact Fin.ext hval

theorem castHE_halfEdgeOf (n m : Nat) (h : n ≤ m) (a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    castHE n m h (halfEdgeOf n a b ha hb hab) =
      halfEdgeOf m a b (Nat.lt_of_lt_of_le ha h) (Nat.lt_of_lt_of_le hb h) hab :=
  rfl

theorem stepHalfEdge_mono (n m : Nat) (h : n ≤ m) (l a b : Nat) (_hl : l < n) (ha : a < n) (hb : b < n) :
    stepHalfEdge m l a b = (stepHalfEdge n l a b).map (castHE n m h) := by
  by_cases hab : a ≠ b
  · by_cases hal : a = l
    · rw [stepHalfEdge_left ha hb hab hal,
          stepHalfEdge_left (Nat.lt_of_lt_of_le ha h) (Nat.lt_of_lt_of_le hb h) hab hal]
      rfl
    · by_cases hbl : b = l
      · rw [stepHalfEdge_right ha hb hab hal hbl,
            stepHalfEdge_right (Nat.lt_of_lt_of_le ha h) (Nat.lt_of_lt_of_le hb h) hab hal hbl]
        rfl
      · rw [stepHalfEdge_none hal hbl, stepHalfEdge_none hal hbl]; rfl
  · have h1 : stepHalfEdge m l a b = none := by
      dsimp [stepHalfEdge]; simp [Nat.lt_of_lt_of_le ha h, Nat.lt_of_lt_of_le hb h, hab]
    have h2 : stepHalfEdge n l a b = none := by
      dsimp [stepHalfEdge]; simp [ha, hb, hab]
    rw [h1, h2]; rfl

theorem lineHalfEdgesAux_append_left (n m : Nat) (h : n ≤ m) (l : Nat) (hl : l < n)
    (w xs ys : List Nat) (hlen : xs.length = n) (hw : ValidWord n w) (hlt : ∀ x ∈ xs, x < n) :
    lineHalfEdgesAux m l w (xs ++ ys) = (lineHalfEdgesAux n l w xs).map (castHE n m h) := by
  induction w generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    have hk : k + 1 < xs.length := by rw [hlen]; exact hw.1
    have hk' : k + 1 < (xs ++ ys).length := by rw [List.length_append]; omega
    have ha_lt : xs[k]'(by omega) < n := hlt _ (List.getElem_mem _)
    have hb_lt : xs[k + 1]'hk < n := hlt _ (List.getElem_mem _)
    have hget1 : (xs ++ ys)[k]'(by omega) = xs[k]'(by omega) := List.getElem_append_left (by omega)
    have hget2 : (xs ++ ys)[k + 1]'hk' = xs[k + 1]'hk := List.getElem_append_left hk
    dsimp [lineHalfEdgesAux]
    simp only [hk', hk, ↓reduceDIte, hget1, hget2]
    rw [stepHalfEdge_mono n m h l _ _ hl ha_lt hb_lt, swapAdj_append_left k xs ys hk]
    have ihk := ih (swapAdj k xs) (by rw [swapAdj_length, hlen]) hw.2
      (fun z hz => hlt z ((swapAdj_mem_iff k z xs).mp hz))
    cases stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) with
    | none => exact ihk
    | some e => dsimp [Option.map, List.map]; rw [ihk]

theorem lineHalfEdgesAux_append_none (n m : Nat) (l : Nat) (hl : n ≤ l)
    (w xs ys : List Nat) (hlen : xs.length = n) (hw : ValidWord n w) (hlt : ∀ x ∈ xs, x < n) :
    lineHalfEdgesAux m l w (xs ++ ys) = [] := by
  induction w generalizing xs with
  | nil => rfl
  | cons k ks ih =>
    have hk : k + 1 < xs.length := by rw [hlen]; exact hw.1
    have hk' : k + 1 < (xs ++ ys).length := by rw [List.length_append]; omega
    have ha_lt : xs[k]'(by omega) < n := hlt _ (List.getElem_mem _)
    have hb_lt : xs[k + 1]'hk < n := hlt _ (List.getElem_mem _)
    have hget1 : (xs ++ ys)[k]'(by omega) = xs[k]'(by omega) := List.getElem_append_left (by omega)
    have hget2 : (xs ++ ys)[k + 1]'hk' = xs[k + 1]'hk := List.getElem_append_left hk
    dsimp [lineHalfEdgesAux]
    simp only [hk', ↓reduceDIte, hget1, hget2]
    rw [stepHalfEdge_none (by omega) (by omega), swapAdj_append_left k xs ys hk]
    exact ih (swapAdj k xs) (by rw [swapAdj_length, hlen]) hw.2
      (fun z hz => hlt z ((swapAdj_mem_iff k z xs).mp hz))

theorem swapAdj_pref_push (x : Nat) (pref rest : List Nat) (hrest : rest ≠ []) :
    swapAdj pref.length (pref ++ x :: rest) =
      pref ++ rest.head hrest :: x :: rest.tail := by
  cases rest with
  | nil => exact absurd rfl hrest
  | cons y ys =>
    induction pref with
    | nil => rfl
    | cons p ps ih =>
      change swapAdj (ps.length + 1) (p :: (ps ++ x :: y :: ys)) = p :: (ps ++ y :: x :: ys)
      rw [swapAdj_succ_cons_of_ne_nil ps.length p (by simp), ih]
      rfl

def heRow (n l : Nat) (hl : l < n) (hn : 2 ≤ n) (z : Nat) : Fin (n * (n - 1)) :=
  if h : z < n ∧ z ≠ l then halfEdgeOf n l z hl h.1 h.2.symm
  else ⟨0, by
    have : 1 ≤ n - 1 := by omega
    exact Nat.mul_pos (by omega) this⟩

theorem heRow_eq (n l : Nat) (hl : l < n) (hn : 2 ≤ n) (z : Nat) (hz : z < n) (hzl : z ≠ l) :
    heRow n l hl hn z = halfEdgeOf n l z hl hz hzl.symm := by
  dsimp [heRow]; simp [hz, hzl]

theorem lineHalfEdgesAux_range'_self (n x : Nat) (hx : x < n) (hn : 2 ≤ n) (pref rest : List Nat)
    (hlt : ∀ z ∈ rest, z < n) (hne : ∀ z ∈ rest, z ≠ x) :
    lineHalfEdgesAux n x (List.range' pref.length rest.length) (pref ++ x :: rest) =
      rest.map (heRow n x hx hn) := by
  induction rest generalizing pref with
  | nil => rfl
  | cons y ys ih =>
    have hy : y < n := hlt y List.mem_cons_self
    have hyn : y ≠ x := hne y List.mem_cons_self
    have hk : pref.length + 1 < (pref ++ x :: y :: ys).length := by simp
    have hget1 : (pref ++ x :: y :: ys)[pref.length]'(by omega) = x := by simp
    have hget2 : (pref ++ x :: y :: ys)[pref.length + 1]'hk = y := by
      simp [List.getElem_append_right]
    dsimp [List.length, List.range', lineHalfEdgesAux]
    simp only [hk, ↓reduceDIte, hget1, hget2]
    rw [stepHalfEdge_left hx hy hyn.symm rfl, ← heRow_eq n x hx hn y hy hyn]
    have hsw : swapAdj pref.length (pref ++ x :: y :: ys) = (pref ++ [y]) ++ x :: ys := by
      rw [swapAdj_pref_push x pref (y :: ys) (by simp)]
      simp [List.append_assoc]
    rw [hsw]
    have ih' := ih (pref ++ [y])
      (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
      (fun z hz => hne z (List.mem_cons_of_mem _ hz))
    have hlen : (pref ++ [y]).length = pref.length + 1 := by simp
    rw [hlen] at ih'
    rw [ih']; rfl

theorem lineHalfEdgesAux_range'_other (n l x : Nat) (hl : l < n) (hx : x < n) (hlx : l ≠ x)
    (pref rest : List Nat) (hnd : rest.Nodup)
    (hlt : ∀ z ∈ rest, z < n) (hne : ∀ z ∈ rest, z ≠ x) :
    lineHalfEdgesAux n l (List.range' pref.length rest.length) (pref ++ x :: rest) =
      if l ∈ rest then [halfEdgeOf n l x hl hx hlx] else [] := by
  induction rest generalizing pref with
  | nil => rfl
  | cons y ys ih =>
    rw [List.nodup_cons] at hnd
    have hy : y < n := hlt y List.mem_cons_self
    have hk : pref.length + 1 < (pref ++ x :: y :: ys).length := by simp
    have hget1 : (pref ++ x :: y :: ys)[pref.length]'(by omega) = x := by simp
    have hget2 : (pref ++ x :: y :: ys)[pref.length + 1]'hk = y := by
      simp [List.getElem_append_right]
    have hsw : swapAdj pref.length (pref ++ x :: y :: ys) = (pref ++ [y]) ++ x :: ys := by
      rw [swapAdj_pref_push x pref (y :: ys) (by simp)]
      simp [List.append_assoc]
    have ih' := ih (pref ++ [y]) hnd.2
      (fun z hz => hlt z (List.mem_cons_of_mem _ hz))
      (fun z hz => hne z (List.mem_cons_of_mem _ hz))
    have hlen : (pref ++ [y]).length = pref.length + 1 := by simp
    dsimp [List.length, List.range', lineHalfEdgesAux]
    simp only [hk, ↓reduceDIte, hget1, hget2]
    by_cases hyl : y = l
    · subst hyl
      rw [stepHalfEdge_right hx hl hlx.symm hlx.symm rfl, hsw, ← hlen, ih']
      simp [hnd.1]
    · rw [stepHalfEdge_none hlx.symm hyl, hsw, ← hlen, ih']
      have hmem_iff : (l ∈ y :: ys ↔ l ∈ ys) := by
        constructor <;> intro hm
        · rcases List.mem_cons.mp hm with rfl | hrest
          · exact absurd rfl hyl
          · exact hrest
        · exact List.mem_cons_of_mem _ hm
      simp [hmem_iff]

theorem revList_succ (n : Nat) : revList (n + 1) = n :: revList n := by
  dsimp [revList]; rw [List.range_succ, List.reverse_append]; rfl

theorem lineHalfEdges_bubbleWord_lt (n l : Nat) (hl : l < n) :
    lineHalfEdges (n + 1) l (bubbleWord (n + 1)) =
      halfEdgeOf (n + 1) l n (by omega) (by omega) (by omega) ::
        (lineHalfEdges n l (bubbleWord n)).map (castHE n (n + 1) (by omega)) := by
  dsimp [lineHalfEdges, bubbleWord]
  rw [revList_succ n, lineHalfEdgesAux_append]
  have hpass : lineHalfEdgesAux (n + 1) l (bubblePass n) (n :: revList n) =
      [halfEdgeOf (n + 1) l n (by omega) (by omega) (by omega)] := by
    have h1 := lineHalfEdgesAux_range'_other (n + 1) l n (by omega) (by omega) (by omega)
      [] (revList n) (revList_nodup n)
      (fun z hz => Nat.lt_succ_of_lt (revList_mem_lt n z hz))
      (fun z hz => Nat.ne_of_lt (revList_mem_lt n z hz))
    simp only [List.length_nil, revList_length, List.nil_append] at h1
    have hmem : l ∈ revList n := by dsimp [revList]; rw [List.mem_reverse, List.mem_range]; exact hl
    dsimp [bubblePass]; rw [List.range_eq_range', h1]; simp [hmem]
  have hsw : applySwaps (bubblePass n) (n :: revList n) = revList n ++ [n] := by
    rw [← revList_succ n]; exact applySwaps_bubblePass n
  rw [hpass, hsw]
  rw [lineHalfEdgesAux_append_left n (n + 1) (by omega) l hl (bubbleWord n) (revList n) [n]
    (revList_length n) (bubbleWord_validWord n) (revList_mem_lt n)]
  rfl

theorem lineHalfEdges_bubbleWord_succ2_lt (n l : Nat) (hl : l < n) :
    lineHalfEdges (n + 2) l (bubbleWord (n + 2)) =
      halfEdgeOf (n + 2) l (n + 1) (by omega) (by omega) (by omega) ::
      halfEdgeOf (n + 2) l n (by omega) (by omega) (by omega) ::
        (lineHalfEdges n l (bubbleWord n)).map (castHE n (n + 2) (by omega)) := by
  rw [lineHalfEdges_bubbleWord_lt (n + 1) l (by omega)]
  rw [lineHalfEdges_bubbleWord_lt n l hl]
  simp only [List.map_cons, List.map_map]
  rfl

theorem allLinePairs_mem_iff (n : Nat) (w : List Nat) (a b : Fin (n * (n - 1))) :
    (a, b) ∈ allLinePairs n w ↔ ∃ l < n, (a, b) ∈ adjPairs (lineHalfEdges n l w) := by
  dsimp [allLinePairs]
  rw [List.mem_flatMap]
  simp [List.mem_range]

theorem allLinePairs_symm (n : Nat) (w : List Nat) (a b : Fin (n * (n - 1))) :
    (a, b) ∈ allLinePairs n w → (b, a) ∈ allLinePairs n w := by
  intro h
  rw [allLinePairs_mem_iff] at h ⊢
  rcases h with ⟨l, hl, hab⟩
  rw [adjPairs_mem_iff] at hab
  rcases hab with ⟨r, hr, hxy⟩
  refine ⟨l, hl, (adjPairs_mem_iff _ _ _).mpr ⟨r, hr, ?_⟩⟩
  rcases hxy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩

theorem allLinePairs_uniq (n : Nat) (w : List Nat) (hred : IsReducedFor (revList n) w)
    (a b c : Fin (n * (n - 1))) :
    (a, b) ∈ allLinePairs n w → (a, c) ∈ allLinePairs n w → b = c := by
  intro h1 h2
  rw [allLinePairs_mem_iff] at h1 h2
  rcases h1 with ⟨l1, _, hab⟩
  rcases h2 with ⟨l2, _, hac⟩
  rw [adjPairs_mem_iff] at hab hac
  rcases hab with ⟨r1, hr1, hxy1⟩
  rcases hac with ⟨r2, hr2, hxy2⟩
  have ha1 : a ∈ lineHalfEdges n l1 w := by
    rcases hxy1 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _
  have ha2 : a ∈ lineHalfEdges n l2 w := by
    rcases hxy2 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> exact List.getElem_mem _
  have hl : l1 = l2 := by
    by_cases hne : l1 = l2
    · exact hne
    · exact absurd (lineHalfEdges_disjoint n l1 l2 w hne hred a ha1 ha2) False.elim
  subst hl
  have hnd := lineHalfEdges_nodup n l1 w hred
  rcases hxy1 with ⟨h1a, h1b⟩ | ⟨h1b, h1a⟩ <;> rcases hxy2 with ⟨h2a, h2c⟩ | ⟨h2c, h2a⟩
  · have hr : 2 * r1 = 2 * r2 := by
      by_cases hne : 2 * r1 = 2 * r2
      · exact hne
      · exact absurd (h1a.trans h2a.symm) (nodup_getElem_ne hnd (by omega) (by omega) hne)
    have : r1 = r2 := by omega
    subst this; exact h1b.symm.trans h2c
  · have hr : 2 * r1 = 2 * r2 + 1 := by
      by_cases hne : 2 * r1 = 2 * r2 + 1
      · exact hne
      · exact absurd (h1a.trans h2a.symm) (nodup_getElem_ne hnd (by omega) (by omega) hne)
    omega
  · have hr : 2 * r1 + 1 = 2 * r2 := by
      by_cases hne : 2 * r1 + 1 = 2 * r2
      · exact hne
      · exact absurd (h1a.trans h2a.symm) (nodup_getElem_ne hnd (by omega) (by omega) hne)
    omega
  · have hr : 2 * r1 + 1 = 2 * r2 + 1 := by
      by_cases hne : 2 * r1 + 1 = 2 * r2 + 1
      · exact hne
      · exact absurd (h1a.trans h2a.symm) (nodup_getElem_ne hnd (by omega) (by omega) hne)
    have : r1 = r2 := by omega
    subst this; exact h1b.symm.trans h2c

theorem lookupPair_eq_of_mem_uniq {α : Type} [DecidableEq α] (ps : List (α × α))
    (huniq : ∀ a b c, (a, b) ∈ ps → (a, c) ∈ ps → b = c)
    (a b : α) (hm : (a, b) ∈ ps) : lookupPair ps a = b := by
  dsimp [lookupPair]
  cases hf : ps.find? (fun p => decide (p.1 = a)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf (a, b) hm
    simp at this
  | some p =>
    have hp_mem := List.mem_of_find?_eq_some hf
    have hp_eq : p.1 = a := of_decide_eq_true (List.find?_some (p := fun (p : α × α) => decide (p.1 = a)) hf)
    exact huniq a p.2 b (by rw [← hp_eq]; exact hp_mem) hm

theorem ilineFin_eq_of_mem (n : Nat) (w : List Nat) (hred : IsReducedFor (revList n) w)
    (a b : Fin (n * (n - 1))) (hm : (a, b) ∈ allLinePairs n w) :
    ilineFin n w a = b :=
  lookupPair_eq_of_mem_uniq (allLinePairs n w) (allLinePairs_uniq n w hred) a b hm

theorem nodup_flatMap_range {α : Type} (n : Nat) (f : Nat → List α)
    (hnd : ∀ l < n, (f l).Nodup)
    (hdisj : ∀ l1 l2, l1 < n → l2 < n → l1 ≠ l2 → ∀ z, z ∈ f l1 → z ∈ f l2 → False) :
    ((List.range n).flatMap f).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    have ih' := ih (fun l hl => hnd l (by omega))
      (fun l1 l2 h1 h2 => hdisj l1 l2 (by omega) (by omega))
    have hnd_last : (f n).Nodup := hnd n (by omega)
    rw [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    -- Need List.nodup_append
    suffices h : ∀ (xs ys : List α), xs.Nodup → ys.Nodup → (∀ z ∈ xs, z ∉ ys) → (xs ++ ys).Nodup by
      apply h _ _ ih' hnd_last
      intro z hz1 hz2
      rw [List.mem_flatMap] at hz1
      rcases hz1 with ⟨l, hl, hzl⟩
      rw [List.mem_range] at hl
      exact hdisj l n (by omega) (by omega) (by omega) z hzl hz2
    intro xs ys hx hy hdis
    induction xs with
    | nil => exact hy
    | cons a as iha =>
      rw [List.nodup_cons] at hx; rw [List.cons_append, List.nodup_cons]
      refine ⟨?_, iha hx.2 (fun z hz => hdis z (List.mem_cons_of_mem _ hz))⟩
      intro hm
      rcases List.mem_append.mp hm with h1 | h2
      · exact hx.1 h1
      · exact hdis a List.mem_cons_self h2

theorem length_flatMap_range_const {α : Type} (n c : Nat) (f : Nat → List α)
    (hlen : ∀ l < n, (f l).length = c) :
    ((List.range n).flatMap f).length = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append,
        List.flatMap_cons, List.flatMap_nil, List.append_nil,
        ih (fun l hl => hlen l (by omega)), hlen n (by omega), Nat.succ_mul]

theorem mem_allLineHalfEdges (n : Nat) (w : List Nat) (hred : IsReducedFor (revList n) w)
    (x : Fin (n * (n - 1))) :
    ∃ l < n, x ∈ lineHalfEdges n l w := by
  let allPts := (List.range n).flatMap (fun l => lineHalfEdges n l w)
  have hnd : allPts.Nodup := nodup_flatMap_range n (fun l => lineHalfEdges n l w)
    (fun l _ => lineHalfEdges_nodup n l w hred)
    (fun l1 l2 _ _ hne z h1 h2 => lineHalfEdges_disjoint n l1 l2 w hne hred z h1 h2)
  have hlen : allPts.length = n * (n - 1) :=
    length_flatMap_range_const n (n - 1) (fun l => lineHalfEdges n l w)
      (fun l hl => lineHalfEdges_length n l w hl hred)
  have hx : x ∈ allPts := by
    by_cases hmem : x ∈ allPts
    · exact hmem
    · exfalso
      have hnd' : (x :: allPts).Nodup := List.nodup_cons.mpr ⟨hmem, hnd⟩
      have hle := nodup_length_le_of_subset hnd' (fun z _ => List.mem_finRange z)
      rw [List.length_cons, hlen, List.length_finRange] at hle
      omega
  dsimp [allPts] at hx
  rw [List.mem_flatMap] at hx
  rcases hx with ⟨l, hl, hxl⟩
  rw [List.mem_range] at hl
  exact ⟨l, hl, hxl⟩

theorem mem_allLinePairs_of_odd (n : Nat) (hodd : n % 2 = 1) (w : List Nat)
    (hred : IsReducedFor (revList n) w) (x : Fin (n * (n - 1))) :
    ∃ y, (x, y) ∈ allLinePairs n w := by
  rcases mem_allLineHalfEdges n w hred x with ⟨l, hl, hxl⟩
  have hlen : (lineHalfEdges n l w).length = n - 1 := lineHalfEdges_length n l w hl hred
  rcases List.mem_iff_getElem.mp hxl with ⟨idx, hidx, rfl⟩
  let xs := lineHalfEdges n l w
  have hlen' : xs.length = n - 1 := hlen
  have heven : (n - 1) % 2 = 0 := by omega
  by_cases hp : idx % 2 = 0
  · have hidx1 : idx + 1 < xs.length := by omega
    refine ⟨xs[idx + 1]'hidx1, (allLinePairs_mem_iff n w _ _).mpr ⟨l, hl, (adjPairs_mem_iff xs _ _).mpr ?_⟩⟩
    exact ⟨idx / 2, by rw [hlen']; omega, Or.inl ⟨by congr 1; omega, by congr 1; omega⟩⟩
  · have hidx0 : 0 < idx := by omega
    refine ⟨xs[idx - 1]'(by omega), (allLinePairs_mem_iff n w _ _).mpr ⟨l, hl, (adjPairs_mem_iff xs _ _).mpr ?_⟩⟩
    exact ⟨(idx - 1) / 2, by rw [hlen']; omega, Or.inr ⟨by congr 1; omega, by congr 1; omega⟩⟩

theorem ivertFin_castHE (n m : Nat) (h : n ≤ m) (x : Fin (n * (n - 1))) :
    ivertFin m (castHE n m h x) = castHE n m h (ivertFin n x) := by
  apply Fin.ext
  dsimp [ivertFin, castHE]
  rfl

theorem ilineFin_bubbleWord_old (n : Nat) (hodd : n % 2 = 1) (x : Fin (n * (n - 1))) :
    ilineFin (n + 2) (bubbleWord (n + 2)) (castHE n (n + 2) (by omega) x) =
      castHE n (n + 2) (by omega) (ilineFin n (bubbleWord n) x) := by
  have hred_n : IsReducedFor (revList n) (bubbleWord n) := bubbleWord_isReducedFor n
  have hred_n2 : IsReducedFor (revList (n + 2)) (bubbleWord (n + 2)) := bubbleWord_isReducedFor (n + 2)
  rcases mem_allLinePairs_of_odd n hodd (bubbleWord n) hred_n x with ⟨y, hxy⟩
  have hil_n : ilineFin n (bubbleWord n) x = y := ilineFin_eq_of_mem n (bubbleWord n) hred_n x y hxy
  rw [hil_n]
  rw [allLinePairs_mem_iff] at hxy
  rcases hxy with ⟨l, hl, hxy_adj⟩
  have hline : lineHalfEdges (n + 2) l (bubbleWord (n + 2)) =
      halfEdgeOf (n + 2) l (n + 1) (by omega) (by omega) (by omega) ::
      halfEdgeOf (n + 2) l n (by omega) (by omega) (by omega) ::
        (lineHalfEdges n l (bubbleWord n)).map (castHE n (n + 2) (by omega)) :=
    lineHalfEdges_bubbleWord_succ2_lt n l hl
  have hmem_n2 : (castHE n (n + 2) (by omega) x, castHE n (n + 2) (by omega) y) ∈
      allLinePairs (n + 2) (bubbleWord (n + 2)) := by
    rw [allLinePairs_mem_iff]
    refine ⟨l, by omega, ?_⟩
    rw [hline]
    dsimp [adjPairs]
    right; right
    rw [adjPairs_mem_iff] at hxy_adj
    apply (adjPairs_mem_iff _ _ _).mpr
    rcases hxy_adj with ⟨r, hr, hpair⟩
    refine ⟨r, by simp [hr], ?_⟩
    rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; simp [h1, h2]
    · right; simp [h1, h2]
  exact ilineFin_eq_of_mem (n + 2) (bubbleWord (n + 2)) hred_n2 _ _ hmem_n2

theorem pairingPerm_bubbleWord_old (n : Nat) (hodd : n % 2 = 1) (x : Fin (n * (n - 1))) :
    pairingPerm (n + 2) (bubbleWord (n + 2)) (castHE n (n + 2) (by omega) x) =
      castHE n (n + 2) (by omega) (pairingPerm n (bubbleWord n) x) := by
  dsimp [pairingPerm]
  rw [ivertFin_castHE, ilineFin_bubbleWord_old n hodd]

theorem pairingPerm_invol_bij (n : Nat) (_hodd : n % 2 = 1) (w : List Nat)
    (hred : IsReducedFor (revList n) w) :
    ∃ inv : Fin (n * (n - 1)) → Fin (n * (n - 1)),
      ∀ x, inv (pairingPerm n w x) = x := by
  refine ⟨fun x => ivertFin n (ilineFin n w x), fun x => ?_⟩
  dsimp [pairingPerm]
  have hil_invol : ilineFin n w (ilineFin n w (ivertFin n x)) = ivertFin n x :=
    lookupPair_invol (allLinePairs n w) (allLinePairs_symm n w) (allLinePairs_uniq n w hred) (ivertFin n x)
  rw [hil_invol, ivertFin_invol]

theorem isMinInOrbit_bubbleWord_old (n : Nat) (hodd : n % 2 = 1) (x : Fin (n * (n - 1))) :
    isMinInOrbit (pairingPerm (n + 2) (bubbleWord (n + 2))) (castHE n (n + 2) (by omega) x) =
      isMinInOrbit (pairingPerm n (bubbleWord n)) x := by
  rcases pairingPerm_invol_bij n hodd (bubbleWord n) (bubbleWord_isReducedFor n) with ⟨inv1, hinv1⟩
  rcases pairingPerm_invol_bij (n + 2) (by omega) (bubbleWord (n + 2)) (bubbleWord_isReducedFor (n + 2)) with ⟨inv2, hinv2⟩
  have hiter : ∀ k : Nat,
      iterFun (pairingPerm (n + 2) (bubbleWord (n + 2))) k (castHE n (n + 2) (by omega) x) =
        castHE n (n + 2) (by omega) (iterFun (pairingPerm n (bubbleWord n)) k x) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp [iterFun]
      rw [ih, pairingPerm_bubbleWord_old n hodd]
  apply Bool.eq_iff_iff.mpr
  rw [isMinInOrbit_iff_all (pairingPerm (n + 2) (bubbleWord (n + 2))) inv2 hinv2,
      isMinInOrbit_iff_all (pairingPerm n (bubbleWord n)) inv1 hinv1]
  constructor
  · intro h k
    have hk := h k
    rw [hiter k] at hk
    exact hk
  · intro h k
    rw [hiter k]
    exact h k

theorem lineHalfEdges_bubbleWord_self (n : Nat) (hn : 1 ≤ n) :
    lineHalfEdges (n + 1) n (bubbleWord (n + 1)) =
      (revList n).map (heRow (n + 1) n (by omega) (by omega)) := by
  dsimp [lineHalfEdges, bubbleWord]
  rw [revList_succ n, lineHalfEdgesAux_append]
  have hsw : applySwaps (bubblePass n) (n :: revList n) = revList n ++ [n] := by
    rw [← revList_succ n]; exact applySwaps_bubblePass n
  have htail : lineHalfEdgesAux (n + 1) n (bubbleWord n) (revList n ++ [n]) = [] :=
    lineHalfEdgesAux_append_none n (n + 1) n (Nat.le_refl _) (bubbleWord n) (revList n) [n]
      (revList_length n) (bubbleWord_validWord n) (revList_mem_lt n)
  rw [hsw, htail, List.append_nil]
  have hself := lineHalfEdgesAux_range'_self (n + 1) n (by omega) (by omega) [] (revList n)
    (fun z hz => Nat.lt_succ_of_lt (revList_mem_lt n z hz))
    (fun z hz => Nat.ne_of_lt (revList_mem_lt n z hz))
  simp only [List.length_nil, revList_length, List.nil_append] at hself
  dsimp [bubblePass]; rw [List.range_eq_range']; exact hself

theorem adjPairs_map_revList_even (k : Nat) {α : Type} (g : Nat → α) :
    ∀ j, 2 * j + 1 < 2 * k →
      (g (2 * j + 1), g (2 * j)) ∈ adjPairs ((revList (2 * k)).map g) ∧
      (g (2 * j), g (2 * j + 1)) ∈ adjPairs ((revList (2 * k)).map g) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    intro j hj
    have hrev2 : revList (2 * (k + 1)) = (2 * k + 1) :: (2 * k) :: revList (2 * k) := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, revList_succ, revList_succ]
    rw [hrev2]
    dsimp [List.map, adjPairs]
    by_cases hjk : j = k
    · subst hjk
      exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
    · have ih' := ih j (by omega)
      exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih'.1),
             List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih'.2)⟩

theorem ilineFin_bubbleWord_lt_n (n l : Nat) (hl : l < n) :
    ilineFin (n + 2) (bubbleWord (n + 2))
      (halfEdgeOf (n + 2) l (n + 1) (by omega) (by omega) (by omega)) =
      halfEdgeOf (n + 2) l n (by omega) (by omega) (by omega) ∧
    ilineFin (n + 2) (bubbleWord (n + 2))
      (halfEdgeOf (n + 2) l n (by omega) (by omega) (by omega)) =
      halfEdgeOf (n + 2) l (n + 1) (by omega) (by omega) (by omega) := by
  have hred := bubbleWord_isReducedFor (n + 2)
  have hline := lineHalfEdges_bubbleWord_succ2_lt n l hl
  constructor
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨l, by omega, ?_⟩
    rw [hline]; dsimp [adjPairs]; exact List.mem_cons_self
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨l, by omega, ?_⟩
    rw [hline]; dsimp [adjPairs]; exact List.mem_cons_of_mem _ List.mem_cons_self

theorem lineHalfEdges_bubbleWord_succ2_n (n : Nat) (hn : 1 ≤ n) :
    lineHalfEdges (n + 2) n (bubbleWord (n + 2)) =
      halfEdgeOf (n + 2) n (n + 1) (by omega) (by omega) (by omega) ::
      halfEdgeOf (n + 2) n (n - 1) (by omega) (by omega) (by omega) ::
        (revList (n - 1)).map (heRow (n + 2) n (by omega) (by omega)) := by
  have hlt := lineHalfEdges_bubbleWord_lt (n + 1) n (by omega)
  have hself := lineHalfEdges_bubbleWord_self n hn
  cases n with
  | zero => omega
  | succ n' =>
    rw [hlt, hself, revList_succ n']
    simp only [List.map_cons, List.map_map, Nat.succ_sub_one]
    have h0 : castHE (n' + 2) (n' + 3) (by omega) (heRow (n' + 2) (n' + 1) (by omega) (by omega) n') =
        halfEdgeOf (n' + 3) (n' + 1) n' (by omega) (by omega) (by omega) := by
      rw [heRow_eq _ _ _ _ n' (by omega) (by omega)]; rfl
    have hmap : List.map (castHE (n' + 2) (n' + 3) (by omega) ∘ heRow (n' + 2) (n' + 1) (by omega) (by omega)) (revList n') =
        List.map (heRow (n' + 3) (n' + 1) (by omega) (by omega)) (revList n') := by
      apply List.map_congr_left
      intro z hz
      have hzn := revList_mem_lt n' z hz
      dsimp [Function.comp]
      rw [heRow_eq _ _ _ _ z (by omega) (by omega), heRow_eq _ _ _ _ z (by omega) (by omega)]
      rfl
    rw [h0, hmap]

theorem ilineFin_bubbleWord_n_last (m : Nat) :
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m + 2) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega) ∧
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m + 2) (by omega) (by omega) (by omega) := by
  let n := 2 * m + 1
  change ilineFin (n + 2) (bubbleWord (n + 2))
      (halfEdgeOf (n + 2) n (n + 1) (by omega) (by omega) (by omega)) =
      halfEdgeOf (n + 2) n (n - 1) (by omega) (by omega) (by omega) ∧
    ilineFin (n + 2) (bubbleWord (n + 2))
      (halfEdgeOf (n + 2) n (n - 1) (by omega) (by omega) (by omega)) =
      halfEdgeOf (n + 2) n (n + 1) (by omega) (by omega) (by omega)
  have hred := bubbleWord_isReducedFor (n + 2)
  have hline := lineHalfEdges_bubbleWord_succ2_n n (by omega)
  constructor
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨n, by omega, ?_⟩
    rw [hline]; dsimp [adjPairs]; exact List.mem_cons_self
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨n, by omega, ?_⟩
    rw [hline]; dsimp [adjPairs]; exact List.mem_cons_of_mem _ List.mem_cons_self

theorem ilineFin_bubbleWord_n_pair (m j : Nat) (hj : j < m) :
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j + 1) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega) ∧
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j + 1) (by omega) (by omega) (by omega) := by
  let n := 2 * m + 1
  change ilineFin (n + 2) (bubbleWord (n + 2))
      (halfEdgeOf (n + 2) n (2 * j + 1) (by omega) (by omega) (by omega)) =
      halfEdgeOf (n + 2) n (2 * j) (by omega) (by omega) (by omega) ∧
    ilineFin (n + 2) (bubbleWord (n + 2))
      (halfEdgeOf (n + 2) n (2 * j) (by omega) (by omega) (by omega)) =
      halfEdgeOf (n + 2) n (2 * j + 1) (by omega) (by omega) (by omega)
  have hred := bubbleWord_isReducedFor (n + 2)
  have hline := lineHalfEdges_bubbleWord_succ2_n n (by omega)
  have hnm : n - 1 = 2 * m := by omega
  let g := heRow (n + 2) n (by omega) (by omega)
  have hpair := adjPairs_map_revList_even m g j (by omega)
  have hg0 : g (2 * j) = halfEdgeOf (n + 2) n (2 * j) (by omega) (by omega) (by omega) :=
    heRow_eq _ _ _ _ (2 * j) (by omega) (by omega)
  have hg1 : g (2 * j + 1) = halfEdgeOf (n + 2) n (2 * j + 1) (by omega) (by omega) (by omega) :=
    heRow_eq _ _ _ _ (2 * j + 1) (by omega) (by omega)
  rw [hg0, hg1] at hpair
  constructor
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨n, by omega, ?_⟩
    rw [hline]; dsimp [adjPairs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa [n] using hpair.1))
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨n, by omega, ?_⟩
    rw [hline]; dsimp [adjPairs]
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (by simpa [n] using hpair.2))

theorem ilineFin_bubbleWord_n1_pair (m j : Nat) (hj : j < m + 1) :
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega) ∧
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega) := by
  have hred := bubbleWord_isReducedFor (2 * m + 3)
  have hline := lineHalfEdges_bubbleWord_self (2 * m + 2) (by omega)
  let g := heRow (2 * m + 3) (2 * m + 2) (by omega) (by omega)
  have hpair := adjPairs_map_revList_even (m + 1) g j (by omega)
  have hg0 : g (2 * j) = halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega) :=
    heRow_eq _ _ _ _ (2 * j) (by omega) (by omega)
  have hg1 : g (2 * j + 1) = halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega) :=
    heRow_eq _ _ _ _ (2 * j + 1) (by omega) (by omega)
  rw [hg0, hg1] at hpair
  have hline' : lineHalfEdges (2 * m + 3) (2 * m + 2) (bubbleWord (2 * m + 3)) =
      (revList (2 * (m + 1))).map g := by
    rw [show 2 * (m + 1) = 2 * m + 2 by omega]
    exact hline
  constructor
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨2 * m + 2, by omega, ?_⟩
    rw [hline']; exact hpair.1
  · apply ilineFin_eq_of_mem _ _ hred
    rw [allLinePairs_mem_iff]
    refine ⟨2 * m + 2, by omega, ?_⟩
    rw [hline']; exact hpair.2

theorem halfEdgeOf_congr {M l1 l2 d1 d2 : Nat}
    {hl1 : l1 < M} {hl2 : l2 < M} {hd1 : d1 < M} {hd2 : d2 < M}
    {h1 : l1 ≠ d1} {h2 : l2 ≠ d2} (hl : l1 = l2) (hd : d1 = d2) :
    halfEdgeOf M l1 d1 hl1 hd1 h1 = halfEdgeOf M l2 d2 hl2 hd2 h2 := by
  subst hl hd; rfl

theorem halfEdgeOf_lt_of_pairIdx {M a b c d : Nat}
    {ha : a < M} {hb : b < M} {hab : a ≠ b}
    {hc : c < M} {hd : d < M} {hcd : c ≠ d}
    (hp : pairIdx a b < pairIdx c d) :
    (halfEdgeOf M a b ha hb hab).val < (halfEdgeOf M c d hc hd hcd).val := by
  dsimp [halfEdgeOf]
  split <;> split <;> omega

theorem pairIdx_lt_of_lt_max {a b c d : Nat} (hab : a < b) (hcd : c < d) (hbd : b < d) :
    pairIdx a b < pairIdx c d := by
  dsimp [pairIdx]
  simp only [hab, hcd, ↓reduceIte]
  have h1 : b * (b - 1) / 2 + a < (b + 1) * b / 2 := by rw [tri_succ b]; omega
  have h2 : (b + 1) * b / 2 ≤ d * (d - 1) / 2 := by
    have := tri_mono (b + 1) d (by omega); simpa using this
  omega

theorem pairIdx_lt_same_max {a b c : Nat} (hac : a < c) (hcb : c < b) :
    pairIdx a b < pairIdx c b := by
  dsimp [pairIdx]
  have hab : a < b := by omega
  simp only [hab, hcb, ↓reduceIte]; omega

theorem halfEdgeOf_lt_old_iff (n a b : Nat) (ha : a < n + 2) (hb : b < n + 2) (hab : a ≠ b) :
    (halfEdgeOf (n + 2) a b ha hb hab).val < n * (n - 1) ↔ a < n ∧ b < n := by
  constructor
  · intro hlt
    by_cases h : a < n ∧ b < n
    · exact h
    · exfalso
      have hp : n * (n - 1) / 2 ≤ pairIdx a b := by
        by_cases h1 : a < b
        · have hb_ge : n ≤ b := by omega
          dsimp [pairIdx]; simp only [h1, ↓reduceIte]
          have := tri_mono n b hb_ge; omega
        · have h2 : b < a := by omega
          have ha_ge : n ≤ a := by omega
          dsimp [pairIdx]; simp only [h1, ↓reduceIte]
          have := tri_mono n a ha_ge; omega
      have hdiv : 2 * (n * (n - 1) / 2) = n * (n - 1) := by
        have hev : (n * (n - 1)) % 2 = 0 := by
          rw [Nat.mul_mod]
          rcases Nat.mod_two_eq_zero_or_one n with hm | hm
          · simp [hm]
          · have : (n - 1) % 2 = 0 := by omega
            simp [hm, this]
        omega
      dsimp [halfEdgeOf] at hlt
      omega
  · rintro ⟨ha', hb'⟩
    change (castHE n (n + 2) (by omega) (halfEdgeOf n a b ha' hb' hab)).val < n * (n - 1)
    exact (halfEdgeOf n a b ha' hb' hab).isLt

theorem ilineFin_bubbleWord_lt_n_m (m l : Nat) (hl : l < 2 * m + 1) :
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) l (2 * m + 2) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) l (2 * m + 1) (by omega) (by omega) (by omega) ∧
    ilineFin (2 * m + 3) (bubbleWord (2 * m + 3))
      (halfEdgeOf (2 * m + 3) l (2 * m + 1) (by omega) (by omega) (by omega)) =
      halfEdgeOf (2 * m + 3) l (2 * m + 2) (by omega) (by omega) (by omega) := by
  suffices h : ∀ M (hM : M = (2 * m + 1) + 2),
      ilineFin M (bubbleWord M)
        (halfEdgeOf M l (2 * m + 2) (by omega) (by omega) (by omega)) =
        halfEdgeOf M l (2 * m + 1) (by omega) (by omega) (by omega) ∧
      ilineFin M (bubbleWord M)
        (halfEdgeOf M l (2 * m + 1) (by omega) (by omega) (by omega)) =
        halfEdgeOf M l (2 * m + 2) (by omega) (by omega) (by omega) from
    h (2 * m + 3) (by omega)
  intro M hM; subst hM
  exact ilineFin_bubbleWord_lt_n (2 * m + 1) l hl

theorem bubbleWord_new_orbit_3cycle (m : Nat) :
    let π := pairingPerm (2 * m + 3) (bubbleWord (2 * m + 3))
    let a0 := halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 1) (by omega) (by omega) (by omega)
    let a1 := halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m + 2) (by omega) (by omega) (by omega)
    let a2 := halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m) (by omega) (by omega) (by omega)
    let b0 := halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega)
    let b1 := halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 2) (by omega) (by omega) (by omega)
    let b2 := halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m + 1) (by omega) (by omega) (by omega)
    (π a0 = a1 ∧ π a1 = a2 ∧ π a2 = a0 ∧ a0.val < a1.val ∧ a0.val < a2.val) ∧
    (π b0 = b1 ∧ π b1 = b2 ∧ π b2 = b0 ∧ b0.val < b1.val ∧ b0.val < b2.val) := by
  intro π a0 a1 a2 b0 b1 b2
  have hn_last := ilineFin_bubbleWord_n_last m
  have hn_lt := ilineFin_bubbleWord_lt_n_m m (2 * m) (by omega)
  have hn1_last := ilineFin_bubbleWord_n1_pair m m (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp [π, pairingPerm, a0, a1]; rw [ivertFin_halfEdgeOf]; exact hn_last.2
  · dsimp [π, pairingPerm, a1, a2]; rw [ivertFin_halfEdgeOf]; exact hn1_last.1
  · dsimp [π, pairingPerm, a2, a0]; rw [ivertFin_halfEdgeOf]; exact hn_lt.1
  · exact halfEdgeOf_lt_of_pairIdx (pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 2) (2 * m)]; exact pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))
  · dsimp [π, pairingPerm, b0, b1]; rw [ivertFin_halfEdgeOf]; exact hn_lt.2
  · dsimp [π, pairingPerm, b1, b2]; rw [ivertFin_halfEdgeOf]; exact hn1_last.2
  · dsimp [π, pairingPerm, b2, b0]; rw [ivertFin_halfEdgeOf]; exact hn_last.1
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 1) (2 * m)]; exact pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 1) (2 * m), pairIdx_comm (2 * m + 2) (2 * m + 1)]; exact pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))

theorem bubbleWord_new_orbit_4cycle (m j : Nat) (hj : j < m) :
    let π := pairingPerm (2 * m + 3) (bubbleWord (2 * m + 3))
    let a0 := halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega)
    let a1 := halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j + 1) (by omega) (by omega) (by omega)
    let a2 := halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 2) (by omega) (by omega) (by omega)
    let a3 := halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega)
    let b0 := halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega)
    let b1 := halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 2) (by omega) (by omega) (by omega)
    let b2 := halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega)
    let b3 := halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 1) (by omega) (by omega) (by omega)
    (π a0 = a1 ∧ π a1 = a2 ∧ π a2 = a3 ∧ π a3 = a0 ∧
      a0.val < a1.val ∧ a0.val < a2.val ∧ a0.val < a3.val) ∧
    (π b0 = b1 ∧ π b1 = b2 ∧ π b2 = b3 ∧ π b3 = b0 ∧
      b0.val < b1.val ∧ b0.val < b2.val ∧ b0.val < b3.val) := by
  intro π a0 a1 a2 a3 b0 b1 b2 b3
  have hnp := ilineFin_bubbleWord_n_pair m j hj
  have hn1p := ilineFin_bubbleWord_n1_pair m j (by omega)
  have hlt0 := ilineFin_bubbleWord_lt_n_m m (2 * j) (by omega)
  have hlt1 := ilineFin_bubbleWord_lt_n_m m (2 * j + 1) (by omega)
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · dsimp [π, pairingPerm, a0, a1]; rw [ivertFin_halfEdgeOf]; exact hnp.2
  · dsimp [π, pairingPerm, a1, a2]; rw [ivertFin_halfEdgeOf]; exact hlt1.2
  · dsimp [π, pairingPerm, a2, a3]; rw [ivertFin_halfEdgeOf]; exact hn1p.1
  · dsimp [π, pairingPerm, a3, a0]; rw [ivertFin_halfEdgeOf]; exact hlt0.1
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 1) (2 * j + 1)]; exact pairIdx_lt_same_max (by omega) (by omega))
  · exact halfEdgeOf_lt_of_pairIdx (pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 2) (2 * j)]; exact pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))
  · dsimp [π, pairingPerm, b0, b1]; rw [ivertFin_halfEdgeOf]; exact hlt0.2
  · dsimp [π, pairingPerm, b1, b2]; rw [ivertFin_halfEdgeOf]; exact hn1p.2
  · dsimp [π, pairingPerm, b2, b3]; rw [ivertFin_halfEdgeOf]; exact hlt1.1
  · dsimp [π, pairingPerm, b3, b0]; rw [ivertFin_halfEdgeOf]; exact hnp.1
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 1) (2 * j)]; exact pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 1) (2 * j), pairIdx_comm (2 * m + 2) (2 * j + 1)]; exact pairIdx_lt_of_lt_max (by omega) (by omega) (by omega))
  · exact halfEdgeOf_lt_of_pairIdx (by rw [pairIdx_comm (2 * m + 1) (2 * j)]; exact pairIdx_lt_same_max (by omega) (by omega))

theorem isMinInOrbit_of_period_min {M : Nat} (π πInv : Fin M → Fin M)
    (hinv : ∀ z, πInv (π z) = z) (x : Fin M) (p : Nat) (hp : 0 < p)
    (hper : iterFun π p x = x)
    (hmin : ∀ k < p, x.val ≤ (iterFun π k x).val) :
    isMinInOrbit π x = true := by
  rw [isMinInOrbit_iff_all π πInv hinv]
  intro k
  rw [iterFun_mod_period π x p hp hper k]
  exact hmin (k % p) (Nat.mod_lt k hp)

theorem not_isMinInOrbit_of_lt {M : Nat} (π πInv : Fin M → Fin M)
    (hinv : ∀ z, πInv (π z) = z) (x : Fin M) (k : Nat)
    (hlt : (iterFun π k x).val < x.val) :
    isMinInOrbit π x = false := by
  cases h : isMinInOrbit π x
  · rfl
  · exfalso
    rw [isMinInOrbit_iff_all π πInv hinv] at h
    have := h k
    omega

theorem bubbleWord_new_isMin_iff (m : Nat) (x : Fin ((2 * m + 3) * (2 * m + 2)))
    (hx : (2 * m + 1) * (2 * m) ≤ x.val) :
    isMinInOrbit (pairingPerm (2 * m + 3) (bubbleWord (2 * m + 3))) x = true ↔
      ∃ j, ∃ (_ : j ≤ m),
        (x = halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega) ∨
         x = halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega)) := by
  let π := pairingPerm (2 * m + 3) (bubbleWord (2 * m + 3))
  rcases pairingPerm_invol_bij (2 * m + 3) (by omega) (bubbleWord (2 * m + 3))
    (bubbleWord_isReducedFor (2 * m + 3)) with ⟨πInv, hπInv⟩
  constructor
  · intro hmin
    rcases mem_allLineHalfEdges (2 * m + 3) (bubbleWord (2 * m + 3))
      (bubbleWord_isReducedFor (2 * m + 3)) x with ⟨l, hl, hxl⟩
    rcases lineHalfEdgesAux_mem_lt (2 * m + 3) l hl (bubbleWord (2 * m + 3))
      (revList (2 * m + 3)) x hxl with ⟨d, hd, hld, rfl⟩
    have hnot_old : ¬(l < 2 * m + 1 ∧ d < 2 * m + 1) := by
      intro h
      have hlt := (halfEdgeOf_lt_old_iff (2 * m + 1) l d (by omega) (by omega) hld).mpr h
      dsimp [halfEdgeOf] at hlt hx
      omega
    have hc3 := bubbleWord_new_orbit_3cycle m
    dsimp at hc3
    by_cases hl_ge : 2 * m + 1 ≤ l
    · by_cases hl_n : l = 2 * m + 1
      · by_cases hd_n1 : d = 2 * m + 2
        · exfalso
          have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
              halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m + 2) (by omega) (by omega) (by omega) :=
            halfEdgeOf_congr hl_n hd_n1
          rw [hxc] at hmin
          have h2 : iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m + 2) (by omega) (by omega) (by omega)) =
              halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 1) (by omega) (by omega) (by omega) := by
            dsimp [iterFun, π]; rw [hc3.1.2.1, hc3.1.2.2.1]
          have hlt : (iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m + 2) (by omega) (by omega) (by omega))).val <
              (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m + 2) (by omega) (by omega) (by omega)).val := by
            rw [h2]; exact hc3.1.2.2.2.1
          have := not_isMinInOrbit_of_lt π πInv hπInv _ 2 hlt
          rw [hmin] at this; contradiction
        · have hd_lt : d < 2 * m + 1 := by omega
          by_cases hdm : d = 2 * m
          · exact ⟨m, Nat.le_refl _, Or.inr (halfEdgeOf_congr hl_n hdm)⟩
          · let j := d / 2
            have hj : j < m := by omega
            have hc4 := bubbleWord_new_orbit_4cycle m j hj
            dsimp at hc4
            by_cases hev : d % 2 = 0
            · have hd_eq : d = 2 * j := by omega
              exact ⟨j, by omega, Or.inr (halfEdgeOf_congr hl_n hd_eq)⟩
            · have hd_eq : d = 2 * j + 1 := by omega
              exfalso
              have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
                  halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j + 1) (by omega) (by omega) (by omega) :=
                halfEdgeOf_congr hl_n hd_eq
              rw [hxc] at hmin
              have h3 : iterFun π 3 (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j + 1) (by omega) (by omega) (by omega)) =
                  halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega) := by
                dsimp [iterFun, π]; rw [hc4.1.2.1, hc4.1.2.2.1, hc4.1.2.2.2.1]
              have hlt : (iterFun π 3 (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j + 1) (by omega) (by omega) (by omega))).val <
                  (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j + 1) (by omega) (by omega) (by omega)).val := by
                rw [h3]; exact hc4.1.2.2.2.2.1
              have := not_isMinInOrbit_of_lt π πInv hπInv _ 3 hlt
              rw [hmin] at this; contradiction
      · have hl_n1 : l = 2 * m + 2 := by omega
        by_cases hd_n : d = 2 * m + 1
        · exfalso
          have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
              halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m + 1) (by omega) (by omega) (by omega) :=
            halfEdgeOf_congr hl_n1 hd_n
          rw [hxc] at hmin
          have h1 : iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m + 1) (by omega) (by omega) (by omega)) =
              halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega) := by
            dsimp [iterFun, π]; exact hc3.2.2.2.1
          have hlt : (iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m + 1) (by omega) (by omega) (by omega))).val <
              (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m + 1) (by omega) (by omega) (by omega)).val := by
            rw [h1]; exact hc3.2.2.2.2.2
          have := not_isMinInOrbit_of_lt π πInv hπInv _ 1 hlt
          rw [hmin] at this; contradiction
        · have hd_lt : d < 2 * m + 1 := by omega
          by_cases hdm : d = 2 * m
          · exfalso
            have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
                halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m) (by omega) (by omega) (by omega) :=
              halfEdgeOf_congr hl_n1 hdm
            rw [hxc] at hmin
            have h1 : iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m) (by omega) (by omega) (by omega)) =
                halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 1) (by omega) (by omega) (by omega) := by
              dsimp [iterFun, π]; exact hc3.1.2.2.1
            have hlt : (iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m) (by omega) (by omega) (by omega))).val <
                (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * m) (by omega) (by omega) (by omega)).val := by
              rw [h1]; exact hc3.1.2.2.2.2
            have := not_isMinInOrbit_of_lt π πInv hπInv _ 1 hlt
            rw [hmin] at this; contradiction
          · let j := d / 2
            have hj : j < m := by omega
            have hc4 := bubbleWord_new_orbit_4cycle m j hj
            dsimp at hc4
            exfalso
            by_cases hev : d % 2 = 0
            · have hd_eq : d = 2 * j := by omega
              have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
                  halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega) :=
                halfEdgeOf_congr hl_n1 hd_eq
              rw [hxc] at hmin
              have h1 : iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega)) =
                  halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega) := by
                dsimp [iterFun, π]; exact hc4.1.2.2.2.1
              have hlt : (iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega))).val <
                  (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j) (by omega) (by omega) (by omega)).val := by
                rw [h1]; exact hc4.1.2.2.2.2.2.2
              have := not_isMinInOrbit_of_lt π πInv hπInv _ 1 hlt
              rw [hmin] at this; contradiction
            · have hd_eq : d = 2 * j + 1 := by omega
              have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
                  halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega) :=
                halfEdgeOf_congr hl_n1 hd_eq
              rw [hxc] at hmin
              have h2 : iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega)) =
                  halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega) := by
                dsimp [iterFun, π]; rw [hc4.2.2.2.1, hc4.2.2.2.2.1]
              have hlt : (iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega))).val <
                  (halfEdgeOf (2 * m + 3) (2 * m + 2) (2 * j + 1) (by omega) (by omega) (by omega)).val := by
                rw [h2]; exact hc4.2.2.2.2.2.2.1
              have := not_isMinInOrbit_of_lt π πInv hπInv _ 2 hlt
              rw [hmin] at this; contradiction
    · have hl_lt : l < 2 * m + 1 := by omega
      have hd_ge : 2 * m + 1 ≤ d := by omega
      by_cases hlm : l = 2 * m
      · by_cases hd_n : d = 2 * m + 1
        · exact ⟨m, Nat.le_refl _, Or.inl (halfEdgeOf_congr hlm hd_n)⟩
        · have hd_n1 : d = 2 * m + 2 := by omega
          exfalso
          have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
              halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 2) (by omega) (by omega) (by omega) :=
            halfEdgeOf_congr hlm hd_n1
          rw [hxc] at hmin
          have h2 : iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 2) (by omega) (by omega) (by omega)) =
              halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega) := by
            dsimp [iterFun, π]; rw [hc3.2.2.1, hc3.2.2.2.1]
          have hlt : (iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 2) (by omega) (by omega) (by omega))).val <
              (halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 2) (by omega) (by omega) (by omega)).val := by
            rw [h2]; exact hc3.2.2.2.2.1
          have := not_isMinInOrbit_of_lt π πInv hπInv _ 2 hlt
          rw [hmin] at this; contradiction
      · let j := l / 2
        have hj : j < m := by omega
        have hc4 := bubbleWord_new_orbit_4cycle m j hj
        dsimp at hc4
        by_cases hev : l % 2 = 0
        · have hl_eq : l = 2 * j := by omega
          by_cases hd_n : d = 2 * m + 1
          · exact ⟨j, by omega, Or.inl (halfEdgeOf_congr hl_eq hd_n)⟩
          · have hd_n1 : d = 2 * m + 2 := by omega
            exfalso
            have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
                halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 2) (by omega) (by omega) (by omega) :=
              halfEdgeOf_congr hl_eq hd_n1
            rw [hxc] at hmin
            have h3 : iterFun π 3 (halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 2) (by omega) (by omega) (by omega)) =
                halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega) := by
              dsimp [iterFun, π]; rw [hc4.2.2.1, hc4.2.2.2.1, hc4.2.2.2.2.1]
            have hlt : (iterFun π 3 (halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 2) (by omega) (by omega) (by omega))).val <
                (halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 2) (by omega) (by omega) (by omega)).val := by
              rw [h3]; exact hc4.2.2.2.2.2.1
            have := not_isMinInOrbit_of_lt π πInv hπInv _ 3 hlt
            rw [hmin] at this; contradiction
        · have hl_eq : l = 2 * j + 1 := by omega
          exfalso
          by_cases hd_n : d = 2 * m + 1
          · have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
                halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 1) (by omega) (by omega) (by omega) :=
              halfEdgeOf_congr hl_eq hd_n
            rw [hxc] at hmin
            have h1 : iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 1) (by omega) (by omega) (by omega)) =
                halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega) := by
              dsimp [iterFun, π]; exact hc4.2.2.2.2.1
            have hlt : (iterFun π 1 (halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 1) (by omega) (by omega) (by omega))).val <
                (halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 1) (by omega) (by omega) (by omega)).val := by
              rw [h1]; exact hc4.2.2.2.2.2.2.2
            have := not_isMinInOrbit_of_lt π πInv hπInv _ 1 hlt
            rw [hmin] at this; contradiction
          · have hd_n1 : d = 2 * m + 2 := by omega
            have hxc : halfEdgeOf (2 * m + 3) l d hl hd hld =
                halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 2) (by omega) (by omega) (by omega) :=
              halfEdgeOf_congr hl_eq hd_n1
            rw [hxc] at hmin
            have h2 : iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 2) (by omega) (by omega) (by omega)) =
                halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega) := by
              dsimp [iterFun, π]; rw [hc4.1.2.2.1, hc4.1.2.2.2.1]
            have hlt : (iterFun π 2 (halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 2) (by omega) (by omega) (by omega))).val <
                (halfEdgeOf (2 * m + 3) (2 * j + 1) (2 * m + 2) (by omega) (by omega) (by omega)).val := by
              rw [h2]; exact hc4.1.2.2.2.2.2.1
            have := not_isMinInOrbit_of_lt π πInv hπInv _ 2 hlt
            rw [hmin] at this; contradiction
  · rintro ⟨j, hj, hxj | hxj⟩
    · rw [hxj]
      by_cases hjm : j = m
      · subst j
        have hc3 := bubbleWord_new_orbit_3cycle m
        dsimp at hc3
        have hper : iterFun π 3 (halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 1) (by omega) (by omega) (by omega)) =
            halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 1) (by omega) (by omega) (by omega) := by
          dsimp [iterFun, π]; rw [hc3.1.1, hc3.1.2.1, hc3.1.2.2.1]
        have hmin : ∀ k < 3, (halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 1) (by omega) (by omega) (by omega)).val ≤
            (iterFun π k (halfEdgeOf (2 * m + 3) (2 * m) (2 * m + 1) (by omega) (by omega) (by omega))).val := by
          intro k hk
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · exact Nat.le_refl _
          · dsimp [iterFun, π]; rw [hc3.1.1]; exact Nat.le_of_lt hc3.1.2.2.2.1
          · dsimp [iterFun, π]; rw [hc3.1.1, hc3.1.2.1]; exact Nat.le_of_lt hc3.1.2.2.2.2
        exact isMinInOrbit_of_period_min π πInv hπInv _ 3 (by omega) hper hmin
      · have hj' : j < m := by omega
        have hc4 := bubbleWord_new_orbit_4cycle m j hj'
        dsimp at hc4
        have hper : iterFun π 4 (halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega)) =
            halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega) := by
          dsimp [iterFun, π]; rw [hc4.1.1, hc4.1.2.1, hc4.1.2.2.1, hc4.1.2.2.2.1]
        have hmin : ∀ k < 4, (halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega)).val ≤
            (iterFun π k (halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega))).val := by
          intro k hk
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact Nat.le_refl _
          · dsimp [iterFun, π]; rw [hc4.1.1]; exact Nat.le_of_lt hc4.1.2.2.2.2.1
          · dsimp [iterFun, π]; rw [hc4.1.1, hc4.1.2.1]; exact Nat.le_of_lt hc4.1.2.2.2.2.2.1
          · dsimp [iterFun, π]; rw [hc4.1.1, hc4.1.2.1, hc4.1.2.2.1]; exact Nat.le_of_lt hc4.1.2.2.2.2.2.2
        exact isMinInOrbit_of_period_min π πInv hπInv _ 4 (by omega) hper hmin
    · rw [hxj]
      by_cases hjm : j = m
      · subst j
        have hc3 := bubbleWord_new_orbit_3cycle m
        dsimp at hc3
        have hper : iterFun π 3 (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega)) =
            halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega) := by
          dsimp [iterFun, π]; rw [hc3.2.1, hc3.2.2.1, hc3.2.2.2.1]
        have hmin : ∀ k < 3, (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega)).val ≤
            (iterFun π k (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * m) (by omega) (by omega) (by omega))).val := by
          intro k hk
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
          · exact Nat.le_refl _
          · dsimp [iterFun, π]; rw [hc3.2.1]; exact Nat.le_of_lt hc3.2.2.2.2.1
          · dsimp [iterFun, π]; rw [hc3.2.1, hc3.2.2.1]; exact Nat.le_of_lt hc3.2.2.2.2.2
        exact isMinInOrbit_of_period_min π πInv hπInv _ 3 (by omega) hper hmin
      · have hj' : j < m := by omega
        have hc4 := bubbleWord_new_orbit_4cycle m j hj'
        dsimp at hc4
        have hper : iterFun π 4 (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega)) =
            halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega) := by
          dsimp [iterFun, π]; rw [hc4.2.1, hc4.2.2.1, hc4.2.2.2.1, hc4.2.2.2.2.1]
        have hmin : ∀ k < 4, (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega)).val ≤
            (iterFun π k (halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega))).val := by
          intro k hk
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
          · exact Nat.le_refl _
          · dsimp [iterFun, π]; rw [hc4.2.1]; exact Nat.le_of_lt hc4.2.2.2.2.2.1
          · dsimp [iterFun, π]; rw [hc4.2.1, hc4.2.2.1]; exact Nat.le_of_lt hc4.2.2.2.2.2.2.1
          · dsimp [iterFun, π]; rw [hc4.2.1, hc4.2.2.1, hc4.2.2.2.1]; exact Nat.le_of_lt hc4.2.2.2.2.2.2.2
        exact isMinInOrbit_of_period_min π πInv hπInv _ 4 (by omega) hper hmin

theorem nodup_length_eq_of_iff {α : Type} [DecidableEq α] (xs ys : List α)
    (hx : xs.Nodup) (hy : ys.Nodup) (hiff : ∀ z, z ∈ xs ↔ z ∈ ys) :
    xs.length = ys.length :=
  Nat.le_antisymm
    (nodup_length_le_of_subset hx (fun z hz => (hiff z).mp hz))
    (nodup_length_le_of_subset hy (fun z hz => (hiff z).mpr hz))

theorem bubbleWord_orbitCount (m : Nat) :
    orbitCount (pairingPerm (2 * m + 1) (bubbleWord (2 * m + 1))) = m * (m + 1) := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [show 2 * (m + 1) + 1 = 2 * m + 3 by omega]
    let π := pairingPerm (2 * m + 3) (bubbleWord (2 * m + 3))
    let π0 := pairingPerm (2 * m + 1) (bubbleWord (2 * m + 1))
    let P : Fin ((2 * m + 3) * (2 * m + 2)) → Bool := fun x => decide (x.val < (2 * m + 1) * (2 * m))
    have hpart := filter_partition_length (isMinInOrbit π) P (List.finRange ((2 * m + 3) * (2 * m + 2)))
    have hcomm1 : (List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => isMinInOrbit π x && P x) =
        (List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => P x && isMinInOrbit π x) := by
      congr 1; funext x; exact Bool.and_comm _ _
    have hcomm2 : (List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => isMinInOrbit π x && !P x) =
        (List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => !P x && isMinInOrbit π x) := by
      congr 1; funext x; exact Bool.and_comm _ _
    have hsplit : orbitCount π =
        ((List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => P x && isMinInOrbit π x)).length +
        ((List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => !P x && isMinInOrbit π x)).length := by
      dsimp [orbitCount]
      rw [← hcomm1, ← hcomm2]
      exact hpart
    have h_old_eq : ((List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => P x && isMinInOrbit π x)).length =
        orbitCount π0 := by
      dsimp [orbitCount]
      let f := castHE (2 * m + 1) (2 * m + 3) (by omega)
      have hf_inj : ∀ a b, f a = f b → a = b := fun a b h => castHE_inj (by omega) h
      have hnd1 : ((List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => P x && isMinInOrbit π x)).Nodup :=
        nodup_filter _ (List.nodup_finRange _)
      have hnd2 : ((List.finRange ((2 * m + 1) * (2 * m))).filter (isMinInOrbit π0)).Nodup :=
        nodup_filter _ (List.nodup_finRange _)
      have hnd3 : (((List.finRange ((2 * m + 1) * (2 * m))).filter (isMinInOrbit π0)).map f).Nodup :=
        nodup_map_on f hnd2 (fun a _ b _ h => hf_inj a b h)
      rw [← List.length_map f]
      apply nodup_length_eq_of_iff _ _ hnd1 hnd3
      intro z
      rw [List.mem_filter, List.mem_map]
      simp only [List.mem_finRange, true_and, Bool.and_eq_true, List.mem_filter]
      constructor
      · rintro ⟨hzP, hzmin⟩
        have hlt : z.val < (2 * m + 1) * (2 * m) := of_decide_eq_true hzP
        refine ⟨⟨z.val, hlt⟩, ?_, Fin.ext rfl⟩
        have hold := isMinInOrbit_bubbleWord_old (2 * m + 1) (by omega) ⟨z.val, hlt⟩
        dsimp [π, π0] at hzmin ⊢
        rw [← hold]
        exact hzmin
      · rintro ⟨a, hamin, rfl⟩
        refine ⟨decide_eq_true a.isLt, ?_⟩
        have hold := isMinInOrbit_bubbleWord_old (2 * m + 1) (by omega) a
        dsimp [f, π, π0] at hamin ⊢
        rw [hold]
        exact hamin
    have h_new_eq : ((List.finRange ((2 * m + 3) * (2 * m + 2))).filter (fun x => !P x && isMinInOrbit π x)).length =
        2 * (m + 1) := by
      let mkPair : Nat → List (Fin ((2 * m + 3) * (2 * m + 2))) := fun j =>
        if hj : j ≤ m then
          [halfEdgeOf (2 * m + 3) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega),
           halfEdgeOf (2 * m + 3) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega)]
        else []
      let target := (List.range (m + 1)).flatMap mkPair
      have hnd_t : target.Nodup := by
        apply nodup_flatMap_range (m + 1) mkPair
        · intro j hj
          dsimp [mkPair]; simp only [show j ≤ m by omega, ↓reduceDIte]
          rw [List.nodup_cons, List.mem_singleton]
          refine ⟨fun h => ?_, List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩⟩
          have := (halfEdgeOf_inj h).1; omega
        · intro j1 j2 h1 h2 hne z hz1 hz2
          dsimp [mkPair] at hz1 hz2
          simp only [show j1 ≤ m by omega, show j2 ≤ m by omega, ↓reduceDIte] at hz1 hz2
          rcases List.mem_cons.mp hz1 with rfl | hz1' <;>
            rcases List.mem_cons.mp hz2 with h2' | hz2'
          · exact hne (by have := (halfEdgeOf_inj h2').1; omega)
          · rw [List.mem_singleton] at hz2'; have := (halfEdgeOf_inj hz2').1; omega
          · rw [List.mem_singleton] at hz1'; subst hz1'; have := (halfEdgeOf_inj h2').1; omega
          · rw [List.mem_singleton] at hz1' hz2'; subst hz1'; have := (halfEdgeOf_inj hz2').2; omega
      have hlen_t : target.length = 2 * (m + 1) := by
        rw [length_flatMap_range_const (m + 1) 2 mkPair (fun j hj => by
          dsimp [mkPair]; simp only [show j ≤ m by omega, ↓reduceDIte]; rfl)]
        omega
      rw [← hlen_t]
      apply nodup_length_eq_of_iff _ _ (nodup_filter _ (List.nodup_finRange _)) hnd_t
      intro z
      rw [List.mem_filter, List.mem_flatMap]
      simp only [List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true', List.mem_range]
      constructor
      · rintro ⟨hzP, hzmin⟩
        have hzge' : (2 * m + 1) * (2 * m) ≤ z.val := by
          by_cases h : z.val < (2 * m + 1) * (2 * m)
          · simp [P, h] at hzP
          · omega
        rcases (bubbleWord_new_isMin_iff m z hzge').mp hzmin with ⟨j, hj, hzj⟩
        refine ⟨j, by omega, ?_⟩
        dsimp [mkPair]; simp only [hj, ↓reduceDIte]
        rcases hzj with hzj | hzj
        · rw [hzj]; exact List.mem_cons_self
        · rw [hzj]; exact List.mem_cons_of_mem _ List.mem_cons_self
      · rintro ⟨j, hj, hzm⟩
        dsimp [mkPair] at hzm
        simp only [show j ≤ m by omega, ↓reduceDIte] at hzm
        have hzge' : (2 * m + 1) * (2 * m) ≤ z.val := by
          have hp_ge : ¬(z.val < (2 * m + 1) * (2 * m)) := by
            intro hlt
            rcases List.mem_cons.mp hzm with rfl | hzm'
            · have := (halfEdgeOf_lt_old_iff (2 * m + 1) (2 * j) (2 * m + 1) (by omega) (by omega) (by omega)).mp hlt; omega
            · rw [List.mem_singleton] at hzm'; subst hzm'
              have := (halfEdgeOf_lt_old_iff (2 * m + 1) (2 * m + 1) (2 * j) (by omega) (by omega) (by omega)).mp hlt; omega
          omega
        refine ⟨by simp [P, show ¬(z.val < (2 * m + 1) * (2 * m)) by omega],
          (bubbleWord_new_isMin_iff m z hzge').mpr ⟨j, by omega, ?_⟩⟩
        rcases List.mem_cons.mp hzm with rfl | hzm'
        · exact Or.inl rfl
        · rw [List.mem_singleton] at hzm'; exact Or.inr hzm'
    change orbitCount π = (m + 1) * (m + 1 + 1)
    rw [hsplit, h_old_eq, h_new_eq, ih]
    calc m * (m + 1) + 2 * (m + 1) = (m + 2) * (m + 1) := by rw [← Nat.add_mul]
      _ = (m + 1) * (m + 1 + 1) := Nat.mul_comm _ _

end MO513798
