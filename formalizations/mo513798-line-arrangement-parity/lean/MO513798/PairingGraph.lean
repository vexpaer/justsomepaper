import MO513798.Basic
import MO513798.RedWord

namespace MO513798

theorem nodup_getElem_ne {α : Type} {xs : List α} (hnd : xs.Nodup)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≠ j) :
    xs[i]'hi ≠ xs[j]'hj := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j =>
        intro heq
        have hj' : j < xs.length := by simp at hj; omega
        have hm : xs[j]'hj' ∈ xs := List.getElem_mem hj'
        change x = xs[j]'hj' at heq
        rw [← heq] at hm
        exact hnd.1 hm
    | succ i =>
      cases j with
      | zero =>
        intro heq
        have hi' : i < xs.length := by simp at hi; omega
        have hm : xs[i]'hi' ∈ xs := List.getElem_mem hi'
        change xs[i]'hi' = x at heq
        rw [heq] at hm
        exact hnd.1 hm
      | succ j =>
        exact ih hnd.2 (by simp at hi; omega) (by simp at hj; omega) (by omega)

theorem swapAdj_nodup (k : Nat) {xs : List Nat} (hnd : xs.Nodup) : (swapAdj k xs).Nodup := by
  induction xs generalizing k with
  | nil => simp [swapAdj]
  | cons x rest ih =>
    cases rest with
    | nil => simp [swapAdj]
    | cons y ys =>
      cases k with
      | zero =>
        dsimp [swapAdj]
        rw [List.nodup_cons] at hnd ⊢
        have hnd2 := hnd.2
        rw [List.nodup_cons] at hnd2
        refine ⟨?_, List.nodup_cons.mpr ⟨?_, hnd2.2⟩⟩
        · intro hm
          rcases List.mem_cons.mp hm with rfl | hy
          · exact hnd.1 List.mem_cons_self
          · exact hnd2.1 hy
        · intro hm
          exact hnd.1 (List.mem_cons_of_mem _ hm)
      | succ k =>
        rw [swapAdj_succ_cons]
        rw [List.nodup_cons] at hnd ⊢
        refine ⟨?_, ih k hnd.2⟩
        intro hm
        exact hnd.1 ((swapAdj_mem_iff k x (y :: ys)).mp hm)

theorem revList_nodup (n : Nat) : (revList n).Nodup := by
  induction n with
  | zero => exact List.nodup_nil
  | succ n ih =>
    have hrev : revList (n + 1) = n :: revList n := by
      dsimp [revList]; rw [List.range_succ, List.reverse_append]; rfl
    rw [hrev, List.nodup_cons]
    exact ⟨fun hm => absurd (revList_mem_lt n n hm) (by omega), ih⟩

theorem pairIdx_inj {a b c d : Nat} (hab : a < b) (hcd : c < d)
    (heq : pairIdx a b = pairIdx c d) : a = c ∧ b = d := by
  dsimp [pairIdx] at heq
  simp only [hab, hcd, ↓reduceIte] at heq
  have hlt1 : b * (b - 1) / 2 + a < (b + 1) * b / 2 := by rw [tri_succ b]; omega
  have hlt2 : d * (d - 1) / 2 + c < (d + 1) * d / 2 := by rw [tri_succ d]; omega
  have hbd : b = d := by
    by_cases h1 : b < d
    · have hm := tri_mono (b + 1) d (by omega); simp only [Nat.add_sub_cancel] at hm; omega
    · by_cases h2 : d < b
      · have hm := tri_mono (d + 1) b (by omega); simp only [Nat.add_sub_cancel] at hm; omega
      · omega
  subst hbd
  exact ⟨by omega, rfl⟩

theorem halfEdgeOf_inj {n a b c d : Nat} {ha : a < n} {hb : b < n} {hab : a ≠ b}
    {hc : c < n} {hd : d < n} {hcd : c ≠ d}
    (heq : halfEdgeOf n a b ha hb hab = halfEdgeOf n c d hc hd hcd) :
    a = c ∧ b = d := by
  have hval := congrArg Fin.val heq
  dsimp [halfEdgeOf] at hval
  by_cases h1 : a < b <;> by_cases h2 : c < d
  · simp [h1, h2] at hval
    exact pairIdx_inj h1 h2 (by omega)
  · simp [h1, h2] at hval; omega
  · simp [h1, h2] at hval; omega
  · simp [h1, h2] at hval
    have hba : b < a := by omega
    have hdc : d < c := by omega
    have hp : pairIdx b a = pairIdx d c := by
      rw [pairIdx_comm b a, pairIdx_comm d c]; omega
    have ⟨hbd, hac⟩ := pairIdx_inj hba hdc hp
    exact ⟨hac, hbd⟩

def ivertFin (n : Nat) (x : Fin (n * (n - 1))) : Fin (n * (n - 1)) :=
  let v := if x.val % 2 = 0 then x.val + 1 else x.val - 1
  ⟨v, by
    have hx := x.isLt
    have hn : 0 < n := by
      by_cases h : n = 0
      · subst h; simp at hx
      · omega
    have heven : (n * (n - 1)) % 2 = 0 := by
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · simp [h]
      · have h1 : (n - 1) % 2 = 0 := by omega
        simp [h, h1]
    dsimp [v]
    split <;> omega⟩

theorem ivertFin_invol (n : Nat) (x : Fin (n * (n - 1))) :
    ivertFin n (ivertFin n x) = x := by
  apply Fin.ext
  dsimp [ivertFin]
  split <;> rename_i h
  · have h1 : (x.val + 1) % 2 ≠ 0 := by omega
    simp [h1]
  · have h1 : (x.val - 1) % 2 = 0 := by omega
    simp [h1]; omega

theorem ivertFin_halfEdgeOf (n a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ivertFin n (halfEdgeOf n a b ha hb hab) = halfEdgeOf n b a hb ha hab.symm := by
  apply Fin.ext
  dsimp [ivertFin, halfEdgeOf]
  by_cases h : a < b
  · have hnot : ¬(b < a) := by omega
    simp [h, hnot, pairIdx_comm a b]
  · have hlt : b < a := by omega
    simp [h, hlt, pairIdx_comm a b]

def stepHalfEdge (n l : Nat) (a b : Nat) : Option (Fin (n * (n - 1))) :=
  if ha : a < n then
    if hb : b < n then
      if hab : a ≠ b then
        if hal : a = l then some (halfEdgeOf n l b (hal ▸ ha) hb (hal ▸ hab))
        else if hbl : b = l then some (halfEdgeOf n l a (hbl ▸ hb) ha (hbl ▸ hab.symm))
        else none
      else none
    else none
  else none

theorem stepHalfEdge_left {n l a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) (hal : a = l) :
    stepHalfEdge n l a b = some (halfEdgeOf n l b (hal ▸ ha) hb (hal ▸ hab)) := by
  subst hal; dsimp [stepHalfEdge]; simp [ha, hb, hab]

theorem stepHalfEdge_right {n l a b : Nat} (ha : a < n) (hb : b < n) (hab : a ≠ b) (hal : a ≠ l) (hbl : b = l) :
    stepHalfEdge n l a b = some (halfEdgeOf n l a (hbl ▸ hb) ha (hbl ▸ hab.symm)) := by
  subst hbl; dsimp [stepHalfEdge]; simp [ha, hb, hab]

theorem stepHalfEdge_none {n l a b : Nat} (hal : a ≠ l) (hbl : b ≠ l) :
    stepHalfEdge n l a b = none := by
  dsimp [stepHalfEdge]
  by_cases ha : a < n <;> by_cases hb : b < n <;> by_cases hab : a ≠ b <;>
    simp [ha, hb, hab, hal, hbl]

def lineHalfEdgesAux (n l : Nat) : List Nat → List Nat → List (Fin (n * (n - 1)))
  | [], _ => []
  | k :: ks, xs =>
    if hk : k + 1 < xs.length then
      match stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) with
      | some e => e :: lineHalfEdgesAux n l ks (swapAdj k xs)
      | none => lineHalfEdgesAux n l ks (swapAdj k xs)
    else lineHalfEdgesAux n l ks (swapAdj k xs)

def lineHalfEdges (n l : Nat) (w : List Nat) : List (Fin (n * (n - 1))) :=
  lineHalfEdgesAux n l w (revList n)

def adjPairs {α : Type} : List α → List (α × α)
  | a :: b :: rest => (a, b) :: (b, a) :: adjPairs rest
  | _ => []

def allLinePairs (n : Nat) (w : List Nat) : List (Fin (n * (n - 1)) × Fin (n * (n - 1))) :=
  (List.range n).flatMap (fun l => adjPairs (lineHalfEdges n l w))

def lookupPair {α : Type} [DecidableEq α] (ps : List (α × α)) (x : α) : α :=
  match ps.find? (fun p => decide (p.1 = x)) with
  | some p => p.2
  | none => x

def ilineFin (n : Nat) (w : List Nat) (x : Fin (n * (n - 1))) : Fin (n * (n - 1)) :=
  lookupPair (allLinePairs n w) x

def pairingPerm (n : Nat) (w : List Nat) (x : Fin (n * (n - 1))) : Fin (n * (n - 1)) :=
  ilineFin n w (ivertFin n x)

def invCountLine (l : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs =>
    (if x = l then (xs.filter (fun y => decide (y < x))).length
     else if l < x && l ∈ xs then 1 else 0) + invCountLine l xs

theorem invCountLine_swapAdj (l k : Nat) (xs : List Nat) (hk : k + 1 < xs.length) (hnd : xs.Nodup) :
    let a := xs[k]'(by omega)
    let b := xs[k + 1]'hk
    (a = l → b < l → invCountLine l (swapAdj k xs) + 1 = invCountLine l xs) ∧
    (b = l → l < a → invCountLine l (swapAdj k xs) + 1 = invCountLine l xs) ∧
    (a ≠ l → b ≠ l → invCountLine l (swapAdj k xs) = invCountLine l xs) := by
  intro a b
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases rest with
    | nil => simp at hk
    | cons y ys =>
      rw [List.nodup_cons] at hnd
      have hnd2 := hnd.2
      rw [List.nodup_cons] at hnd2
      cases k with
      | zero =>
        dsimp [a, b] at *
        dsimp [swapAdj, invCountLine]
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl hyl
          have hxy : ¬(y = x) := fun h => hnd.1 (h ▸ List.mem_cons_self)
          have hfilt : ((y :: ys).filter (fun z => decide (z < x))).length =
              1 + (ys.filter (fun z => decide (z < x))).length := by
            simp [List.filter, hyl]; omega
          have hmem : x ∈ x :: ys := List.mem_cons_self
          have hlt_xy : ¬(x < y) := by omega
          simp [hxy, hlt_xy, hmem, hfilt]; omega
        · rintro rfl hly
          have hxy : ¬(x = y) := fun h => hnd.1 (h ▸ List.mem_cons_self)
          have hmem2 : y ∈ y :: ys := List.mem_cons_self
          have hfilt : ((x :: ys).filter (fun z => decide (z < y))).length =
              (ys.filter (fun z => decide (z < y))).length := by
            have : ¬(x < y) := by omega
            simp [List.filter, this]
          simp [hxy, hly, hmem2, hfilt, hnd2.1]; omega
        · intro hxl hyl
          have hmem_iff : (l ∈ x :: ys ↔ l ∈ ys) := by
            constructor <;> intro hm
            · rcases List.mem_cons.mp hm with rfl | hrest
              · exact absurd rfl hxl
              · exact hrest
            · exact List.mem_cons_of_mem _ hm
          have hmem_iff2 : (l ∈ y :: ys ↔ l ∈ ys) := by
            constructor <;> intro hm
            · rcases List.mem_cons.mp hm with rfl | hrest
              · exact absurd rfl hyl
              · exact hrest
            · exact List.mem_cons_of_mem _ hm
          simp only [hxl, hyl, ↓reduceIte, hmem_iff, hmem_iff2]
          omega
      | succ k =>
        have hk' : k + 1 < (y :: ys).length := by simp at hk ⊢; omega
        have ihk := ih k hk' hnd.2
        rw [swapAdj_succ_cons]
        dsimp [a, b] at ihk ⊢
        have hfilt : ((swapAdj k (y :: ys)).filter (fun z => decide (z < x))).length =
            ((y :: ys).filter (fun z => decide (z < x))).length := filter_swapAdj_length k _ (y :: ys)
        have hmem_sw : l ∈ swapAdj k (y :: ys) ↔ l ∈ y :: ys := swapAdj_mem_iff k l (y :: ys)
        have hhead : (if x = l then ((swapAdj k (y :: ys)).filter (fun z => decide (z < x))).length
            else if l < x && l ∈ swapAdj k (y :: ys) then 1 else 0) =
            (if x = l then ((y :: ys).filter (fun z => decide (z < x))).length
            else if l < x && l ∈ y :: ys then 1 else 0) := by
          simp only [hfilt, hmem_sw]
        refine ⟨fun ha hb => ?_, fun hb ha => ?_, fun ha hb => ?_⟩
        · have h1 := ihk.1 ha hb
          change (if x = l then _ else _) + invCountLine l (swapAdj k (y :: ys)) + 1 =
                 (if x = l then _ else _) + invCountLine l (y :: ys)
          rw [hhead]; omega
        · have h1 := ihk.2.1 hb ha
          change (if x = l then _ else _) + invCountLine l (swapAdj k (y :: ys)) + 1 =
                 (if x = l then _ else _) + invCountLine l (y :: ys)
          rw [hhead]; omega
        · have h1 := ihk.2.2 ha hb
          change (if x = l then _ else _) + invCountLine l (swapAdj k (y :: ys)) =
                 (if x = l then _ else _) + invCountLine l (y :: ys)
          rw [hhead]; omega

theorem invCountLine_range (l n : Nat) : invCountLine l (List.range n) = 0 := by
  suffices h : ∀ a b, invCountLine l (List.range' a b) = 0 by
    simpa [List.range_eq_range'] using h 0 n
  intro a b
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    dsimp [List.range', invCountLine]
    have h1 : (List.range' (a + 1) b).filter (fun y => decide (y < a)) = [] := by
      rw [List.filter_eq_nil_iff]; intro y hy; rw [List.mem_range'] at hy; simp; omega
    have h2 : ¬(l ∈ List.range' (a + 1) b ∧ l < a) := by
      intro ⟨hm, hlt⟩; rw [List.mem_range'] at hm; omega
    by_cases heq : a = l <;> by_cases hlt : l < a
    · omega
    · subst heq; simp [h1, ih]
    · have hnot : l ∉ List.range' (a + 1) b := fun hm => h2 ⟨hm, hlt⟩
      simp [heq, hlt, hnot, ih]
    · simp [heq, hlt, ih]

theorem invCountLine_revList (n l : Nat) (hl : l < n) : invCountLine l (revList n) = n - 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hrev : revList (n + 1) = n :: revList n := by
      dsimp [revList]; rw [List.range_succ, List.reverse_append]; rfl
    rw [hrev]
    dsimp [invCountLine]
    by_cases hln : l = n
    · subst hln
      have hfilt : (revList l).filter (fun y => decide (y < l)) = revList l := by
        rw [List.filter_eq_self]; intro y hy; exact decide_eq_true (revList_mem_lt l y hy)
      have h0 : invCountLine l (revList l) = 0 := by
        clear hfilt
        suffices h : ∀ m, l ≥ m → invCountLine l (revList m) = 0 from h l (Nat.le_refl _)
        intro m hm
        induction m with
        | zero => rfl
        | succ m ihm =>
          have hrev' : revList (m + 1) = m :: revList m := by
            dsimp [revList]; rw [List.range_succ, List.reverse_append]; rfl
          rw [hrev']; dsimp [invCountLine]
          have hne : m ≠ l := by omega
          have hlt : ¬(l < m) := by omega
          simp [hne, hlt, ihm (by omega)]
      simp [hfilt, revList_length, h0]
    · have hlt : l < n := by omega
      have hmem : l ∈ revList n := by
        dsimp [revList]; rw [List.mem_reverse, List.mem_range]; exact hlt
      have hne : n ≠ l := by omega
      simp [hne, hlt, hmem, ih hlt]
      omega

theorem lineHalfEdgesAux_length_eq (n l : Nat) (_hl : l < n) :
    ∀ (w xs : List Nat), IsReducedFor xs w → xs.Nodup → (∀ x ∈ xs, x < n) →
      (lineHalfEdgesAux n l w xs).length = invCountLine l xs := by
  intro w
  induction w with
  | nil =>
    intro xs hred _ _
    have hrange : xs = List.range xs.length := hred.2.1
    rw [hrange, invCountLine_range]; rfl
  | cons k ks ih =>
    intro xs hred hnd hlt
    have htail := invCount_tail_eq hred.2.1 hred.2.2 k ks rfl
    have hk := htail.1
    have hlt_val := htail.2.1
    have hw_red := isReducedFor_tail hred
    have ihk := ih (swapAdj k xs) hw_red (swapAdj_nodup k hnd) (fun y hy => hlt y ((swapAdj_mem_iff k y xs).mp hy))
    have hinv := invCountLine_swapAdj l k xs hk hnd
    have ha_lt : xs[k]'(by omega) < n := hlt _ (List.getElem_mem _)
    have hb_lt : xs[k + 1]'hk < n := hlt _ (List.getElem_mem _)
    have hab : xs[k]'(by omega) ≠ xs[k + 1]'hk := nodup_getElem_ne hnd (by omega) hk (by omega)
    dsimp [lineHalfEdgesAux]
    simp only [hk, ↓reduceDIte]
    by_cases hal : xs[k]'(by omega) = l
    · have hbl : xs[k + 1]'hk < l := by rw [← hal]; exact hlt_val
      have h1 := hinv.1 hal hbl
      rw [stepHalfEdge_left ha_lt hb_lt hab hal]
      dsimp [List.length]; omega
    · by_cases hbl : xs[k + 1]'hk = l
      · have hal' : l < xs[k]'(by omega) := by rw [← hbl]; exact hlt_val
        have h2 := hinv.2.1 hbl hal'
        rw [stepHalfEdge_right ha_lt hb_lt hab hal hbl]
        dsimp [List.length]; omega
      · have h3 := hinv.2.2 hal hbl
        rw [stepHalfEdge_none hal hbl]
        dsimp; omega

theorem lineHalfEdges_length (n l : Nat) (w : List Nat) (hl : l < n)
    (hred : IsReducedFor (revList n) w) :
    (lineHalfEdges n l w).length = n - 1 := by
  dsimp [lineHalfEdges]
  rw [lineHalfEdgesAux_length_eq n l hl w (revList n) hred (revList_nodup n) (revList_mem_lt n)]
  exact invCountLine_revList n l hl

theorem lineHalfEdgesAux_mem_lt (n l : Nat) (hl : l < n) :
    ∀ (w xs : List Nat) (z : Fin (n * (n - 1))),
      z ∈ lineHalfEdgesAux n l w xs →
      ∃ d hd hld, z = halfEdgeOf n l d hl hd hld := by
  intro w
  induction w with
  | nil => intro xs z hz; cases hz
  | cons k ks ih =>
    intro xs z hz
    dsimp [lineHalfEdgesAux] at hz
    by_cases hk : k + 1 < xs.length
    · simp only [hk, ↓reduceDIte] at hz
      by_cases ha : xs[k]'(by omega) < n
      · by_cases hb : xs[k + 1]'hk < n
        · by_cases hab : xs[k]'(by omega) ≠ xs[k + 1]'hk
          · by_cases hal : xs[k]'(by omega) = l
            · rw [stepHalfEdge_left ha hb hab hal] at hz
              rcases List.mem_cons.mp hz with rfl | hrest
              · exact ⟨xs[k + 1]'hk, hb, by omega, rfl⟩
              · exact ih _ z hrest
            · by_cases hbl : xs[k + 1]'hk = l
              · rw [stepHalfEdge_right ha hb hab hal hbl] at hz
                rcases List.mem_cons.mp hz with rfl | hrest
                · exact ⟨xs[k]'(by omega), ha, by omega, rfl⟩
                · exact ih _ z hrest
              · rw [stepHalfEdge_none hal hbl] at hz
                exact ih _ z hz
          · rw [show stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) = none from by
                dsimp [stepHalfEdge]; simp [ha, hb, hab]] at hz
            exact ih _ z hz
        · rw [show stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) = none from by
              dsimp [stepHalfEdge]; simp [ha, hb]] at hz
          exact ih _ z hz
      · rw [show stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) = none from by
            dsimp [stepHalfEdge]; simp [ha]] at hz
        exact ih _ z hz
    · simp only [hk, ↓reduceDIte] at hz
      exact ih _ z hz

theorem lineHalfEdgesAux_head_lt (n l : Nat) :
    ∀ (w xs : List Nat) (z : Fin (n * (n - 1))),
      z ∈ lineHalfEdgesAux n l w xs → l < n := by
  intro w
  induction w with
  | nil => intro xs z hz; cases hz
  | cons k ks ih =>
    intro xs z hz
    dsimp [lineHalfEdgesAux] at hz
    by_cases hk : k + 1 < xs.length
    · simp only [hk, ↓reduceDIte] at hz
      by_cases ha : xs[k]'(by omega) < n
      · by_cases hb : xs[k + 1]'hk < n
        · by_cases hab : xs[k]'(by omega) ≠ xs[k + 1]'hk
          · by_cases hal : xs[k]'(by omega) = l
            · omega
            · by_cases hbl : xs[k + 1]'hk = l
              · omega
              · rw [stepHalfEdge_none hal hbl] at hz
                exact ih _ z hz
          · rw [show stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) = none from by
                dsimp [stepHalfEdge]; simp [ha, hb, hab]] at hz
            exact ih _ z hz
        · rw [show stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) = none from by
              dsimp [stepHalfEdge]; simp [ha, hb]] at hz
          exact ih _ z hz
      · rw [show stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) = none from by
            dsimp [stepHalfEdge]; simp [ha]] at hz
        exact ih _ z hz
    · simp only [hk, ↓reduceDIte] at hz; exact ih _ z hz

theorem lineHalfEdges_disjoint (n l1 l2 : Nat) (w : List Nat) (hne : l1 ≠ l2)
    (_hred : IsReducedFor (revList n) w)
    (z : Fin (n * (n - 1))) (h1 : z ∈ lineHalfEdges n l1 w) (h2 : z ∈ lineHalfEdges n l2 w) :
    False := by
  have hl1 : l1 < n := lineHalfEdgesAux_head_lt n l1 w (revList n) z h1
  have hl2 : l2 < n := lineHalfEdgesAux_head_lt n l2 w (revList n) z h2
  rcases lineHalfEdgesAux_mem_lt n l1 hl1 w (revList n) z h1 with ⟨d1, hd1, hld1, rfl⟩
  rcases lineHalfEdgesAux_mem_lt n l2 hl2 w (revList n) _ h2 with ⟨d2, hd2, hld2, heq⟩
  have := (halfEdgeOf_inj heq).1
  exact hne this

theorem not_mem_lineHalfEdgesAux_of_ordered (n x y : Nat) (hx : x < n) (hy : y < n) (hxy : x ≠ y) :
    ∀ (w xs : List Nat), IsReducedFor xs w → xs.Nodup → (∀ z ∈ xs, z < n) →
      (∃ (i j : Nat), i < j ∧ ∃ (hi : i < xs.length) (hj : j < xs.length),
        (x < y ∧ xs[i]'hi = x ∧ xs[j]'hj = y) ∨
        (y < x ∧ xs[i]'hi = y ∧ xs[j]'hj = x)) →
      halfEdgeOf n x y hx hy hxy ∉ lineHalfEdgesAux n x w xs := by
  intro w
  induction w with
  | nil => intro xs _ _ _ _ hm; cases hm
  | cons k ks ih =>
    intro xs hred hnd hlt hord hm
    have htail := invCount_tail_eq hred.2.1 hred.2.2 k ks rfl
    have hk := htail.1
    have hlt_val := htail.2.1
    have hw_red := isReducedFor_tail hred
    have ha_lt : xs[k]'(by omega) < n := hlt _ (List.getElem_mem _)
    have hb_lt : xs[k + 1]'hk < n := hlt _ (List.getElem_mem _)
    have hab : xs[k]'(by omega) ≠ xs[k + 1]'hk := nodup_getElem_ne hnd (by omega) hk (by omega)
    rcases hord with ⟨i, j, hij, hi, hj, hord⟩
    have hnot_pair : ¬((xs[k]'(by omega) = x ∧ xs[k + 1]'hk = y) ∨
                       (xs[k]'(by omega) = y ∧ xs[k + 1]'hk = x)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · rcases hord with ⟨hlt_xy, hix, hjy⟩ | ⟨hlt_yx, hiy, hjx⟩
        · have hi_eq : i = k := by
            by_cases hik : i = k; exact hik
            exact absurd (hix.trans h1.symm) (nodup_getElem_ne hnd hi (by omega) hik)
          have hj_eq : j = k + 1 := by
            by_cases hjk : j = k + 1; exact hjk
            exact absurd (hjy.trans h2.symm) (nodup_getElem_ne hnd hj hk hjk)
          subst hi_eq hj_eq; omega
        · have hj_eq : j = k := by
            by_cases hjk : j = k; exact hjk
            exact absurd (hjx.trans h1.symm) (nodup_getElem_ne hnd hj (by omega) hjk)
          have hi_eq : i = k + 1 := by
            by_cases hik : i = k + 1; exact hik
            exact absurd (hiy.trans h2.symm) (nodup_getElem_ne hnd hi hk hik)
          omega
      · rcases hord with ⟨hlt_xy, hix, hjy⟩ | ⟨hlt_yx, hiy, hjx⟩
        · have hj_eq : j = k := by
            by_cases hjk : j = k; exact hjk
            exact absurd (hjy.trans h1.symm) (nodup_getElem_ne hnd hj (by omega) hjk)
          have hi_eq : i = k + 1 := by
            by_cases hik : i = k + 1; exact hik
            exact absurd (hix.trans h2.symm) (nodup_getElem_ne hnd hi hk hik)
          omega
        · have hi_eq : i = k := by
            by_cases hik : i = k; exact hik
            exact absurd (hiy.trans h1.symm) (nodup_getElem_ne hnd hi (by omega) hik)
          have hj_eq : j = k + 1 := by
            by_cases hjk : j = k + 1; exact hjk
            exact absurd (hjx.trans h2.symm) (nodup_getElem_ne hnd hj hk hjk)
          omega
    have hm_rest : halfEdgeOf n x y hx hy hxy ∈ lineHalfEdgesAux n x ks (swapAdj k xs) := by
      dsimp [lineHalfEdgesAux] at hm
      simp only [hk, ↓reduceDIte] at hm
      by_cases hxl : xs[k]'(by omega) = x
      · rw [stepHalfEdge_left ha_lt hb_lt hab hxl] at hm
        rcases List.mem_cons.mp hm with heq | hrest
        · exfalso
          have hinj := halfEdgeOf_inj heq
          exact hnot_pair (Or.inl ⟨hxl, hinj.2.symm⟩)
        · exact hrest
      · by_cases hyl : xs[k + 1]'hk = x
        · rw [stepHalfEdge_right ha_lt hb_lt hab hxl hyl] at hm
          rcases List.mem_cons.mp hm with heq | hrest
          · exfalso
            have hinj := halfEdgeOf_inj heq
            exact hnot_pair (Or.inr ⟨hinj.2.symm, hyl⟩)
          · exact hrest
        · rw [stepHalfEdge_none hxl hyl] at hm
          exact hm
    have hord' : ∃ (i' j' : Nat), i' < j' ∧ ∃ (hi' : i' < (swapAdj k xs).length) (hj' : j' < (swapAdj k xs).length),
        (x < y ∧ (swapAdj k xs)[i']'hi' = x ∧ (swapAdj k xs)[j']'hj' = y) ∨
        (y < x ∧ (swapAdj k xs)[i']'hi' = y ∧ (swapAdj k xs)[j']'hj' = x) := by
      let sw (idx : Nat) : Nat := if idx = k then k + 1 else if idx = k + 1 then k else idx
      have hsw_lt : ∀ idx, idx < xs.length → sw idx < (swapAdj k xs).length := by
        intro idx hidx; rw [swapAdj_length]; dsimp [sw]
        by_cases h1 : idx = k
        · simp [h1]; omega
        · by_cases h2 : idx = k + 1 <;> simp [h1, h2] <;> omega
      have hsw_get : ∀ idx (hidx : idx < xs.length),
          (swapAdj k xs)[sw idx]'(hsw_lt idx hidx) = xs[idx]'hidx := by
        intro idx hidx; dsimp [sw]
        by_cases h1 : idx = k
        · simp [h1, swapAdj_getElem_k1 k xs hk]
        · by_cases h2 : idx = k + 1
          · simp [h2, swapAdj_getElem_k k xs hk]
          · simp [h1, h2, swapAdj_getElem_of_ne k idx xs hidx h1 h2]
      have hsw_lt_ij : sw i < sw j := by
        dsimp [sw]
        by_cases h1 : i = k <;> by_cases h2 : i = k + 1 <;>
          by_cases h3 : j = k <;> by_cases h4 : j = k + 1 <;>
          simp [h1, h2, h3, h4] <;> try omega
        exfalso; subst h1 h4
        rcases hord with ⟨_, hix, hjy⟩ | ⟨_, hiy, hjx⟩
        · exact hnot_pair (Or.inl ⟨hix, hjy⟩)
        · exact hnot_pair (Or.inr ⟨hiy, hjx⟩)
      refine ⟨sw i, sw j, hsw_lt_ij, hsw_lt i hi, hsw_lt j hj, ?_⟩
      rw [hsw_get i hi, hsw_get j hj]
      exact hord
    exact ih (swapAdj k xs) hw_red (swapAdj_nodup k hnd)
      (fun z hz => hlt z ((swapAdj_mem_iff k z xs).mp hz)) hord' hm_rest

theorem lineHalfEdgesAux_nodup (n l : Nat) :
    ∀ (w xs : List Nat), IsReducedFor xs w → xs.Nodup → (∀ x ∈ xs, x < n) →
      (lineHalfEdgesAux n l w xs).Nodup := by
  intro w
  induction w with
  | nil => intro xs _ _ _; exact List.nodup_nil
  | cons k ks ih =>
    intro xs hred hnd hlt
    have htail := invCount_tail_eq hred.2.1 hred.2.2 k ks rfl
    have hk := htail.1
    have hlt_val := htail.2.1
    have hw_red := isReducedFor_tail hred
    have ihk := ih (swapAdj k xs) hw_red (swapAdj_nodup k hnd) (fun y hy => hlt y ((swapAdj_mem_iff k y xs).mp hy))
    have ha_lt : xs[k]'(by omega) < n := hlt _ (List.getElem_mem _)
    have hb_lt : xs[k + 1]'hk < n := hlt _ (List.getElem_mem _)
    have hab : xs[k]'(by omega) ≠ xs[k + 1]'hk := nodup_getElem_ne hnd (by omega) hk (by omega)
    dsimp [lineHalfEdgesAux]
    simp only [hk, ↓reduceDIte]
    by_cases hal : xs[k]'(by omega) = l
    · rw [stepHalfEdge_left ha_lt hb_lt hab hal]
      rw [List.nodup_cons]
      refine ⟨?_, ihk⟩
      have hlt_l : xs[k + 1]'hk < l := by rw [← hal]; exact hlt_val
      have hord : ∃ (i j : Nat), i < j ∧ ∃ (hi : i < (swapAdj k xs).length) (hj : j < (swapAdj k xs).length),
          (l < xs[k + 1]'hk ∧ (swapAdj k xs)[i]'hi = l ∧ (swapAdj k xs)[j]'hj = xs[k + 1]'hk) ∨
          (xs[k + 1]'hk < l ∧ (swapAdj k xs)[i]'hi = xs[k + 1]'hk ∧ (swapAdj k xs)[j]'hj = l) :=
        ⟨k, k + 1, by omega, by rw [swapAdj_length]; omega, by rw [swapAdj_length]; exact hk,
          Or.inr ⟨hlt_l, swapAdj_getElem_k k xs hk, by rw [← hal]; exact swapAdj_getElem_k1 k xs hk⟩⟩
      have hnot := not_mem_lineHalfEdgesAux_of_ordered n l (xs[k + 1]'hk) (hal ▸ ha_lt) hb_lt (hal ▸ hab)
        ks (swapAdj k xs) hw_red (swapAdj_nodup k hnd) (fun y hy => hlt y ((swapAdj_mem_iff k y xs).mp hy)) hord
      intro hmem; exact hnot hmem
    · by_cases hbl : xs[k + 1]'hk = l
      · rw [stepHalfEdge_right ha_lt hb_lt hab hal hbl]
        rw [List.nodup_cons]
        refine ⟨?_, ihk⟩
        have hlt_l : l < xs[k]'(by omega) := by rw [← hbl]; exact hlt_val
        have hord : ∃ (i j : Nat), i < j ∧ ∃ (hi : i < (swapAdj k xs).length) (hj : j < (swapAdj k xs).length),
            (l < xs[k]'(by omega) ∧ (swapAdj k xs)[i]'hi = l ∧ (swapAdj k xs)[j]'hj = xs[k]'(by omega)) ∨
            (xs[k]'(by omega) < l ∧ (swapAdj k xs)[i]'hi = xs[k]'(by omega) ∧ (swapAdj k xs)[j]'hj = l) :=
          ⟨k, k + 1, by omega, by rw [swapAdj_length]; omega, by rw [swapAdj_length]; exact hk,
            Or.inl ⟨hlt_l, by rw [← hbl]; exact swapAdj_getElem_k k xs hk, swapAdj_getElem_k1 k xs hk⟩⟩
        have hnot := not_mem_lineHalfEdgesAux_of_ordered n l (xs[k]'(by omega)) (hbl ▸ hb_lt) ha_lt (hbl ▸ hab.symm)
          ks (swapAdj k xs) hw_red (swapAdj_nodup k hnd) (fun y hy => hlt y ((swapAdj_mem_iff k y xs).mp hy)) hord
        intro hmem; exact hnot hmem
      · rw [stepHalfEdge_none hal hbl]
        exact ihk

theorem lineHalfEdges_nodup (n l : Nat) (w : List Nat) (hred : IsReducedFor (revList n) w) :
    (lineHalfEdges n l w).Nodup :=
  lineHalfEdgesAux_nodup n l w (revList n) hred (revList_nodup n) (revList_mem_lt n)

theorem adjPairs_mem_iff {α : Type} [DecidableEq α] (xs : List α) (a b : α) :
    (a, b) ∈ adjPairs xs ↔
      ∃ r, ∃ (hr : 2 * r + 1 < xs.length),
        ((xs[2 * r]'(by omega) = a ∧ xs[2 * r + 1]'hr = b) ∨
         (xs[2 * r]'(by omega) = b ∧ xs[2 * r + 1]'hr = a)) := by
  suffices h : ∀ len (ys : List α), ys.length ≤ len →
      ((a, b) ∈ adjPairs ys ↔
        ∃ r, ∃ (hr : 2 * r + 1 < ys.length),
          ((ys[2 * r]'(by omega) = a ∧ ys[2 * r + 1]'hr = b) ∨
           (ys[2 * r]'(by omega) = b ∧ ys[2 * r + 1]'hr = a))) from
    h xs.length xs (Nat.le_refl _)
  intro len
  induction len using Nat.strongRecOn with
  | ind len ih =>
    intro ys hlen
    cases ys with
    | nil => simp [adjPairs]
    | cons x rest =>
      cases rest with
      | nil => simp [adjPairs]
      | cons y rest' =>
        have hlen' : rest'.length < len := by simp at hlen; omega
        have ih' := ih rest'.length hlen' rest' (Nat.le_refl _)
        dsimp [adjPairs]
        constructor
        · intro h
          rcases List.mem_cons.mp h with h1 | h2
          · injection h1 with ha hb; subst ha hb
            exact ⟨0, by simp, Or.inl ⟨rfl, rfl⟩⟩
          · rcases List.mem_cons.mp h2 with h3 | h4
            · injection h3 with ha hb; subst ha hb
              exact ⟨0, by simp, Or.inr ⟨rfl, rfl⟩⟩
            · rcases ih'.mp h4 with ⟨r, hr, hxy⟩
              exact ⟨r + 1, by simp at hr ⊢; omega, by simpa [show 2 * (r + 1) = 2 * r + 2 by omega] using hxy⟩
        · rintro ⟨r, hr, hxy⟩
          cases r with
          | zero =>
            rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
          | succ r =>
            refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih'.mpr ⟨r, by simp at hr ⊢; omega, ?_⟩))
            simpa [show 2 * (r + 1) = 2 * r + 2 by omega] using hxy

theorem lookupPair_invol {α : Type} [DecidableEq α] (ps : List (α × α))
    (hsymm : ∀ a b, (a, b) ∈ ps → (b, a) ∈ ps)
    (huniq : ∀ a b c, (a, b) ∈ ps → (a, c) ∈ ps → b = c) (x : α) :
    lookupPair ps (lookupPair ps x) = x := by
  dsimp [lookupPair]
  cases h1 : ps.find? (fun p => decide (p.1 = x)) with
  | none => simp [h1]
  | some p1 =>
    have hp1_mem := List.mem_of_find?_eq_some h1
    have hp1_eq : p1.1 = x := of_decide_eq_true (List.find?_some (p := fun (p : α × α) => decide (p.1 = x)) h1)
    have hsym : (p1.2, x) ∈ ps := hsymm x p1.2 (by rw [← hp1_eq]; exact hp1_mem)
    cases h2 : ps.find? (fun p => decide (p.1 = p1.2)) with
    | none =>
      exfalso
      have := List.find?_eq_none.mp h2 (p1.2, x) hsym
      simp at this
    | some p2 =>
      have hp2_mem := List.mem_of_find?_eq_some h2
      have hp2_eq : p2.1 = p1.2 := of_decide_eq_true (List.find?_some (p := fun (p : α × α) => decide (p.1 = p1.2)) h2)
      exact huniq p1.2 p2.2 x (by rw [← hp2_eq]; exact hp2_mem) hsym

end MO513798
