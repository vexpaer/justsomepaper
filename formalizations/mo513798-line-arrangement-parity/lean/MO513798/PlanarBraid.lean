/-
MO513798/PlanarBraid.lean
Invariance of orbitCount (pairingPerm n w) mod 4 under Matsumoto steps:
  - Commutation steps preserve pairingPerm identically (ΔorbitCount = 0).
  - Braid steps preserve orbitCount mod 4 via GridJordan + braid_six_port_parity_aux.
Pure Lean 4.36.0 (zero Mathlib, autoImplicit = false).
-/

import MO513798.PairingGraph
import MO513798.BubbleOrbit
import MO513798.GridJordan
import MO513798.OrbitCount

namespace MO513798

/-! ### Part 1: Commutation invariance -/

theorem lineHalfEdgesAux_comm_step (n l j k : Nat) (hjk : j + 2 ≤ k ∨ k + 2 ≤ j)
    (xs : List Nat) (hj : j + 1 < xs.length) (hk : k + 1 < xs.length) (hnd : xs.Nodup) :
    lineHalfEdgesAux n l [j, k] xs = lineHalfEdgesAux n l [k, j] xs := by
  have h1j : j + 1 < (swapAdj k xs).length := by rw [swapAdj_length]; exact hj
  have h1k : k + 1 < (swapAdj j xs).length := by rw [swapAdj_length]; exact hk
  have hget_j0 : (swapAdj k xs)[j]'(by omega) = xs[j]'(by omega) :=
    swapAdj_getElem_of_ne k j xs (by omega) (by omega) (by omega)
  have hget_j1 : (swapAdj k xs)[j + 1]'h1j = xs[j + 1]'hj :=
    swapAdj_getElem_of_ne k (j + 1) xs (by omega) (by omega) (by omega)
  have hget_k0 : (swapAdj j xs)[k]'(by omega) = xs[k]'(by omega) :=
    swapAdj_getElem_of_ne j k xs (by omega) (by omega) (by omega)
  have hget_k1 : (swapAdj j xs)[k + 1]'h1k = xs[k + 1]'hk :=
    swapAdj_getElem_of_ne j (k + 1) xs (by omega) (by omega) (by omega)
  dsimp [lineHalfEdgesAux]
  simp only [hj, hk, h1j, h1k, ↓reduceDIte, hget_j0, hget_j1, hget_k0, hget_k1]
  have hdisj_j_k : xs[j]'(by omega) ≠ xs[k]'(by omega) :=
    nodup_getElem_ne hnd (by omega) (by omega) (by omega)
  have hdisj_j_k1 : xs[j]'(by omega) ≠ xs[k + 1]'hk :=
    nodup_getElem_ne hnd (by omega) hk (by omega)
  have hdisj_j1_k : xs[j + 1]'hj ≠ xs[k]'(by omega) :=
    nodup_getElem_ne hnd hj (by omega) (by omega)
  have hdisj_j1_k1 : xs[j + 1]'hj ≠ xs[k + 1]'hk :=
    nodup_getElem_ne hnd hj hk (by omega)
  cases hj_st : stepHalfEdge n l (xs[j]'(by omega)) (xs[j + 1]'hj) with
  | none =>
    cases stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) <;> rfl
  | some ej =>
    have hjl : xs[j]'(by omega) = l ∨ xs[j + 1]'hj = l := by
      dsimp [stepHalfEdge] at hj_st
      by_cases ha : xs[j]'(by omega) < n <;> by_cases hb : xs[j + 1]'hj < n <;>
        by_cases hab : xs[j]'(by omega) ≠ xs[j + 1]'hj <;>
        simp only [ha, hb, hab, ↓reduceDIte] at hj_st
      · by_cases hal : xs[j]'(by omega) = l
        · exact Or.inl hal
        · by_cases hbl : xs[j + 1]'hj = l
          · exact Or.inr hbl
          · simp only [hal, hbl, ↓reduceDIte] at hj_st
            cases hj_st
      all_goals cases hj_st
    have hnot_k : stepHalfEdge n l (xs[k]'(by omega)) (xs[k + 1]'hk) = none := by
      rcases hjl with h | h <;> exact stepHalfEdge_none (by omega) (by omega)
    rw [hnot_k]

theorem lineHalfEdges_comm_step (n l : Nat) (p q : List Nat) (j k : Nat)
    (hjk : j + 2 ≤ k ∨ k + 2 ≤ j)
    (hred : IsReducedFor (revList n) (p ++ [j, k] ++ q)) :
    lineHalfEdges n l (p ++ [j, k] ++ q) = lineHalfEdges n l (p ++ [k, j] ++ q) := by
  dsimp [lineHalfEdges]
  rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append]
  congr 1
  rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append]
  have hp_nd : (applySwaps p (revList n)).Nodup := by
    have : ∀ u xs, xs.Nodup → (applySwaps u xs).Nodup := by
      intro u; induction u with
      | nil => intro xs h; exact h
      | cons a as ih => intro xs h; exact ih (swapAdj a xs) (swapAdj_nodup a h)
    exact this p (revList n) (revList_nodup n)
  have hvalid : ValidWord n (p ++ [j, k] ++ q) := by
    rw [← revList_length n]
    exact isReducedFor_validWord (revList n) _ hred
  have hvalid_pq : ValidWord n ([j, k] ++ q) := by
    have : ∀ u v, ValidWord n (u ++ v) → ValidWord n v := by
      intro u v hv; induction u with
      | nil => exact hv
      | cons a as ih => exact ih hv.2
    exact this p ([j, k] ++ q) (by simpa [List.append_assoc] using hvalid)
  have hlen : (applySwaps p (revList n)).length = n := by
    rw [applySwaps_length, revList_length]
  have hj : j + 1 < (applySwaps p (revList n)).length := by rw [hlen]; exact hvalid_pq.1
  have hk : k + 1 < (applySwaps p (revList n)).length := by rw [hlen]; exact hvalid_pq.2.1
  rw [lineHalfEdgesAux_comm_step n l j k hjk _ hj hk hp_nd]
  have hsw : applySwaps (p ++ [j, k]) (revList n) = applySwaps (p ++ [k, j]) (revList n) := by
    rw [applySwaps_append, applySwaps_append]
    dsimp [applySwaps]
    exact (swapAdj_comm j k hjk _).symm
  rw [hsw]

theorem wordStep_comm_orbitCount (n : Nat) (u v : List Nat)
    (hred : IsReducedFor (revList n) u)
    (p q : List Nat) (j k : Nat) (hjk : j + 2 ≤ k ∨ k + 2 ≤ j)
    (hu : u = p ++ [j, k] ++ q) (hv : v = p ++ [k, j] ++ q) :
    orbitCount (pairingPerm n u) = orbitCount (pairingPerm n v) := by
  subst hu hv
  have hline : ∀ l, lineHalfEdges n l (p ++ [j, k] ++ q) = lineHalfEdges n l (p ++ [k, j] ++ q) :=
    fun l => lineHalfEdges_comm_step n l p q j k hjk hred
  have hall : allLinePairs n (p ++ [j, k] ++ q) = allLinePairs n (p ++ [k, j] ++ q) := by
    dsimp [allLinePairs]
    congr 1
    funext l
    rw [hline l]
  have hperm : pairingPerm n (p ++ [j, k] ++ q) = pairingPerm n (p ++ [k, j] ++ q) := by
    funext x
    dsimp [pairingPerm, ilineFin]
    rw [hall]
  rw [hperm]

/-! ### Part 2: Braid-move lineHalfEdges & ilineFin conjugation -/

section BraidSetup

theorem validWord_suffix {n : Nat} : ∀ u v : List Nat, ValidWord n (u ++ v) → ValidWord n v
  | [], _, hv => hv
  | _ :: u, v, hv => validWord_suffix u v hv.2

theorem applySwaps_nodup : ∀ u xs : List Nat, xs.Nodup → (applySwaps u xs).Nodup
  | [], _, h => h
  | k :: ks, xs, h => applySwaps_nodup ks (swapAdj k xs) (swapAdj_nodup k h)

theorem applySwaps_mem_lt {n : Nat} :
    ∀ u xs : List Nat, (∀ x ∈ xs, x < n) → ∀ x ∈ applySwaps u xs, x < n
  | [], _, h, x, hx => h x hx
  | k :: ks, xs, h, x, hx =>
    applySwaps_mem_lt ks (swapAdj k xs) (fun z hz => h z ((swapAdj_mem_iff k z xs).mp hz)) x hx

theorem adjPairs_append_even {α : Type} :
    ∀ (xs ys : List α), xs.length % 2 = 0 →
      adjPairs (xs ++ ys) = adjPairs xs ++ adjPairs ys
  | [], ys, _ => rfl
  | [_], _, h => by simp at h
  | a :: b :: xs, ys, h => by
    dsimp [adjPairs]
    have h' : xs.length % 2 = 0 := by simp at h; omega
    rw [adjPairs_append_even xs ys h']

theorem adjPairs_append_odd {α : Type} (xs ys : List α) (x y : α)
    (hx : xs.length % 2 = 0) :
    adjPairs (xs ++ [x, y] ++ ys) =
      adjPairs xs ++ [(x, y), (y, x)] ++ adjPairs ys := by
  rw [List.append_assoc, adjPairs_append_even xs ([x, y] ++ ys) hx]
  dsimp [adjPairs]
  simp [List.append_assoc]

theorem adjPairs_append_odd_mid {α : Type} (xs ys : List α) (p x y q : α)
    (hx : xs.length % 2 = 0) :
    adjPairs (xs ++ [p, x, y, q] ++ ys) =
      adjPairs xs ++ [(p, x), (x, p), (y, q), (q, y)] ++ adjPairs ys := by
  rw [List.append_assoc, adjPairs_append_even xs ([p, x, y, q] ++ ys) hx]
  dsimp [adjPairs]
  simp [List.append_assoc]

def portHE (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 6) : Fin (n * (n - 1)) :=
  match i.val with
  | 0 => halfEdgeOf n a b ha hb hab
  | 1 => halfEdgeOf n a c ha hc hac
  | 2 => halfEdgeOf n b a hb ha hab.symm
  | 3 => halfEdgeOf n b c hb hc hbc
  | 4 => halfEdgeOf n c a hc ha hac.symm
  | _ => halfEdgeOf n c b hc hb hbc.symm

theorem portHE_inj (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i j : Fin 6)
    (heq : portHE n a b c ha hb hc hab hac hbc i = portHE n a b c ha hb hc hab hac hbc j) :
    i = j := by
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | rfl
  | (dsimp [portHE] at heq; have h := halfEdgeOf_inj heq; omega)

theorem ivertFin_portHE (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 6) :
    ivertFin n (portHE n a b c ha hb hc hab hac hbc i) =
      portHE n a b c ha hb hc hab hac hbc (ivert6 i) := by
  rcases i with ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl
  · exact ivertFin_halfEdgeOf n a b ha hb hab
  · exact ivertFin_halfEdgeOf n a c ha hc hac
  · exact ivertFin_halfEdgeOf n b a hb ha hab.symm
  · exact ivertFin_halfEdgeOf n b c hb hc hbc
  · exact ivertFin_halfEdgeOf n c a hc ha hac.symm
  · exact ivertFin_halfEdgeOf n c b hc hb hbc.symm

def tauHE (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa pb pc : Bool) (x : Fin (n * (n - 1))) : Fin (n * (n - 1)) :=
  let P := portHE n a b c ha hb hc hab hac hbc
  match (List.finRange 6).find? (fun i => decide (x = P i)) with
  | some i => P (applyParitySwaps6 pa pb pc i)
  | none => x

theorem tauHE_portHE (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa pb pc : Bool) (i : Fin 6) :
    tauHE n a b c ha hb hc hab hac hbc pa pb pc (portHE n a b c ha hb hc hab hac hbc i) =
      portHE n a b c ha hb hc hab hac hbc (applyParitySwaps6 pa pb pc i) := by
  let P := portHE n a b c ha hb hc hab hac hbc
  dsimp [tauHE]
  cases hf : (List.finRange 6).find? (fun j => decide (P i = P j)) with
  | none =>
    exfalso
    have := List.find?_eq_none.mp hf i (List.mem_finRange i)
    simp at this
  | some j =>
    have hj_eq : P i = P j := of_decide_eq_true (List.find?_some (p := fun j => decide (P i = P j)) hf)
    have hij : i = j := portHE_inj n a b c ha hb hc hab hac hbc i j hj_eq
    subst hij; rfl

theorem applyParitySwaps6_invol (pa pb pc : Bool) (i : Fin 6) :
    applyParitySwaps6 pa pb pc (applyParitySwaps6 pa pb pc i) = i := by
  revert pa pb pc i; decide

theorem tauHE_of_not_port (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa pb pc : Bool) (x : Fin (n * (n - 1)))
    (hnot : ∀ i : Fin 6, x ≠ portHE n a b c ha hb hc hab hac hbc i) :
    tauHE n a b c ha hb hc hab hac hbc pa pb pc x = x := by
  dsimp [tauHE]
  have hnone : (List.finRange 6).find? (fun i => decide (x = portHE n a b c ha hb hc hab hac hbc i)) = none := by
    rw [List.find?_eq_none]
    intro i _; simp [hnot i]
  rw [hnone]

theorem tauHE_invol (n a b c : Nat) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (pa pb pc : Bool) (x : Fin (n * (n - 1))) :
    tauHE n a b c ha hb hc hab hac hbc pa pb pc
      (tauHE n a b c ha hb hc hab hac hbc pa pb pc x) = x := by
  by_cases hx : ∃ i : Fin 6, x = portHE n a b c ha hb hc hab hac hbc i
  · rcases hx with ⟨i, rfl⟩
    rw [tauHE_portHE, tauHE_portHE, applyParitySwaps6_invol]
  · have hnot : ∀ i : Fin 6, x ≠ portHE n a b c ha hb hc hab hac hbc i := fun i h => hx ⟨i, h⟩
    rw [tauHE_of_not_port _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnot,
        tauHE_of_not_port _ _ _ _ _ _ _ _ _ _ _ _ _ _ hnot]

theorem adjPairs_swap_even {α : Type} [DecidableEq α] (pref suf : List α) (e0 e1 : α)
    (hp : pref.length % 2 = 0) (x y : α) :
    (x, y) ∈ adjPairs (pref ++ [e1, e0] ++ suf) ↔
      (x, y) ∈ adjPairs (pref ++ [e0, e1] ++ suf) := by
  rw [adjPairs_append_odd pref suf e1 e0 hp, adjPairs_append_odd pref suf e0 e1 hp]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor <;> rintro ((h | h | h) | h) <;> simp [h]

theorem list_dropLast_append {α : Type} : ∀ (xs : List α) (h : xs ≠ []),
    xs.dropLast ++ [xs.getLast h] = xs
  | [], h => absurd rfl h
  | [x], _ => rfl
  | x :: y :: xs, _ => by
    have ih := list_dropLast_append (y :: xs) (by simp)
    change x :: (y :: xs).dropLast ++ [(y :: xs).getLast _] = x :: y :: xs
    rw [List.cons_append, ih]

theorem adjPairs_swap_odd {α : Type} [DecidableEq α] (pref suf : List α) (e0 e1 : α)
    (hp : pref.length % 2 = 1) (hs : suf.length % 2 = 1)
    (hnd : (pref ++ [e0, e1] ++ suf).Nodup)
    (f : α → α)
    (hf0 : f e0 = e1) (hf1 : f e1 = e0)
    (hf_other : ∀ z ∈ pref ++ suf, f z = z)
    (x y : α) :
    (x, y) ∈ adjPairs (pref ++ [e1, e0] ++ suf) →
      (f x, f y) ∈ adjPairs (pref ++ [e0, e1] ++ suf) := by
  cases suf with
  | nil => simp at hs
  | cons en suf' =>
    have hpref_ne : pref ≠ [] := by intro h; subst h; simp at hp
    let pref' := pref.dropLast
    let ep := pref.getLast hpref_ne
    have hpref_eq : pref = pref' ++ [ep] := (list_dropLast_append pref hpref_ne).symm
    have hpref'_len : pref'.length % 2 = 0 := by
      have hlen_p : pref.length = pref'.length + 1 := by
        have h := congrArg List.length hpref_eq
        simp at h; exact h
      omega
    have heq1 : pref ++ [e1, e0] ++ en :: suf' = pref' ++ [ep, e1, e0, en] ++ suf' := by
      rw [hpref_eq]; simp [List.append_assoc]
    have heq0 : pref ++ [e0, e1] ++ en :: suf' = pref' ++ [ep, e0, e1, en] ++ suf' := by
      rw [hpref_eq]; simp [List.append_assoc]
    rw [heq1, heq0]
    rw [adjPairs_append_odd_mid pref' suf' ep e1 e0 en hpref'_len,
        adjPairs_append_odd_mid pref' suf' ep e0 e1 en hpref'_len]
    intro hmem
    have hep_mem : ep ∈ pref ++ en :: suf' := by
      rw [hpref_eq]; simp
    have hen_mem : en ∈ pref ++ en :: suf' := by
      simp
    have hf_ep : f ep = ep := hf_other ep hep_mem
    have hf_en : f en = en := hf_other en hen_mem
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
    rcases hmem with (h1 | h2) | h3
    · left; left
      have hin : ∀ a b, (a, b) ∈ adjPairs pref' → a ∈ pref' ∧ b ∈ pref' := by
        intro a b hab
        rw [adjPairs_mem_iff] at hab
        rcases hab with ⟨r, hr, hxy⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨List.getElem_mem _, List.getElem_mem _⟩
      rcases hin x y h1 with ⟨hx, hy⟩
      have hx' : x ∈ pref ++ en :: suf' := by rw [hpref_eq]; simp [hx]
      have hy' : y ∈ pref ++ en :: suf' := by rw [hpref_eq]; simp [hy]
      rw [hf_other x hx', hf_other y hy']; exact h1
    · rcases h2 with h | h | h | h <;> injection h with hx hy <;> subst hx hy
      · left; right; left; rw [hf_ep, hf1]
      · left; right; right; left; rw [hf1, hf_ep]
      · left; right; right; right; left; rw [hf0, hf_en]
      · left; right; right; right; right; rw [hf_en, hf0]
    · right
      have hin : ∀ a b, (a, b) ∈ adjPairs suf' → a ∈ suf' ∧ b ∈ suf' := by
        intro a b hab
        rw [adjPairs_mem_iff] at hab
        rcases hab with ⟨r, hr, hxy⟩
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨List.getElem_mem _, List.getElem_mem _⟩
      rcases hin x y h3 with ⟨hx, hy⟩
      have hx' : x ∈ pref ++ en :: suf' := by simp [hx]
      have hy' : y ∈ pref ++ en :: suf' := by simp [hy]
      rw [hf_other x hx', hf_other y hy']; exact h3


theorem adjPairs_mem_endpoints {α : Type} [DecidableEq α] (xs : List α) (x y : α)
    (h : (x, y) ∈ adjPairs xs) : x ∈ xs ∧ y ∈ xs := by
  rw [adjPairs_mem_iff] at h
  rcases h with ⟨r, hr, hxy⟩
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact ⟨List.getElem_mem _, List.getElem_mem _⟩

theorem braid_line_adjPairs_conj {α : Type} [DecidableEq α]
    (pref suf : List α) (e0 e1 : α)
    (hlen : (pref ++ [e0, e1] ++ suf).length % 2 = 0)
    (hnd : (pref ++ [e0, e1] ++ suf).Nodup)
    (f : α → α)
    (hf_other : ∀ z ∈ pref ++ suf, f z = z)
    (hf_mid : if pref.length % 2 = 0 then f e0 = e0 ∧ f e1 = e1 else f e0 = e1 ∧ f e1 = e0)
    (x y : α) (h : (x, y) ∈ adjPairs (pref ++ [e1, e0] ++ suf)) :
    (f x, f y) ∈ adjPairs (pref ++ [e0, e1] ++ suf) := by
  by_cases hp : pref.length % 2 = 0
  · simp only [hp, ↓reduceIte] at hf_mid
    have h1 := (adjPairs_swap_even pref suf e0 e1 hp x y).mp h
    have ⟨hx, hy⟩ := adjPairs_mem_endpoints _ x y h1
    have hfx : f x = x := by
      rcases List.mem_append.mp hx with hx1 | hx2
      · rcases List.mem_append.mp hx1 with hxp | hxm
        · exact hf_other x (List.mem_append_left suf hxp)
        · rcases List.mem_cons.mp hxm with rfl | hxm2
          · exact hf_mid.1
          · rw [List.mem_singleton] at hxm2; subst hxm2; exact hf_mid.2
      · exact hf_other x (List.mem_append_right pref hx2)
    have hfy : f y = y := by
      rcases List.mem_append.mp hy with hy1 | hy2
      · rcases List.mem_append.mp hy1 with hyp | hym
        · exact hf_other y (List.mem_append_left suf hyp)
        · rcases List.mem_cons.mp hym with rfl | hym2
          · exact hf_mid.1
          · rw [List.mem_singleton] at hym2; subst hym2; exact hf_mid.2
      · exact hf_other y (List.mem_append_right pref hy2)
    rw [hfx, hfy]; exact h1
  · simp only [hp, ↓reduceIte] at hf_mid
    have hp1 : pref.length % 2 = 1 := by omega
    have hs1 : suf.length % 2 = 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    exact adjPairs_swap_odd pref suf e0 e1 hp1 hs1 hnd f hf_mid.1 hf_mid.2 hf_other x y h

theorem lineHalfEdgesAux_braid_3 (n k : Nat) (xs : List Nat) (hk : k + 2 < xs.length)
    (hlt : ∀ z ∈ xs, z < n) (hnd : xs.Nodup) :
    let a := xs[k]'(by omega)
    let b := xs[k + 1]'(by omega)
    let c := xs[k + 2]'hk
    have ha : a < n := hlt _ (List.getElem_mem _)
    have hb : b < n := hlt _ (List.getElem_mem _)
    have hc : c < n := hlt _ (List.getElem_mem _)
    have hab : a ≠ b := nodup_getElem_ne hnd (by omega) (by omega) (by omega)
    have hac : a ≠ c := nodup_getElem_ne hnd (by omega) hk (by omega)
    have hbc : b ≠ c := nodup_getElem_ne hnd (by omega) hk (by omega)
    let P := portHE n a b c ha hb hc hab hac hbc
    (lineHalfEdgesAux n a [k, k + 1, k] xs = [P 0, P 1] ∧
     lineHalfEdgesAux n a [k + 1, k, k + 1] xs = [P 1, P 0]) ∧
    (lineHalfEdgesAux n b [k, k + 1, k] xs = [P 2, P 3] ∧
     lineHalfEdgesAux n b [k + 1, k, k + 1] xs = [P 3, P 2]) ∧
    (lineHalfEdgesAux n c [k, k + 1, k] xs = [P 4, P 5] ∧
     lineHalfEdgesAux n c [k + 1, k, k + 1] xs = [P 5, P 4]) ∧
    (∀ l, l ≠ a → l ≠ b → l ≠ c →
      lineHalfEdgesAux n l [k, k + 1, k] xs = [] ∧
      lineHalfEdgesAux n l [k + 1, k, k + 1] xs = []) := by
  intro a b c ha hb hc hab hac hbc P
  have h1k : k + 1 < (swapAdj k xs).length := by rw [swapAdj_length]; omega
  have h1k1 : k + 2 < (swapAdj k xs).length := by rw [swapAdj_length]; exact hk
  have h2k : k + 1 < (swapAdj (k + 1) (swapAdj k xs)).length := by
    rw [swapAdj_length, swapAdj_length]; omega
  have h3k1 : k + 2 < (swapAdj (k + 1) xs).length := by rw [swapAdj_length]; exact hk
  have h4k : k + 1 < (swapAdj k (swapAdj (k + 1) xs)).length := by
    rw [swapAdj_length, swapAdj_length]; omega
  have s0_0 : (swapAdj k xs)[k + 1]'h1k = a := swapAdj_getElem_k1 k xs (by omega)
  have s0_1 : (swapAdj k xs)[k + 2]'h1k1 = c :=
    swapAdj_getElem_of_ne k (k + 2) xs hk (by omega) (by omega)
  have s0_k : (swapAdj k xs)[k]'(by omega) = b := swapAdj_getElem_k k xs (by omega)
  have s1_0 : (swapAdj (k + 1) (swapAdj k xs))[k]'(by omega) = b := by
    rw [swapAdj_getElem_of_ne (k + 1) k (swapAdj k xs) (by rw [swapAdj_length]; omega) (by omega) (by omega)]
    exact s0_k
  have s1_1 : (swapAdj (k + 1) (swapAdj k xs))[k + 1]'h2k = c := by
    rw [swapAdj_getElem_k (k + 1) (swapAdj k xs) h1k1]; exact s0_1
  have t0_0 : (swapAdj (k + 1) xs)[k + 1]'(by omega) = c := swapAdj_getElem_k (k + 1) xs hk
  have t0_1 : (swapAdj (k + 1) xs)[k + 2]'h3k1 = b := swapAdj_getElem_k1 (k + 1) xs hk
  have t0_k : (swapAdj (k + 1) xs)[k]'(by omega) = a :=
    swapAdj_getElem_of_ne (k + 1) k xs (by omega) (by omega) (by omega)
  have t1_0 : (swapAdj k (swapAdj (k + 1) xs))[k + 1]'h4k = a := by
    rw [swapAdj_getElem_k1 k (swapAdj (k + 1) xs) (by rw [swapAdj_length]; omega)]; exact t0_k
  have t1_1 : (swapAdj k (swapAdj (k + 1) xs))[k + 2]'(by rw [swapAdj_length, swapAdj_length]; exact hk) = b := by
    rw [swapAdj_getElem_of_ne k (k + 2) (swapAdj (k + 1) xs) (by rw [swapAdj_length]; exact hk) (by omega) (by omega)]
    exact t0_1
  have hk0 : k + 1 < xs.length := by omega
  have hk1 : k + 1 + 1 < xs.length := hk
  have ht0 : k + 1 < (swapAdj (k + 1) xs).length := by rw [swapAdj_length]; omega
  have ht1 : k + 1 + 1 < (swapAdj k (swapAdj (k + 1) xs)).length := by
    rw [swapAdj_length, swapAdj_length]; exact hk
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun l hla hlb hlc => ⟨?_, ?_⟩⟩
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk0, dite_eq_left h1k1, dite_eq_left h2k, s0_0, s0_1, s1_0, s1_1]
    change (match stepHalfEdge n a a b with | some e => _ | none => _) = [P 0, P 1]
    rw [stepHalfEdge_left ha hb hab rfl, stepHalfEdge_left ha hc hac rfl, stepHalfEdge_none hab.symm hac.symm]
    rfl
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk1, dite_eq_left ht0, dite_eq_left ht1, t0_0, t0_k, t1_0, t1_1]
    change (match stepHalfEdge n a b c with | some e => _ | none => _) = [P 1, P 0]
    rw [stepHalfEdge_none hab.symm hac.symm, stepHalfEdge_left ha hc hac rfl, stepHalfEdge_left ha hb hab rfl]
    rfl
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk0, dite_eq_left h1k1, dite_eq_left h2k, s0_0, s0_1, s1_0, s1_1]
    change (match stepHalfEdge n b a b with | some e => _ | none => _) = [P 2, P 3]
    rw [stepHalfEdge_right ha hb hab hab rfl, stepHalfEdge_none hab hbc.symm, stepHalfEdge_left hb hc hbc rfl]
    rfl
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk1, dite_eq_left ht0, dite_eq_left ht1, t0_0, t0_k, t1_0, t1_1]
    change (match stepHalfEdge n b b c with | some e => _ | none => _) = [P 3, P 2]
    rw [stepHalfEdge_left hb hc hbc rfl, stepHalfEdge_none hab hbc.symm, stepHalfEdge_right ha hb hab hab rfl]
    rfl
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk0, dite_eq_left h1k1, dite_eq_left h2k, s0_0, s0_1, s1_0, s1_1]
    change (match stepHalfEdge n c a b with | some e => _ | none => _) = [P 4, P 5]
    rw [stepHalfEdge_none hac hbc, stepHalfEdge_right ha hc hac hac rfl, stepHalfEdge_right hb hc hbc hbc rfl]
    rfl
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk1, dite_eq_left ht0, dite_eq_left ht1, t0_0, t0_k, t1_0, t1_1]
    change (match stepHalfEdge n c b c with | some e => _ | none => _) = [P 5, P 4]
    rw [stepHalfEdge_right hb hc hbc hbc rfl, stepHalfEdge_right ha hc hac hac rfl, stepHalfEdge_none hac hbc]
    rfl
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk0, dite_eq_left h1k1, dite_eq_left h2k, s0_0, s0_1, s1_0, s1_1]
    change (match stepHalfEdge n l a b with | some e => _ | none => _) = []
    rw [stepHalfEdge_none hla.symm hlb.symm, stepHalfEdge_none hla.symm hlc.symm, stepHalfEdge_none hlb.symm hlc.symm]
  · dsimp [lineHalfEdgesAux]
    simp only [dite_eq_left hk1, dite_eq_left ht0, dite_eq_left ht1, t0_0, t0_k, t1_0, t1_1]
    change (match stepHalfEdge n l b c with | some e => _ | none => _) = []
    rw [stepHalfEdge_none hlb.symm hlc.symm, stepHalfEdge_none hla.symm hlc.symm, stepHalfEdge_none hla.symm hlb.symm]

theorem braid_hk_lt (n : Nat) (p q : List Nat) (k : Nat)
    (hred : IsReducedFor (revList n) (p ++ [k, k + 1, k] ++ q)) :
    k + 2 < (applySwaps p (revList n)).length := by
  have hvalid : ValidWord n (p ++ [k, k + 1, k] ++ q) := by
    rw [← revList_length n]; exact isReducedFor_validWord _ _ hred
  have hvs := validWord_suffix p ([k, k + 1, k] ++ q) (by simpa [List.append_assoc] using hvalid)
  have hlen : (applySwaps p (revList n)).length = n := by rw [applySwaps_length, revList_length]
  have hk1 := hvs.2.1; omega

theorem braid_ilineFin_conj (n : Nat) (hodd : n % 2 = 1)
    (p q : List Nat) (k : Nat)
    (hred : IsReducedFor (revList n) (p ++ [k, k + 1, k] ++ q)) :
    let u := p ++ [k, k + 1, k] ++ q
    let v := p ++ [k + 1, k, k + 1] ++ q
    let xs := applySwaps p (revList n)
    have hk : k + 2 < xs.length := braid_hk_lt n p q k hred
    let a := xs[k]'(by omega)
    let b := xs[k + 1]'(by omega)
    let c := xs[k + 2]'hk
    have hlt_xs : ∀ z ∈ xs, z < n := applySwaps_mem_lt p (revList n) (revList_mem_lt n)
    have hnd_xs : xs.Nodup := applySwaps_nodup p (revList n) (revList_nodup n)
    have ha : a < n := hlt_xs _ (List.getElem_mem _)
    have hb : b < n := hlt_xs _ (List.getElem_mem _)
    have hc : c < n := hlt_xs _ (List.getElem_mem _)
    have hab : a ≠ b := nodup_getElem_ne hnd_xs (by omega) (by omega) (by omega)
    have hac : a ≠ c := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    have hbc : b ≠ c := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    let pa := decide ((lineHalfEdgesAux n a p (revList n)).length % 2 = 1)
    let pb := decide ((lineHalfEdgesAux n b p (revList n)).length % 2 = 1)
    let pc := decide ((lineHalfEdgesAux n c p (revList n)).length % 2 = 1)
    let τ := tauHE n a b c ha hb hc hab hac hbc pa pb pc
    ∀ x : Fin (n * (n - 1)), ilineFin n v x = τ (ilineFin n u (τ x)) := by
  intro u v xs hk a b c hlt_xs hnd_xs ha hb hc hab hac hbc pa pb pc τ x
  have hbraid := lineHalfEdgesAux_braid_3 n k xs hk hlt_xs hnd_xs
  dsimp at hbraid
  have hsw_eq : applySwaps (p ++ [k, k + 1, k]) (revList n) =
      applySwaps (p ++ [k + 1, k, k + 1]) (revList n) := by
    rw [applySwaps_append, applySwaps_append]
    dsimp [applySwaps]
    exact swapAdj_braid k (applySwaps p (revList n)) hk
  have hstep : WordStep u v := by
    have : ∀ p0 : List Nat, WordStep (p0 ++ [k, k + 1, k] ++ q) (p0 ++ [k + 1, k, k + 1] ++ q) := by
      intro p0; induction p0 with
      | nil => exact WordStep.braidL k q
      | cons hd tl ih => exact WordStep.congr hd ih
    exact this p
  have hweq : WordEquiv u v := WordEquiv.step hstep
  have hred_v : IsReducedFor (revList n) v := (wordEquiv_isReducedFor hweq).mp hred
  have hall_conj : ∀ x y : Fin (n * (n - 1)),
      (x, y) ∈ allLinePairs n v → (τ x, τ y) ∈ allLinePairs n u := by
    intro x y hxy
    rw [allLinePairs_mem_iff] at hxy ⊢
    rcases hxy with ⟨l, hl, hxy_adj⟩
    refine ⟨l, hl, ?_⟩
    have hlu : lineHalfEdges n l u =
        lineHalfEdgesAux n l p (revList n) ++
        lineHalfEdgesAux n l [k, k + 1, k] xs ++
        lineHalfEdgesAux n l q (applySwaps (p ++ [k, k + 1, k]) (revList n)) := by
      dsimp [lineHalfEdges, u]
      rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append]
    have hlv : lineHalfEdges n l v =
        lineHalfEdgesAux n l p (revList n) ++
        lineHalfEdgesAux n l [k + 1, k, k + 1] xs ++
        lineHalfEdgesAux n l q (applySwaps (p ++ [k + 1, k, k + 1]) (revList n)) := by
      dsimp [lineHalfEdges, v]
      rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append]
    have hlen_u : (lineHalfEdges n l u).length = n - 1 := lineHalfEdges_length n l u hl hred
    have hnd_u : (lineHalfEdges n l u).Nodup := lineHalfEdges_nodup n l u hred
    have heven : (n - 1) % 2 = 0 := by omega
    let P := portHE n a b c ha hb hc hab hac hbc
    have htau_other : ∀ l0, l0 ≠ a → l0 ≠ b → l0 ≠ c →
        ∀ z ∈ lineHalfEdges n l0 u, τ z = z := by
      intro l0 hl0a hl0b hl0c z hz
      apply tauHE_of_not_port
      intro i hi
      subst hi
      rcases i with ⟨i, hi⟩
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact lineHalfEdges_disjoint n l0 a u hl0a hred _ hz (by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.1.1]; simp)
      · exact lineHalfEdges_disjoint n l0 a u hl0a hred _ hz (by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.1.1]; simp)
      · exact lineHalfEdges_disjoint n l0 b u hl0b hred _ hz (by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.2.1.1]; simp)
      · exact lineHalfEdges_disjoint n l0 b u hl0b hred _ hz (by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.2.1.1]; simp)
      · exact lineHalfEdges_disjoint n l0 c u hl0c hred _ hz (by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.2.2.1.1]; simp)
      · exact lineHalfEdges_disjoint n l0 c u hl0c hred _ hz (by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.2.2.1.1]; simp)
    have htau_not_on_line : ∀ l0 (hl0 : l0 < n) (e0 e1 : Fin (n * (n - 1)))
        (pref suf : List (Fin (n * (n - 1))))
        (heq_l0 : lineHalfEdges n l0 u = pref ++ [e0, e1] ++ suf)
        (he0 : ∃ i0 : Fin 6, e0 = P i0) (he1 : ∃ i1 : Fin 6, e1 = P i1)
        (hother_ports : ∀ i : Fin 6, P i ≠ e0 → P i ≠ e1 → P i ∉ lineHalfEdges n l0 u),
        ∀ z ∈ pref ++ suf, τ z = z := by
      intro l0 hl0 e0 e1 pref suf heq_l0 he0 he1 hother_ports z hz
      have hnd_l0 := lineHalfEdges_nodup n l0 u hred
      rw [heq_l0] at hnd_l0
      apply tauHE_of_not_port
      intro i hi
      subst hi
      by_cases h0 : P i = e0
      · rw [List.mem_append] at hz
        rw [List.nodup_append] at hnd_l0
        rcases hz with hzp | hzs
        · rw [List.nodup_append] at hnd_l0
          exact absurd h0 (hnd_l0.1.2.2 (P i) hzp e0 List.mem_cons_self)
        · exact hnd_l0.2.2 e0 (List.mem_append_right _ List.mem_cons_self) (P i) hzs h0.symm
      · by_cases h1 : P i = e1
        · rw [List.mem_append] at hz
          rw [List.nodup_append] at hnd_l0
          rcases hz with hzp | hzs
          · rw [List.nodup_append] at hnd_l0
            exact absurd h1 (hnd_l0.1.2.2 (P i) hzp e1 (List.mem_cons_of_mem _ List.mem_cons_self))
          · exact hnd_l0.2.2 e1 (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)) (P i) hzs h1.symm
        · apply hother_ports i h0 h1
          rw [heq_l0]
          rcases List.mem_append.mp hz with hzp | hzs
          · exact List.mem_append_left _ (List.mem_append_left _ hzp)
          · exact List.mem_append_right _ hzs
    have hdisj_port : ∀ l0 (hl0 : l0 < n) (i : Fin 6),
        (l0 ≠ a → i = 0 ∨ i = 1 → P i ∉ lineHalfEdges n l0 u) ∧
        (l0 ≠ b → i = 2 ∨ i = 3 → P i ∉ lineHalfEdges n l0 u) ∧
        (l0 ≠ c → i = 4 ∨ i = 5 → P i ∉ lineHalfEdges n l0 u) := by
      intro l0 hl0 i
      refine ⟨fun hne hi hmem => ?_, fun hne hi hmem => ?_, fun hne hi hmem => ?_⟩
      · apply lineHalfEdges_disjoint n l0 a u hne hred _ hmem
        have : lineHalfEdges n a u = lineHalfEdgesAux n a p (revList n) ++
            [P 0, P 1] ++ lineHalfEdgesAux n a q (applySwaps (p ++ [k, k + 1, k]) (revList n)) := by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.1.1, applySwaps_append]
        rw [this]; rcases hi with rfl | rfl <;> simp
      · apply lineHalfEdges_disjoint n l0 b u hne hred _ hmem
        have : lineHalfEdges n b u = lineHalfEdgesAux n b p (revList n) ++
            [P 2, P 3] ++ lineHalfEdgesAux n b q (applySwaps (p ++ [k, k + 1, k]) (revList n)) := by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.2.1.1, applySwaps_append]
        rw [this]; rcases hi with rfl | rfl <;> simp
      · apply lineHalfEdges_disjoint n l0 c u hne hred _ hmem
        have : lineHalfEdges n c u = lineHalfEdgesAux n c p (revList n) ++
            [P 4, P 5] ++ lineHalfEdgesAux n c q (applySwaps (p ++ [k, k + 1, k]) (revList n)) := by
          dsimp [lineHalfEdges, u, P, a, b, c]; rw [lineHalfEdgesAux_append, lineHalfEdgesAux_append, hbraid.2.2.1.1, applySwaps_append]
        rw [this]; rcases hi with rfl | rfl <;> simp
    by_cases hla : l = a
    · subst hla
      rw [hlv, hbraid.1.2, ← hsw_eq] at hxy_adj
      rw [hlu, hbraid.1.1]
      have hother := htau_not_on_line a ha (P 0) (P 1) _ _ (by rw [hlu, hbraid.1.1]) ⟨0, rfl⟩ ⟨1, rfl⟩
        (fun i h0 h1 => by
          rcases i with ⟨i, hi⟩
          rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
            rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd rfl h0
          · exact absurd rfl h1
          · exact (hdisj_port a ha 2).2.1 hab (Or.inl rfl)
          · exact (hdisj_port a ha 3).2.1 hab (Or.inr rfl)
          · exact (hdisj_port a ha 4).2.2 hac (Or.inl rfl)
          · exact (hdisj_port a ha 5).2.2 hac (Or.inr rfl))
      apply braid_line_adjPairs_conj _ _ (P 0) (P 1) (by rw [← hbraid.1.1, ← hlu, hlen_u]; exact heven)
        (by rw [← hbraid.1.1, ← hlu]; exact hnd_u) τ hother
      · have ht0 := tauHE_portHE n a b c ha hb hc hab hac hbc pa pb pc 0
        have ht1 := tauHE_portHE n a b c ha hb hc hab hac hbc pa pb pc 1
        by_cases hpa : (lineHalfEdgesAux n a p (revList n)).length % 2 = 0
        · have hpaf : pa = false := by dsimp [pa]; simp [show (lineHalfEdgesAux n a p (revList n)).length % 2 ≠ 1 by omega]
          simp only [hpa, ↓reduceIte]; dsimp [τ]; rw [ht0, ht1, hpaf]
          constructor <;> dsimp [P, applyParitySwaps6, swap01, swap23, swap45] <;> cases pb <;> cases pc <;> rfl
        · have hpat : pa = true := by dsimp [pa]; simp [show (lineHalfEdgesAux n a p (revList n)).length % 2 = 1 by omega]
          simp only [hpa, ↓reduceIte]; dsimp [τ]; rw [ht0, ht1, hpat]
          constructor <;> dsimp [P, applyParitySwaps6, swap01, swap23, swap45] <;> cases pb <;> cases pc <;> rfl
      · exact hxy_adj
    · by_cases hlb : l = b
      · subst hlb
        rw [hlv, hbraid.2.1.2, ← hsw_eq] at hxy_adj
        rw [hlu, hbraid.2.1.1]
        have hother := htau_not_on_line b hb (P 2) (P 3) _ _ (by rw [hlu, hbraid.2.1.1]) ⟨2, rfl⟩ ⟨3, rfl⟩
          (fun i h0 h1 => by
            rcases i with ⟨i, hi⟩
            rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · exact (hdisj_port b hb 0).1 hab.symm (Or.inl rfl)
            · exact (hdisj_port b hb 1).1 hab.symm (Or.inr rfl)
            · exact absurd rfl h0
            · exact absurd rfl h1
            · exact (hdisj_port b hb 4).2.2 hbc (Or.inl rfl)
            · exact (hdisj_port b hb 5).2.2 hbc (Or.inr rfl))
        apply braid_line_adjPairs_conj _ _ (P 2) (P 3) (by rw [← hbraid.2.1.1, ← hlu, hlen_u]; exact heven)
          (by rw [← hbraid.2.1.1, ← hlu]; exact hnd_u) τ hother
        · have ht2 := tauHE_portHE n a b c ha hb hc hab hac hbc pa pb pc 2
          have ht3 := tauHE_portHE n a b c ha hb hc hab hac hbc pa pb pc 3
          by_cases hpb : (lineHalfEdgesAux n b p (revList n)).length % 2 = 0
          · have hpbf : pb = false := by dsimp [pb]; simp [show (lineHalfEdgesAux n b p (revList n)).length % 2 ≠ 1 by omega]
            simp only [hpb, ↓reduceIte]; dsimp [τ]; rw [ht2, ht3, hpbf]
            constructor <;> dsimp [P, applyParitySwaps6, swap01, swap23, swap45] <;> cases pa <;> cases pc <;> rfl
          · have hpbt : pb = true := by dsimp [pb]; simp [show (lineHalfEdgesAux n b p (revList n)).length % 2 = 1 by omega]
            simp only [hpb, ↓reduceIte]; dsimp [τ]; rw [ht2, ht3, hpbt]
            constructor <;> dsimp [P, applyParitySwaps6, swap01, swap23, swap45] <;> cases pa <;> cases pc <;> rfl
        · exact hxy_adj
      · by_cases hlc : l = c
        · subst hlc
          rw [hlv, hbraid.2.2.1.2, ← hsw_eq] at hxy_adj
          rw [hlu, hbraid.2.2.1.1]
          have hother := htau_not_on_line c hc (P 4) (P 5) _ _ (by rw [hlu, hbraid.2.2.1.1]) ⟨4, rfl⟩ ⟨5, rfl⟩
            (fun i h0 h1 => by
              rcases i with ⟨i, hi⟩
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
                rfl | rfl | rfl | rfl | rfl | rfl
              · exact (hdisj_port c hc 0).1 hac.symm (Or.inl rfl)
              · exact (hdisj_port c hc 1).1 hac.symm (Or.inr rfl)
              · exact (hdisj_port c hc 2).2.1 hbc.symm (Or.inl rfl)
              · exact (hdisj_port c hc 3).2.1 hbc.symm (Or.inr rfl)
              · exact absurd rfl h0
              · exact absurd rfl h1)
          apply braid_line_adjPairs_conj _ _ (P 4) (P 5) (by rw [← hbraid.2.2.1.1, ← hlu, hlen_u]; exact heven)
            (by rw [← hbraid.2.2.1.1, ← hlu]; exact hnd_u) τ hother
          · have ht4 := tauHE_portHE n a b c ha hb hc hab hac hbc pa pb pc 4
            have ht5 := tauHE_portHE n a b c ha hb hc hab hac hbc pa pb pc 5
            by_cases hpc : (lineHalfEdgesAux n c p (revList n)).length % 2 = 0
            · have hpcf : pc = false := by dsimp [pc]; simp [show (lineHalfEdgesAux n c p (revList n)).length % 2 ≠ 1 by omega]
              simp only [hpc, ↓reduceIte]; dsimp [τ]; rw [ht4, ht5, hpcf]
              constructor <;> dsimp [P, applyParitySwaps6, swap01, swap23, swap45] <;> cases pa <;> cases pb <;> rfl
            · have hpct : pc = true := by dsimp [pc]; simp [show (lineHalfEdgesAux n c p (revList n)).length % 2 = 1 by omega]
              simp only [hpc, ↓reduceIte]; dsimp [τ]; rw [ht4, ht5, hpct]
              constructor <;> dsimp [P, applyParitySwaps6, swap01, swap23, swap45] <;> cases pa <;> cases pb <;> rfl
          · exact hxy_adj
        · have hoth := hbraid.2.2.2 l hla hlb hlc
          have heq_l : lineHalfEdges n l v = lineHalfEdges n l u := by
            rw [hlv, hlu, hoth.1, hoth.2, hsw_eq]
          rw [heq_l] at hxy_adj
          have ⟨hx, hy⟩ := adjPairs_mem_endpoints _ x y hxy_adj
          rw [htau_other l hla hlb hlc x hx, htau_other l hla hlb hlc y hy]
          exact hxy_adj
  rcases mem_allLinePairs_of_odd n hodd v hred_v x with ⟨y, hxy⟩
  have hv_eq : ilineFin n v x = y := ilineFin_eq_of_mem n v hred_v x y hxy
  have hxy_u := hall_conj x y hxy
  have hu_eq : ilineFin n u (τ x) = τ y := ilineFin_eq_of_mem n u hred (τ x) (τ y) hxy_u
  rw [hv_eq, hu_eq]; dsimp [τ]; rw [tauHE_invol]

end BraidSetup


/-! ### Part 3: Six-port parity, exterior matching, and braid-move orbitCount mod 4 -/

def geomPos6 (x : Fin 6) : Nat :=
  match x.val with
  | 0 => 0
  | 2 => 1
  | 4 => 2
  | 1 => 3
  | 3 => 4
  | _ => 5

def chordsCrossGeom6 (a b c d : Fin 6) : Bool :=
  let p1 := min (geomPos6 a) (geomPos6 b)
  let q1 := max (geomPos6 a) (geomPos6 b)
  let p2 := min (geomPos6 c) (geomPos6 d)
  let q2 := max (geomPos6 c) (geomPos6 d)
  (p1 < p2 && p2 < q1 && q1 < q2) || (p2 < p1 && p1 < q2 && q2 < q1)

def isNonCrossingGeom6 (M : Fin 6 → Fin 6) : Bool :=
  (List.finRange 6).all (fun a =>
    (List.finRange 6).all (fun c =>
      !chordsCrossGeom6 a (M a) c (M c)))

theorem braid_six_port_parity_general_aux :
    fpfInvol6List.all (fun M =>
      [false, true].all (fun pa =>
        [false, true].all (fun pb =>
          [false, true].all (fun pc =>
            if (!pa && M 0 != 1) || (!pb && M 2 != 3) || (!pc && M 4 != 5) then true
            else if (pa && pb && pc) && !isNonCrossingGeom6 M then true
            else
              let τ := applyParitySwaps6 pa pb pc
              let M' := comp6 τ (comp6 M τ)
              decide (orbitCount (comp6 M ivert6) % 4 == orbitCount (comp6 M' ivert6) % 4))))) = true := by
  decide

theorem fpfInvol6List_complete (M : Fin 6 → Fin 6)
    (hinvol : ∀ x, M (M x) = x) (hfpf : ∀ x, M x ≠ x) :
    ∃ M0 ∈ fpfInvol6List, ∀ x, M x = M0 x := by
  have fin6_cases : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by
    intro ⟨x, hx⟩
    rcases (show x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have hinj : ∀ a b, M a = M b → a = b := by
    intro a b hab
    have := congrArg M hab
    simpa [hinvol] using this
  have h_eq : ∀ (a0 a1 a2 a3 a4 a5 : Fin 6),
      M 0 = a0 → M 1 = a1 → M 2 = a2 → M 3 = a3 → M 4 = a4 → M 5 = a5 →
      ∀ x : Fin 6, M x = (match x.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5) := by
    intro a0 a1 a2 a3 a4 a5 h0' h1' h2' h3' h4' h5' x
    rcases fin6_cases x with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have mem_mk : ∀ (a0 a1 a2 a3 a4 a5 : Fin 6),
      (fun x : Fin 6 => match x.val with | 0 => a0 | 1 => a1 | 2 => a2 | 3 => a3 | 4 => a4 | _ => a5) =
      (let mk (b0 b1 b2 b3 b4 b5 : Fin 6) : Fin 6 → Fin 6 := fun x =>
        match x.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5
       mk a0 a1 a2 a3 a4 a5) := fun _ _ _ _ _ _ => rfl
  rcases fin6_cases (M 0) with hm0 | hm0 | hm0 | hm0 | hm0 | hm0
  · exact absurd hm0 (hfpf 0)
  · have hm1 : M 1 = 0 := by rw [← hm0, hinvol]
    rcases fin6_cases (M 2) with hm2 | hm2 | hm2 | hm2 | hm2 | hm2
    · exact absurd (hinj 2 1 (hm2.trans hm1.symm)) (by decide)
    · exact absurd (hinj 2 0 (hm2.trans hm0.symm)) (by decide)
    · exact absurd hm2 (hfpf 2)
    · have hm3 : M 3 = 2 := by rw [← hm2, hinvol]
      rcases fin6_cases (M 4) with hm4 | hm4 | hm4 | hm4 | hm4 | hm4
      · exact absurd (hinj 4 1 (hm4.trans hm1.symm)) (by decide)
      · exact absurd (hinj 4 0 (hm4.trans hm0.symm)) (by decide)
      · exact absurd (hinj 4 3 (hm4.trans hm3.symm)) (by decide)
      · exact absurd (hinj 4 2 (hm4.trans hm2.symm)) (by decide)
      · exact absurd hm4 (hfpf 4)
      · have hm5 : M 5 = 4 := by rw [← hm4, hinvol]
        exact ⟨_, List.mem_cons_self, h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · have hm4 : M 4 = 2 := by rw [← hm2, hinvol]
      rcases fin6_cases (M 3) with hm3 | hm3 | hm3 | hm3 | hm3 | hm3
      · exact absurd (hinj 3 1 (hm3.trans hm1.symm)) (by decide)
      · exact absurd (hinj 3 0 (hm3.trans hm0.symm)) (by decide)
      · exact absurd (hinj 3 4 (hm3.trans hm4.symm)) (by decide)
      · exact absurd hm3 (hfpf 3)
      · exact absurd (hinj 3 2 (hm3.trans hm2.symm)) (by decide)
      · have hm5 : M 5 = 3 := by rw [← hm3, hinvol]
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · have hm5 : M 5 = 2 := by rw [← hm2, hinvol]
      rcases fin6_cases (M 3) with hm3 | hm3 | hm3 | hm3 | hm3 | hm3
      · exact absurd (hinj 3 1 (hm3.trans hm1.symm)) (by decide)
      · exact absurd (hinj 3 0 (hm3.trans hm0.symm)) (by decide)
      · exact absurd (hinj 3 5 (hm3.trans hm5.symm)) (by decide)
      · exact absurd hm3 (hfpf 3)
      · have hm4 : M 4 = 3 := by rw [← hm3, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
      · exact absurd (hinj 3 2 (hm3.trans hm2.symm)) (by decide)
  · have hm2 : M 2 = 0 := by rw [← hm0, hinvol]
    rcases fin6_cases (M 1) with hm1 | hm1 | hm1 | hm1 | hm1 | hm1
    · exact absurd (hinj 1 2 (hm1.trans hm2.symm)) (by decide)
    · exact absurd hm1 (hfpf 1)
    · exact absurd (hinj 1 0 (hm1.trans hm0.symm)) (by decide)
    · have hm3 : M 3 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 4) with hm4 | hm4 | hm4 | hm4 | hm4 | hm4
      · exact absurd (hinj 4 2 (hm4.trans hm2.symm)) (by decide)
      · exact absurd (hinj 4 3 (hm4.trans hm3.symm)) (by decide)
      · exact absurd (hinj 4 0 (hm4.trans hm0.symm)) (by decide)
      · exact absurd (hinj 4 1 (hm4.trans hm1.symm)) (by decide)
      · exact absurd hm4 (hfpf 4)
      · have hm5 : M 5 = 4 := by rw [← hm4, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · have hm4 : M 4 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 3) with hm3 | hm3 | hm3 | hm3 | hm3 | hm3
      · exact absurd (hinj 3 2 (hm3.trans hm2.symm)) (by decide)
      · exact absurd (hinj 3 4 (hm3.trans hm4.symm)) (by decide)
      · exact absurd (hinj 3 0 (hm3.trans hm0.symm)) (by decide)
      · exact absurd hm3 (hfpf 3)
      · exact absurd (hinj 3 1 (hm3.trans hm1.symm)) (by decide)
      · have hm5 : M 5 = 3 := by rw [← hm3, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · have hm5 : M 5 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 3) with hm3 | hm3 | hm3 | hm3 | hm3 | hm3
      · exact absurd (hinj 3 2 (hm3.trans hm2.symm)) (by decide)
      · exact absurd (hinj 3 5 (hm3.trans hm5.symm)) (by decide)
      · exact absurd (hinj 3 0 (hm3.trans hm0.symm)) (by decide)
      · exact absurd hm3 (hfpf 3)
      · have hm4 : M 4 = 3 := by rw [← hm3, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
      · exact absurd (hinj 3 1 (hm3.trans hm1.symm)) (by decide)
  · have hm3 : M 3 = 0 := by rw [← hm0, hinvol]
    rcases fin6_cases (M 1) with hm1 | hm1 | hm1 | hm1 | hm1 | hm1
    · exact absurd (hinj 1 3 (hm1.trans hm3.symm)) (by decide)
    · exact absurd hm1 (hfpf 1)
    · have hm2 : M 2 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 4) with hm4 | hm4 | hm4 | hm4 | hm4 | hm4
      · exact absurd (hinj 4 3 (hm4.trans hm3.symm)) (by decide)
      · exact absurd (hinj 4 2 (hm4.trans hm2.symm)) (by decide)
      · exact absurd (hinj 4 1 (hm4.trans hm1.symm)) (by decide)
      · exact absurd (hinj 4 0 (hm4.trans hm0.symm)) (by decide)
      · exact absurd hm4 (hfpf 4)
      · have hm5 : M 5 = 4 := by rw [← hm4, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · exact absurd (hinj 1 0 (hm1.trans hm0.symm)) (by decide)
    · have hm4 : M 4 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 2) with hm2 | hm2 | hm2 | hm2 | hm2 | hm2
      · exact absurd (hinj 2 3 (hm2.trans hm3.symm)) (by decide)
      · exact absurd (hinj 2 4 (hm2.trans hm4.symm)) (by decide)
      · exact absurd hm2 (hfpf 2)
      · exact absurd (hinj 2 0 (hm2.trans hm0.symm)) (by decide)
      · exact absurd (hinj 2 1 (hm2.trans hm1.symm)) (by decide)
      · have hm5 : M 5 = 2 := by rw [← hm2, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · have hm5 : M 5 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 2) with hm2 | hm2 | hm2 | hm2 | hm2 | hm2
      · exact absurd (hinj 2 3 (hm2.trans hm3.symm)) (by decide)
      · exact absurd (hinj 2 5 (hm2.trans hm5.symm)) (by decide)
      · exact absurd hm2 (hfpf 2)
      · exact absurd (hinj 2 0 (hm2.trans hm0.symm)) (by decide)
      · have hm4 : M 4 = 2 := by rw [← hm2, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
      · exact absurd (hinj 2 1 (hm2.trans hm1.symm)) (by decide)
  · have hm4 : M 4 = 0 := by rw [← hm0, hinvol]
    rcases fin6_cases (M 1) with hm1 | hm1 | hm1 | hm1 | hm1 | hm1
    · exact absurd (hinj 1 4 (hm1.trans hm4.symm)) (by decide)
    · exact absurd hm1 (hfpf 1)
    · have hm2 : M 2 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 3) with hm3 | hm3 | hm3 | hm3 | hm3 | hm3
      · exact absurd (hinj 3 4 (hm3.trans hm4.symm)) (by decide)
      · exact absurd (hinj 3 2 (hm3.trans hm2.symm)) (by decide)
      · exact absurd (hinj 3 1 (hm3.trans hm1.symm)) (by decide)
      · exact absurd hm3 (hfpf 3)
      · exact absurd (hinj 3 0 (hm3.trans hm0.symm)) (by decide)
      · have hm5 : M 5 = 3 := by rw [← hm3, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · have hm3 : M 3 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 2) with hm2 | hm2 | hm2 | hm2 | hm2 | hm2
      · exact absurd (hinj 2 4 (hm2.trans hm4.symm)) (by decide)
      · exact absurd (hinj 2 3 (hm2.trans hm3.symm)) (by decide)
      · exact absurd hm2 (hfpf 2)
      · exact absurd (hinj 2 1 (hm2.trans hm1.symm)) (by decide)
      · exact absurd (hinj 2 0 (hm2.trans hm0.symm)) (by decide)
      · have hm5 : M 5 = 2 := by rw [← hm2, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
    · exact absurd (hinj 1 0 (hm1.trans hm0.symm)) (by decide)
    · have hm5 : M 5 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 2) with hm2 | hm2 | hm2 | hm2 | hm2 | hm2
      · exact absurd (hinj 2 4 (hm2.trans hm4.symm)) (by decide)
      · exact absurd (hinj 2 5 (hm2.trans hm5.symm)) (by decide)
      · exact absurd hm2 (hfpf 2)
      · have hm3 : M 3 = 2 := by rw [← hm2, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
      · exact absurd (hinj 2 0 (hm2.trans hm0.symm)) (by decide)
      · exact absurd (hinj 2 1 (hm2.trans hm1.symm)) (by decide)
  · have hm5 : M 5 = 0 := by rw [← hm0, hinvol]
    rcases fin6_cases (M 1) with hm1 | hm1 | hm1 | hm1 | hm1 | hm1
    · exact absurd (hinj 1 5 (hm1.trans hm5.symm)) (by decide)
    · exact absurd hm1 (hfpf 1)
    · have hm2 : M 2 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 3) with hm3 | hm3 | hm3 | hm3 | hm3 | hm3
      · exact absurd (hinj 3 5 (hm3.trans hm5.symm)) (by decide)
      · exact absurd (hinj 3 2 (hm3.trans hm2.symm)) (by decide)
      · exact absurd (hinj 3 1 (hm3.trans hm1.symm)) (by decide)
      · exact absurd hm3 (hfpf 3)
      · have hm4 : M 4 = 3 := by rw [← hm3, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
      · exact absurd (hinj 3 0 (hm3.trans hm0.symm)) (by decide)
    · have hm3 : M 3 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 2) with hm2 | hm2 | hm2 | hm2 | hm2 | hm2
      · exact absurd (hinj 2 5 (hm2.trans hm5.symm)) (by decide)
      · exact absurd (hinj 2 3 (hm2.trans hm3.symm)) (by decide)
      · exact absurd hm2 (hfpf 2)
      · exact absurd (hinj 2 1 (hm2.trans hm1.symm)) (by decide)
      · have hm4 : M 4 = 2 := by rw [← hm2, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
      · exact absurd (hinj 2 0 (hm2.trans hm0.symm)) (by decide)
    · have hm4 : M 4 = 1 := by rw [← hm1, hinvol]
      rcases fin6_cases (M 2) with hm2 | hm2 | hm2 | hm2 | hm2 | hm2
      · exact absurd (hinj 2 5 (hm2.trans hm5.symm)) (by decide)
      · exact absurd (hinj 2 4 (hm2.trans hm4.symm)) (by decide)
      · exact absurd hm2 (hfpf 2)
      · have hm3 : M 3 = 2 := by rw [← hm2, hinvol]
        exact ⟨_, by dsimp [fpfInvol6List]; repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem),
          h_eq _ _ _ _ _ _ hm0 hm1 hm2 hm3 hm4 hm5⟩
      · exact absurd (hinj 2 1 (hm2.trans hm1.symm)) (by decide)
      · exact absurd (hinj 2 0 (hm2.trans hm0.symm)) (by decide)
    · exact absurd (hinj 1 0 (hm1.trans hm0.symm)) (by decide)

theorem braid_six_port_parity_general (M : Fin 6 → Fin 6)
    (hinvol : ∀ x, M (M x) = x) (hfpf : ∀ x, M x ≠ x)
    (pa pb pc : Bool)
    (hpa : pa = false → M 0 = 1)
    (hpb : pb = false → M 2 = 3)
    (hpc : pc = false → M 4 = 5)
    (hnc : pa = true → pb = true → pc = true → isNonCrossingGeom6 M = true) :
    let τ := applyParitySwaps6 pa pb pc
    let M' := comp6 τ (comp6 M τ)
    orbitCount (comp6 M ivert6) % 4 = orbitCount (comp6 M' ivert6) % 4 := by
  rcases fpfInvol6List_complete M hinvol hfpf with ⟨M0, hM0_mem, hM0_eq⟩
  have heq_fn : M = M0 := funext hM0_eq
  rw [heq_fn] at hpa hpb hpc hnc ⊢
  have hall := braid_six_port_parity_general_aux
  have hstep : ∀ (p : (Fin 6 → Fin 6) → Bool) (xs : List (Fin 6 → Fin 6)),
      xs.all p = true → ∀ x ∈ xs, p x = true := by
    intro p xs h x hx
    induction xs with
    | nil => cases hx
    | cons hd tl ih =>
      simp only [List.all_cons, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | htl
      · exact h.1
      · exact ih h.2 htl
  have hM0 := hstep _ fpfInvol6List hall M0 hM0_mem
  have hbool : ∀ (q : Bool → Bool) (b : Bool), ([false, true].all q = true) → q b = true := by
    intro q b hq
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hq
    cases b with | false => exact hq.1 | true => exact hq.2
  have h1 := hbool _ pa hM0
  have h2 := hbool _ pb h1
  have h3 := hbool _ pc h2
  have b1 : ((1 : Fin 6) != 1) = false := rfl
  have b3 : ((3 : Fin 6) != 3) = false := rfl
  have b5 : ((5 : Fin 6) != 5) = false := rfl
  cases pa <;> cases pb <;> cases pc
  · simp only [(hpa rfl), (hpb rfl), (hpc rfl), b1, b3, b5, Bool.not_false, Bool.true_and,
      Bool.or_self, Bool.false_eq_true, ↓reduceIte, Bool.false_and] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)
  · simp only [(hpa rfl), (hpb rfl), b1, b3, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)
  · simp only [(hpa rfl), (hpc rfl), b1, b5, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.or_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)
  · simp only [(hpa rfl), b1, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)
  · simp only [(hpb rfl), (hpc rfl), b3, b5, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)
  · simp only [(hpb rfl), b3, Bool.not_false, Bool.not_true,
      Bool.false_and, Bool.or_false, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)
  · simp only [(hpc rfl), b5, Bool.not_false, Bool.not_true, Bool.true_and,
      Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)
  · simp only [(hnc rfl rfl rfl), Bool.not_true, Bool.false_and, Bool.or_self,
      Bool.false_eq_true, ↓reduceIte, Bool.and_false] at h3
    exact beq_iff_eq.mp (of_decide_eq_true h3)

theorem fpf_alt_ne {M : Nat} (L V : Fin M → Fin M)
    (hL : ∀ x, L (L x) = x) (hLf : ∀ x, L x ≠ x)
    (hV : ∀ x, V (V x) = x) (hVf : ∀ x, V x ≠ x) :
    ∀ r x, iterFun (fun z => L (V z)) r (L x) ≠ x := by
  intro r
  induction r using Nat.strongRecOn with
  | ind r ih =>
    intro x
    match r with
    | 0 => exact hLf x
    | 1 =>
      intro h
      have h1 : V (L x) = L x := by
        have := congrArg L h
        simpa [iterFun, hL] using this
      exact hVf (L x) h1
    | r + 2 =>
      intro h
      have hstep : iterFun (fun z => L (V z)) (r + 2) (L x) =
          L (V (iterFun (fun z => L (V z)) (r + 1) (L x))) := rfl
      rw [hstep] at h
      have h2 : iterFun (fun z => L (V z)) (r + 1) (L x) = V (L x) := by
        have h' := congrArg (fun z => V (L z)) h
        simpa [hL, hV] using h'
      rw [iterFun_succ_inner] at h2
      exact ih r (by omega) (V (L x)) h2


/-! ### Part 3B: Box walks and exterior Jordan non-crossing -/

def portEven (i : Fin 6) : Int × Int :=
  match i.val with
  | 0 => (0, 0)
  | 2 => (0, 4)
  | 4 => (4, 8)
  | 1 => (8, 8)
  | 3 => (8, 4)
  | _ => (8, 0)

def hubEven (i : Fin 6) : Int × Int :=
  match i.val with
  | 0 => (2, 2)
  | 2 => (2, 4)
  | 4 => (4, 6)
  | 1 => (6, 6)
  | 3 => (6, 4)
  | _ => (6, 2)

def stepsDirCount (dx dy : Int) (dir : GridDir) (x y : Int) : Nat → List GridStep
  | 0 => []
  | k + 1 => ⟨x, y, dir⟩ :: stepsDirCount dx dy dir (x + dx) (y + dy) k

def stepsHoriz (x1 x2 y : Int) : List GridStep :=
  if x1 ≤ x2 then
    stepsDirCount 2 0 .east x1 y ((x2 - x1).toNat / 2)
  else
    stepsDirCount (-2) 0 .west x1 y ((x1 - x2).toNat / 2)

def stepsVert (x y1 y2 : Int) : List GridStep :=
  if y1 ≤ y2 then
    stepsDirCount 0 2 .north x y1 ((y2 - y1).toNat / 2)
  else
    stepsDirCount 0 (-2) .south x y1 ((y1 - y2).toNat / 2)

def boxWalkEven0 (p q : Fin 6) : List GridStep :=
  let (px, py) := portEven p
  let (hx1, hy1) := hubEven p
  let (hx2, hy2) := hubEven q
  let (qx, qy) := portEven q
  stepsHoriz px hx1 py ++ stepsVert hx1 py hy1 ++
  stepsHoriz hx1 hx2 hy1 ++ stepsVert hx2 hy1 hy2 ++
  stepsVert hx2 hy2 qy ++ stepsHoriz hx2 qx qy

def shiftStep (dx dy : Int) (s : GridStep) : GridStep :=
  ⟨s.x + dx, s.y + dy, s.dir⟩

def shiftWalk (dx dy : Int) (L : List GridStep) : List GridStep :=
  L.map (shiftStep dx dy)

def boxWalkEven (t0 k : Nat) (p q : Fin 6) : List GridStep :=
  shiftWalk (4 * (t0 : Int)) (4 * (k : Int)) (boxWalkEven0 p q)

def boxWalkOdd (t0 k : Nat) (p q : Fin 6) : List GridStep :=
  shiftWalk (4 * (t0 : Int) + 1) (4 * (k : Int) + 1) (boxWalkEven0 p q)

theorem boxWalkEven0_crosses_odd_aux :
    (List.finRange 6).all (fun a =>
      (List.finRange 6).all (fun b =>
        (List.finRange 6).all (fun c =>
          (List.finRange 6).all (fun d =>
            if !chordsCrossGeom6 a b c d then true
            else crossingsParity (boxWalkEven0 a b) (shiftWalk 1 1 (boxWalkEven0 c d)))))) = true := by
  decide

def isWalkChainBool : List GridStep → Bool
  | [] => true
  | [_] => true
  | s1 :: s2 :: rest => decide (s1.dst = s2.src) && isWalkChainBool (s2 :: rest)

theorem boxWalkEven0_valid_aux :
    (List.finRange 6).all (fun a =>
      (List.finRange 6).all (fun b =>
        let L := boxWalkEven0 a b
        !L.isEmpty &&
        decide (L.head!.src = portEven a) &&
        decide (L.getLast!.dst = portEven b) &&
        isWalkChainBool L &&
        L.all (fun s =>
          decide (s.x % 2 = 0) && decide (s.y % 2 = 0) &&
          decide (1 ≤ s.mid.1) && decide (s.mid.1 ≤ 7) &&
          decide (0 ≤ s.mid.2) && decide (s.mid.2 ≤ 8) &&
          (if s.mid.2 == 8 then decide (5 ≤ s.mid.1) else true)))) = true := by
  decide


/-! ### Part 3C: Exterior walk, non-crossing proof, and WordEquiv invariance -/

theorem shiftStep_crosses (dx dy : Int) (s1 s2 : GridStep) :
    (shiftStep dx dy s1).crosses (shiftStep dx dy s2) = s1.crosses s2 := by
  cases s1 with | mk x1 y1 d1 =>
  cases s2 with | mk x2 y2 d2 =>
  cases d1 <;> cases d2 <;>
    simp [shiftStep, GridStep.crosses, GridStep.isHoriz, GridStep.mid, Prod.mk.injEq] <;>
    (congr 1 <;> exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩)

theorem shiftWalk_crossingsParity (dx dy : Int) (L1 L2 : List GridStep) :
    crossingsParity (shiftWalk dx dy L1) (shiftWalk dx dy L2) = crossingsParity L1 L2 := by
  dsimp [crossingsParity, shiftWalk]
  induction L2 with
  | nil => rfl
  | cons s2 L2 ih =>
    rw [List.map_cons, parityCount_cons, parityCount_cons]
    have h1 : parityCount (fun s1 => s1.crosses (shiftStep dx dy s2)) (L1.map (shiftStep dx dy)) =
        parityCount (fun s1 => s1.crosses s2) L1 := by
      clear ih
      induction L1 with
      | nil => rfl
      | cons s1 L1 ih1 =>
        rw [List.map_cons, parityCount_cons, parityCount_cons, shiftStep_crosses, ih1]
    rw [h1, ih]

theorem crossingsParity_false_of_disjoint (L1 L2 : List GridStep)
    (h : ∀ s1 ∈ L1, ∀ s2 ∈ L2, s1.crosses s2 = false) :
    crossingsParity L1 L2 = false := by
  dsimp [crossingsParity]
  induction L2 with
  | nil => rfl
  | cons s2 L2 ih =>
    rw [parityCount_cons]
    have h1 : parityCount (fun s1 => s1.crosses s2) L1 = false := by
      have hc : parityCount (fun s1 => s1.crosses s2) L1 = parityCount (fun _ => false) L1 :=
        parityCount_congr_mem _ _ L1 (fun s1 hs1 => h s1 hs1 s2 List.mem_cons_self)
      rw [hc, parityCount_false]
    rw [h1, Bool.false_xor]
    exact ih (fun s1 hs1 s hs => h s1 hs1 s (List.mem_cons_of_mem _ hs))

theorem crossingsParity_append_left (A B L2 : List GridStep) :
    crossingsParity (A ++ B) L2 = xor (crossingsParity A L2) (crossingsParity B L2) := by
  dsimp [crossingsParity]
  have h1 : ∀ s2, parityCount (fun s1 => s1.crosses s2) (A ++ B) =
      xor (parityCount (fun s1 => s1.crosses s2) A) (parityCount (fun s1 => s1.crosses s2) B) := by
    intro s2
    induction A with
    | nil => simp [parityCount]
    | cons a A ih => rw [List.cons_append, parityCount_cons, parityCount_cons, ih, Bool.xor_assoc]
  rw [parityCount_congr_mem _ (fun s2 => xor (parityCount (fun s1 => s1.crosses s2) A)
      (parityCount (fun s1 => s1.crosses s2) B)) L2 (fun s2 _ => h1 s2)]
  exact parityCount_xor _ _ L2

theorem crossingsParity_append_right (L1 A B : List GridStep) :
    crossingsParity L1 (A ++ B) = xor (crossingsParity L1 A) (crossingsParity L1 B) := by
  dsimp [crossingsParity]
  induction A with
  | nil => simp [parityCount]
  | cons a A ih => rw [List.cons_append, parityCount_cons, parityCount_cons, ih, Bool.xor_assoc]

theorem isWalkChain_append (A B : List GridStep)
    (hA : isWalkChain A) (hB : isWalkChain B)
    (hlink : A ≠ [] → B ≠ [] → A.getLast!.dst = B.head!.src) :
    isWalkChain (A ++ B) := by
  induction A with
  | nil => exact hB
  | cons a A ih =>
    cases A with
    | nil =>
      cases B with
      | nil => exact trivial
      | cons b B =>
        exact ⟨hlink (by simp) (by simp), hB⟩
    | cons a2 A =>
      have h1 : a.dst = a2.src := hA.1
      have h2 : isWalkChain (a2 :: A) := hA.2
      exact ⟨h1, ih h2 (fun _ hBne => hlink (by simp) hBne)⟩

theorem isWalkChain_of_bool : ∀ L : List GridStep, isWalkChainBool L = true → isWalkChain L
  | [], _ => trivial
  | [_], _ => trivial
  | s1 :: s2 :: rest, h => by
    simp only [isWalkChainBool, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, isWalkChain_of_bool (s2 :: rest) h.2⟩

theorem stepsDirCount_chain (dx dy : Int) (dir : GridDir)
    (hstep : ∀ x y, (GridStep.mk x y dir).dst = (x + dx, y + dy)) :
    ∀ k x y, isWalkChain (stepsDirCount dx dy dir x y k)
  | 0, _, _ => trivial
  | 1, _, _ => trivial
  | k + 2, x, y => by
    dsimp [stepsDirCount]
    refine ⟨?_, stepsDirCount_chain dx dy dir hstep (k + 1) (x + dx) (y + dy)⟩
    exact hstep x y

theorem stepsDirCount_head {dx dy : Int} {dir : GridDir} {x y : Int} {k : Nat} (hk : 0 < k) :
    (stepsDirCount dx dy dir x y k).head!.src = (x, y) := by
  cases k with
  | zero => omega
  | succ k => rfl

theorem stepsDirCount_last (dx dy : Int) (dir : GridDir)
    (hstep : ∀ x y, (GridStep.mk x y dir).dst = (x + dx, y + dy)) :
    ∀ k x y, 0 < k → (stepsDirCount dx dy dir x y k).getLast!.dst = (x + k * dx, y + k * dy)
  | 0, _, _, hk => by omega
  | 1, x, y, _ => by
    change ({ x := x, y := y, dir := dir } : GridStep).dst = _
    rw [hstep]; simp
  | k + 2, x, y, _ => by
    have ih := stepsDirCount_last dx dy dir hstep (k + 1) (x + dx) (y + dy) (by omega)
    have hne : stepsDirCount dx dy dir (x + dx) (y + dy) (k + 1) ≠ [] := by
      cases k <;> simp [stepsDirCount]
    change (⟨x, y, dir⟩ :: stepsDirCount dx dy dir (x + dx) (y + dy) (k + 1)).getLast!.dst = _
    cases hL : stepsDirCount dx dy dir (x + dx) (y + dy) (k + 1) with
    | nil => exact absurd hL hne
    | cons s rest =>
      rw [hL] at ih; change (s :: rest).getLast!.dst = _; rw [ih]
      refine Prod.ext ?_ ?_
      · have h1 : ((k : Int) + 2) = ((k : Int) + 1) + 1 := by omega
        have h2 : (((k : Int) + 1) + 1) * dx = ((k : Int) + 1) * dx + dx := by
          rw [Int.add_mul, Int.one_mul]
        dsimp; push_cast; rw [h1, h2]; omega
      · have h1 : ((k : Int) + 2) = ((k : Int) + 1) + 1 := by omega
        have h2 : (((k : Int) + 1) + 1) * dy = ((k : Int) + 1) * dy + dy := by
          rw [Int.add_mul, Int.one_mul]
        dsimp; push_cast; rw [h1, h2]; omega

theorem stepsHoriz_chain (x1 x2 y : Int) : isWalkChain (stepsHoriz x1 x2 y) := by
  dsimp [stepsHoriz]
  split
  · exact stepsDirCount_chain 2 0 .east (fun _ _ => by simp [GridStep.dst]; try omega) _ _ _
  · exact stepsDirCount_chain (-2) 0 .west (fun _ _ => by simp [GridStep.dst]; try omega) _ _ _

theorem stepsVert_chain (x y1 y2 : Int) : isWalkChain (stepsVert x y1 y2) := by
  dsimp [stepsVert]
  split
  · exact stepsDirCount_chain 0 2 .north (fun _ _ => by simp [GridStep.dst]; try omega) _ _ _
  · exact stepsDirCount_chain 0 (-2) .south (fun _ _ => by simp [GridStep.dst]; omega) _ _ _

def portIdxAux {M : Nat} (P : Fin 6 → Fin M) (x : Fin M) : Nat → Fin 6
  | 0 => 0
  | i + 1 =>
    if h : i < 6 then
      if P ⟨i, h⟩ = x then ⟨i, h⟩ else portIdxAux P x i
    else portIdxAux P x i

def portIdx {M : Nat} (P : Fin 6 → Fin M) (x : Fin M) : Fin 6 :=
  portIdxAux P x 6

theorem portIdx_port {M : Nat} (P : Fin 6 → Fin M) (hP : ∀ i j, P i = P j → i = j)
    (i : Fin 6) : portIdx P (P i) = i := by
  dsimp [portIdx]
  have haux : ∀ k, i.val < k → portIdxAux P (P i) k = i := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      dsimp [portIdxAux]
      by_cases hk6 : k < 6
      · simp only [hk6, ↓reduceDIte]
        by_cases heq : P ⟨k, hk6⟩ = P i
        · simp only [heq, ↓reduceIte]; exact hP _ _ heq
        · simp only [heq, ↓reduceIte]
          apply ih
          have : k ≠ i.val := fun h => heq (congrArg P (Fin.ext h))
          omega
      · simp only [hk6, ↓reduceDIte]; exact ih (by omega)
  exact haux 6 i.isLt

theorem portIdx_spec {M : Nat} (P : Fin 6 → Fin M) (x : Fin M)
    (hx : decide (∃ i : Fin 6, P i = x) = true) :
    P (portIdx P x) = x := by
  rw [decide_eq_true_eq] at hx
  rcases hx with ⟨i, rfl⟩
  dsimp [portIdx]
  have haux : ∀ k, i.val < k → P (portIdxAux P (P i) k) = P i := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      dsimp [portIdxAux]
      by_cases hk6 : k < 6
      · simp only [hk6, ↓reduceDIte]
        by_cases heq : P ⟨k, hk6⟩ = P i
        · simp only [heq, ↓reduceIte]
        · simp only [heq, ↓reduceIte]
          apply ih
          have : k ≠ i.val := fun h => heq (congrArg P (Fin.ext h))
          omega
      · simp only [hk6, ↓reduceDIte]; exact ih (by omega)
  exact haux 6 i.isLt

theorem orbitCountOn_port_eq {M : Nat} (F FInv : Fin M → Fin M)
    (hF1 : ∀ x, FInv (F x) = x) (P : Fin 6 → Fin M)
    (hP : ∀ i j, P i = P j → i = j)
    (Q : Fin 6 → Fin 6) (QInv : Fin 6 → Fin 6)
    (hQ1 : ∀ i, QInv (Q i) = i)
    (hFQ : ∀ i : Fin 6, F (P i) = P (Q i)) :
    orbitCountOn F (fun x => decide (∃ i : Fin 6, P i = x)) = orbitCount Q := by
  let S : Fin M → Bool := fun x => decide (∃ i : Fin 6, P i = x)
  have hiter : ∀ k (i : Fin 6), iterFun F k (P i) = P (iterFun Q k i) := by
    intro k
    induction k with
    | zero => intro i; rfl
    | succ k ih => intro i; simp only [iterFun]; rw [ih, hFQ]
  -- For each i with isMinInOrbit Q i = true, find the unique element in its Q-orbit minimizing (P j).val
  let orbitPts (i : Fin 6) : List (Fin 6) := (List.range 6).map (fun k => iterFun Q k i)
  have horb_mem : ∀ i j, (∃ k, iterFun Q k i = j) → j ∈ orbitPts i := by
    intro i j ⟨k, hk⟩
    rcases exists_period_of_bij Q QInv hQ1 i with ⟨p, hp, hp6, hper⟩
    have hk' := iterFun_mod_period Q i p hp hper k
    rw [hk] at hk'
    refine List.mem_map.mpr ⟨k % p, List.mem_range.mpr (Nat.lt_of_lt_of_le (Nat.mod_lt k hp) hp6), hk'.symm⟩
  -- Define F-min rep for i : Fin 6
  let minValF (i : Fin 6) : Nat :=
    (orbitPts i).foldl (fun acc j => Nat.min acc (P j).val) (P i).val
  -- Actually, even simpler: prove orbitCountOn F S = orbitCount (fun i => portIdx P (F (P i)))
  -- via bijection between filtered lists!
  let L1 := (List.finRange M).filter (fun x => S x && isMinInOrbit F x)
  let L2 := (List.finRange 6).filter (fun i => isMinInOrbit Q i)
  have hnd1 : L1.Nodup := nodup_filter _ (List.nodup_finRange M)
  have hnd2 : L2.Nodup := nodup_filter _ (List.nodup_finRange 6)
  -- Map x ∈ L1 to the Q-min element in the Q-orbit of portIdx P x
  let minQInOrbit (i : Fin 6) : Fin 6 :=
    (orbitPts i).foldl (fun acc j => if j.val < acc.val then j else acc) i
  have hminQ_in : ∀ i, ∃ k, iterFun Q k i = minQInOrbit i := by
    intro i
    have hfold : ∀ (xs : List (Fin 6)) (acc : Fin 6),
        (∀ z ∈ xs, ∃ k, iterFun Q k i = z) → (∃ k, iterFun Q k i = acc) →
        ∃ k, iterFun Q k i = xs.foldl (fun a j => if j.val < a.val then j else a) acc := by
      intro xs acc hxs hacc
      induction xs generalizing acc with
      | nil => exact hacc
      | cons x xs ih =>
        dsimp [List.foldl]
        apply ih _ (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
        split
        · exact hxs x List.mem_cons_self
        · exact hacc
    exact hfold (orbitPts i) i (fun z hz => by
      rcases List.mem_map.mp hz with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩) ⟨0, rfl⟩
  have hminQ_le : ∀ i j, j ∈ orbitPts i → (minQInOrbit i).val ≤ j.val := by
    intro i j hj
    have hfold : ∀ (xs : List (Fin 6)) (acc : Fin 6),
        (∀ z ∈ xs, z ∈ orbitPts i) → j ∈ xs →
        (xs.foldl (fun a w => if w.val < a.val then w else a) acc).val ≤ j.val := by
      intro xs acc hxs hjm
      have hmono : ∀ (ys : List (Fin 6)) (a : Fin 6),
          (ys.foldl (fun u w => if w.val < u.val then w else u) a).val ≤ a.val := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.le_refl _
        | cons y ys ihy =>
          intro a; dsimp [List.foldl]
          by_cases hlt : y.val < a.val
          · have := ihy y; simp only [hlt, ↓reduceIte] at this ⊢; omega
          · have := ihy a; simp only [hlt, ↓reduceIte] at this ⊢; exact this
      induction xs generalizing acc with
      | nil => cases hjm
      | cons x xs ih =>
        dsimp [List.foldl]
        rcases List.mem_cons.mp hjm with rfl | hjm'
        · by_cases hlt : j.val < acc.val
          · have hm := hmono xs j; simp only [hlt, ↓reduceIte] at hm ⊢; exact hm
          · have hm := hmono xs acc; simp only [hlt, ↓reduceIte] at hm ⊢; omega
        · exact ih _ (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) hjm'
    exact hfold (orbitPts i) i (fun _ h => h) hj
  have hminQ_isMin : ∀ i, isMinInOrbit Q (minQInOrbit i) = true := by
    intro i
    rw [isMinInOrbit_iff_all Q QInv hQ1]
    intro k
    have hk_orb : ∃ k0, iterFun Q k0 i = iterFun Q k (minQInOrbit i) := by
      rcases hminQ_in i with ⟨k0, hk0⟩
      rw [← hk0]
      exact ⟨k + k0, iterFun_add_eq Q k k0 i⟩
    exact hminQ_le i _ (horb_mem i _ hk_orb)
  -- Similarly, minFInOrbit i : Fin 6
  let minFInOrbit (i : Fin 6) : Fin 6 :=
    (orbitPts i).foldl (fun acc j => if (P j).val < (P acc).val then j else acc) i
  have hminF_in : ∀ i, ∃ k, iterFun Q k i = minFInOrbit i := by
    intro i
    have hfold : ∀ (xs : List (Fin 6)) (acc : Fin 6),
        (∀ z ∈ xs, ∃ k, iterFun Q k i = z) → (∃ k, iterFun Q k i = acc) →
        ∃ k, iterFun Q k i = xs.foldl (fun a j => if (P j).val < (P a).val then j else a) acc := by
      intro xs acc hxs hacc
      induction xs generalizing acc with
      | nil => exact hacc
      | cons x xs ih =>
        dsimp [List.foldl]
        apply ih _ (fun z hz => hxs z (List.mem_cons_of_mem _ hz))
        split
        · exact hxs x List.mem_cons_self
        · exact hacc
    exact hfold (orbitPts i) i (fun z hz => by
      rcases List.mem_map.mp hz with ⟨k, _, rfl⟩; exact ⟨k, rfl⟩) ⟨0, rfl⟩
  have hminF_le : ∀ i j, j ∈ orbitPts i → (P (minFInOrbit i)).val ≤ (P j).val := by
    intro i j hj
    have hfold : ∀ (xs : List (Fin 6)) (acc : Fin 6),
        j ∈ xs →
        (P (xs.foldl (fun a w => if (P w).val < (P a).val then w else a) acc)).val ≤ (P j).val := by
      intro xs acc hjm
      have hmono : ∀ (ys : List (Fin 6)) (a : Fin 6),
          (P (ys.foldl (fun u w => if (P w).val < (P u).val then w else u) a)).val ≤ (P a).val := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.le_refl _
        | cons y ys ihy =>
          intro a; dsimp [List.foldl]
          by_cases hlt : (P y).val < (P a).val
          · have := ihy y; simp only [hlt, ↓reduceIte] at this ⊢; omega
          · have := ihy a; simp only [hlt, ↓reduceIte] at this ⊢; exact this
      induction xs generalizing acc with
      | nil => cases hjm
      | cons x xs ih =>
        dsimp [List.foldl]
        rcases List.mem_cons.mp hjm with rfl | hjm'
        · by_cases hlt : (P j).val < (P acc).val
          · have hm := hmono xs j; simp only [hlt, ↓reduceIte] at hm ⊢; exact hm
          · have hm := hmono xs acc; simp only [hlt, ↓reduceIte] at hm ⊢; omega
        · exact ih _ hjm'
    exact hfold (orbitPts i) i hj
  have hminF_isMin : ∀ i, isMinInOrbit F (P (minFInOrbit i)) = true := by
    intro i
    rw [isMinInOrbit_iff_all F FInv hF1]
    intro k
    rw [hiter]
    apply hminF_le i
    apply horb_mem
    rcases hminF_in i with ⟨k0, hk0⟩
    rw [← hk0]
    exact ⟨k + k0, iterFun_add_eq Q k k0 i⟩
  -- Now prove L1.map (fun x => minQInOrbit (portIdx P x)) has same length as L2!
  have hbij : L1.length = L2.length := by
    have hmap_sub : ∀ x ∈ L1, minQInOrbit (portIdx P x) ∈ L2 := by
      intro x hx
      rw [List.mem_filter, Bool.and_eq_true] at hx
      rw [List.mem_filter]
      exact ⟨List.mem_finRange _, hminQ_isMin _⟩
    have hmap_inj : ∀ x ∈ L1, ∀ y ∈ L1,
        minQInOrbit (portIdx P x) = minQInOrbit (portIdx P y) → x = y := by
      intro x hx y hy heq
      rw [List.mem_filter, Bool.and_eq_true] at hx hy
      have hPx : P (portIdx P x) = x := portIdx_spec P x hx.2.1
      have hPy : P (portIdx P y) = y := portIdx_spec P y hy.2.1
      rcases hminQ_in (portIdx P x) with ⟨kx, hkx⟩
      rcases hminQ_in (portIdx P y) with ⟨ky, hky⟩
      have horb_xy : ∃ k, iterFun Q k (portIdx P x) = portIdx P y := by
        rcases exists_period_of_bij Q QInv hQ1 (portIdx P y) with ⟨p, hp, _, hper⟩
        -- Since iterFun Q kx (portIdx P x) = iterFun Q ky (portIdx P y),
        -- iterFun Q (kx + p - ky % p) ...
        have hstep : iterFun Q kx (portIdx P x) = iterFun Q ky (portIdx P y) := by
          rw [hkx, hky, heq]
        have hky_lt : ky % p < p := Nat.mod_lt ky hp
        have hmod : iterFun Q (ky % p) (portIdx P y) = iterFun Q ky (portIdx P y) :=
          (iterFun_mod_period Q (portIdx P y) p hp hper ky).symm
        rw [← hmod] at hstep
        refine ⟨(p - ky % p) + kx, ?_⟩
        rw [iterFun_add_eq, hstep, ← iterFun_add_eq]
        have : p - ky % p + ky % p = p := by omega
        rw [this, hper]
      rcases horb_xy with ⟨k, hk⟩
      have hx_le_y : x.val ≤ y.val := by
        have hm := (isMinInOrbit_iff_all F FInv hF1 x).mp hx.2.2 k
        rw [← hPx, hiter, hk, hPy] at hm; rw [hPx] at hm
        exact hm
      have horb_yx : ∃ k', iterFun Q k' (portIdx P y) = portIdx P x := by
        rcases exists_period_of_bij Q QInv hQ1 (portIdx P x) with ⟨p, hp, _, hper⟩
        have hstep : iterFun Q ky (portIdx P y) = iterFun Q kx (portIdx P x) := by
          rw [hkx, hky, heq]
        have hkx_lt : kx % p < p := Nat.mod_lt kx hp
        have hmod : iterFun Q (kx % p) (portIdx P x) = iterFun Q kx (portIdx P x) :=
          (iterFun_mod_period Q (portIdx P x) p hp hper kx).symm
        rw [← hmod] at hstep
        refine ⟨(p - kx % p) + ky, ?_⟩
        rw [iterFun_add_eq, hstep, ← iterFun_add_eq]
        have : p - kx % p + kx % p = p := by omega
        rw [this, hper]
      rcases horb_yx with ⟨k', hk'⟩
      have hy_le_x : y.val ≤ x.val := by
        have hm := (isMinInOrbit_iff_all F FInv hF1 y).mp hy.2.2 k'
        rw [← hPy, hiter, hk', hPx] at hm; rw [hPy] at hm
        exact hm
      exact Fin.ext (Nat.le_antisymm hx_le_y hy_le_x)
    have hmap_surj : ∀ i ∈ L2, ∃ x ∈ L1, minQInOrbit (portIdx P x) = i := by
      intro i hi
      rw [List.mem_filter] at hi
      let j := minFInOrbit i
      refine ⟨P j, ?_, ?_⟩
      · rw [List.mem_filter, Bool.and_eq_true]
        refine ⟨List.mem_finRange _, ⟨decide_eq_true_eq.mpr ⟨j, rfl⟩, hminF_isMin i⟩⟩
      · rw [portIdx_port P hP]
        rcases hminF_in i with ⟨kf, hkf⟩
        rcases hminQ_in j with ⟨kj, hkj⟩
        have hj_orb : ∃ k, iterFun Q k i = minQInOrbit j := by
          rw [← hkj]; change ∃ k, iterFun Q k i = iterFun Q kj (minFInOrbit i); rw [← hkf]; exact ⟨kj + kf, iterFun_add_eq Q kj kf i⟩
        have hle1 : (minQInOrbit j).val ≤ i.val := by
          have := (isMinInOrbit_iff_all Q QInv hQ1 i).mp hi.2
          rcases hj_orb with ⟨k, hk⟩
          have := this k; rw [hk] at this
          -- wait: we want (minQInOrbit j).val ≤ i.val
          exact hminQ_le j i (horb_mem j i (by
            rcases exists_period_of_bij Q QInv hQ1 i with ⟨p, hp, _, hper⟩
            have hmod := iterFun_mod_period Q i p hp hper kf
            rw [hkf] at hmod
            refine ⟨(p - kf % p), ?_⟩
            change iterFun Q (p - kf % p) (minFInOrbit i) = i
            rw [hmod, ← iterFun_add_eq]
            have hlt := Nat.mod_lt kf hp
            have : p - kf % p + kf % p = p := by omega
            rw [this, hper]))
        have hle2 : i.val ≤ (minQInOrbit j).val := by
          rcases hj_orb with ⟨k, hk⟩
          rw [← hk]
          exact (isMinInOrbit_iff_all Q QInv hQ1 i).mp hi.2 k
        exact Fin.ext (Nat.le_antisymm hle1 hle2)
    -- Apply nodup_length_eq_of_iff or List.Nodup.length_le_length
    have hnd_map : (L1.map (fun x => minQInOrbit (portIdx P x))).Nodup := by
      exact nodup_map_on _ hnd1 hmap_inj
    have hle12 : L1.length ≤ L2.length := by
      rw [← List.length_map (f := fun x => minQInOrbit (portIdx P x)) (as := L1)]
      exact nodup_length_le_of_subset hnd_map (fun z hz => by
        rcases List.mem_map.mp hz with ⟨x, hx, rfl⟩; exact hmap_sub x hx)
    -- Reverse map: i ∈ L2 ↦ P (minFInOrbit i) ∈ L1
    have hmap2_inj : ∀ i ∈ L2, ∀ j ∈ L2, P (minFInOrbit i) = P (minFInOrbit j) → i = j := by
      intro i hi j hj heq
      have heq_f : minFInOrbit i = minFInOrbit j := hP _ _ heq
      rcases hminF_in i with ⟨ki, hki⟩
      rcases hminF_in j with ⟨kj, hkj⟩
      rw [List.mem_filter] at hi hj
      have horb_ij : ∃ k, iterFun Q k i = j := by
        rcases exists_period_of_bij Q QInv hQ1 j with ⟨p, hp, _, hper⟩
        have hstep : iterFun Q ki i = iterFun Q kj j := by rw [hki, hkj, heq_f]
        have hmod := (iterFun_mod_period Q j p hp hper kj).symm
        rw [← hmod] at hstep
        refine ⟨(p - kj % p) + ki, ?_⟩
        rw [iterFun_add_eq, hstep, ← iterFun_add_eq]
        have hlt := Nat.mod_lt kj hp; have : p - kj % p + kj % p = p := by omega
        rw [this, hper]
      have horb_ji : ∃ k', iterFun Q k' j = i := by
        rcases exists_period_of_bij Q QInv hQ1 i with ⟨p, hp, _, hper⟩
        have hstep : iterFun Q kj j = iterFun Q ki i := by rw [hki, hkj, heq_f]
        have hmod := (iterFun_mod_period Q i p hp hper ki).symm
        rw [← hmod] at hstep
        refine ⟨(p - ki % p) + kj, ?_⟩
        rw [iterFun_add_eq, hstep, ← iterFun_add_eq]
        have hlt := Nat.mod_lt ki hp; have : p - ki % p + ki % p = p := by omega
        rw [this, hper]
      rcases horb_ij with ⟨k, hk⟩
      rcases horb_ji with ⟨k', hk'⟩
      have h1 := (isMinInOrbit_iff_all Q QInv hQ1 i).mp hi.2 k; rw [hk] at h1
      have h2 := (isMinInOrbit_iff_all Q QInv hQ1 j).mp hj.2 k'; rw [hk'] at h2
      exact Fin.ext (Nat.le_antisymm h1 h2)
    have hnd_map2 : (L2.map (fun i => P (minFInOrbit i))).Nodup := by
      exact nodup_map_on _ hnd2 hmap2_inj
    have hle21 : L2.length ≤ L1.length := by
      rw [← List.length_map (f := fun i => P (minFInOrbit i)) (as := L2)]
      exact nodup_length_le_of_subset hnd_map2 (fun x hx => by
        rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
        rw [List.mem_filter, Bool.and_eq_true]
        exact ⟨List.mem_finRange _, ⟨decide_eq_true_eq.mpr ⟨_, rfl⟩, hminF_isMin i⟩⟩)
    exact Nat.le_antisymm hle12 hle21
  exact hbij


/-! ### Part 3D: Half-edge step data, exterior walks, and wordEquiv_orbitCount_mod4 -/

def heStepDataAux (n : Nat) (u xs : List Nat) (t : Nat)
    (x : Fin (n * (n - 1))) : Nat × Nat × Nat :=
  match u with
  | [] => (t, 0, 0)
  | j :: rest =>
    if hj : j + 1 < xs.length then
      let a := xs[j]'(by omega)
      let b := xs[j + 1]'hj
      if hlt : a < n ∧ b < n ∧ a ≠ b then
        if x = halfEdgeOf n a b hlt.1 hlt.2.1 hlt.2.2 then (t, j, j + 1)
        else if x = halfEdgeOf n b a hlt.2.1 hlt.1 (Ne.symm hlt.2.2) then (t, j + 1, j)
        else heStepDataAux n rest (swapAdj j xs) (t + 1) x
      else heStepDataAux n rest (swapAdj j xs) (t + 1) x
    else heStepDataAux n rest (swapAdj j xs) (t + 1) x

def heStepData (n : Nat) (u : List Nat) (x : Fin (n * (n - 1))) : Nat × Nat × Nat :=
  heStepDataAux n u (revList n) 0 x

theorem heStepDataAux_ivertFin (n : Nat) (u xs : List Nat) (t : Nat)
    (x : Fin (n * (n - 1))) :
    let d := heStepDataAux n u xs t x
    heStepDataAux n u xs t (ivertFin n x) = (d.1, d.2.2, d.2.1) := by
  induction u generalizing xs t with
  | nil => rfl
  | cons j rest ih =>
    dsimp [heStepDataAux]
    split
    · next hj =>
      split
      · next hlt =>
        by_cases hx1 : x = halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2
        · subst hx1
          rw [ivertFin_halfEdgeOf]
          have hne : halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2) ≠
              halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2 := by
            intro h
            have := halfEdgeOf_inj h
            exact hlt.2.2 this.1.symm
          simp [hne]
        · by_cases hx2 : x = halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2)
          · have h1' : ivertFin n x = halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2 := by
              rw [hx2, ivertFin_halfEdgeOf]
            have hne : halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2) ≠ halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2 := by rw [← hx2]; exact hx1
            rw [h1']; simp [hx2, hne]
          · have h1 : ivertFin n x ≠ halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2 := by
              intro h
              have := congrArg (ivertFin n) h
              rw [ivertFin_invol, ivertFin_halfEdgeOf] at this
              exact hx2 this
            have h2 : ivertFin n x ≠ halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2) := by
              intro h
              have := congrArg (ivertFin n) h
              rw [ivertFin_invol, ivertFin_halfEdgeOf] at this
              exact hx1 this
            simp only [hx1, hx2, h1, h2, ↓reduceIte]
            exact ih (swapAdj j xs) (t + 1)
      · exact ih (swapAdj j xs) (t + 1)
    · exact ih (swapAdj j xs) (t + 1)

theorem heStepDataAux_lt (n l : Nat) (u xs : List Nat) (t : Nat)
    (x : Fin (n * (n - 1))) (hx : x ∈ lineHalfEdgesAux n l u xs) :
    t ≤ (heStepDataAux n u xs t x).1 ∧ (heStepDataAux n u xs t x).1 < t + u.length := by
  induction u generalizing xs t with
  | nil => cases hx
  | cons j rest ih =>
    dsimp [lineHalfEdgesAux] at hx
    dsimp [heStepDataAux]
    by_cases hj : j + 1 < xs.length
    · simp only [hj, ↓reduceDIte] at hx ⊢
      dsimp [stepHalfEdge] at hx
      by_cases hlt : xs[j] < n ∧ xs[j + 1] < n ∧ xs[j] ≠ xs[j + 1]
      · rw [dite_eq_left hlt]
        simp only [hlt.1, hlt.2.1, hlt.2.2, ↓reduceDIte] at hx
        by_cases h1 : x = halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2
        · simp only [h1, ↓reduceIte]; omega
        · by_cases h2 : x = halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2)
          · have hne : halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2) ≠ halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2 := by rw [← h2]; exact h1
            simp only [h2, hne, ↓reduceIte]; omega
          · simp only [h1, h2, ↓reduceIte]
            have hrest : x ∈ lineHalfEdgesAux n l rest (swapAdj j xs) := by
              by_cases hal : xs[j] = l
              · simp only [hal, ↓reduceDIte] at hx
                rcases List.mem_cons.mp hx with heq | hr
                · exact absurd (by rw [heq]; simp [hal]) h1
                · exact hr
              · by_cases hbl : xs[j + 1] = l
                · simp only [hal, hbl, ↓reduceDIte] at hx
                  rcases List.mem_cons.mp hx with heq | hr
                  · exact absurd (by rw [heq]; simp [hbl]) h2
                  · exact hr
                · simp only [hal, hbl, ↓reduceDIte] at hx; exact hx
            have := ih (swapAdj j xs) (t + 1) hrest
            omega
      · rw [dite_eq_right hlt]
        have hx_rest : x ∈ lineHalfEdgesAux n l rest (swapAdj j xs) := by
          by_cases ha : xs[j] < n <;> by_cases hb : xs[j + 1] < n <;> by_cases hab : xs[j] ≠ xs[j + 1]
          · exact absurd ⟨ha, hb, hab⟩ hlt
          all_goals (simp only [ha, hb, hab, ↓reduceDIte] at hx; exact hx)
        have := ih (swapAdj j xs) (t + 1) hx_rest
        omega
    · simp only [hj, ↓reduceDIte] at hx ⊢
      have := ih (swapAdj j xs) (t + 1) hx
      omega


/-! ### Part 3E: Crossing-time/level invariants -/

theorem heStepDataAux_append (n : Nat) (u v xs : List Nat) (t : Nat)
    (x : Fin (n * (n - 1))) :
    heStepDataAux n (u ++ v) xs t x =
      let d := heStepDataAux n u xs t x
      if d.1 < t + u.length then d else heStepDataAux n v (applySwaps u xs) (t + u.length) x := by
  induction u generalizing xs t with
  | nil =>
    dsimp [heStepDataAux, applySwaps]
    simp
  | cons j rest ih =>
    dsimp [List.cons_append, heStepDataAux, applySwaps]
    by_cases hj : j + 1 < xs.length
    · simp only [hj, ↓reduceDIte]
      by_cases hlt : xs[j] < n ∧ xs[j + 1] < n ∧ xs[j] ≠ xs[j + 1]
      · rw [dite_eq_left hlt, dite_eq_left hlt]
        by_cases h1 : x = halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2
        · simp only [h1, ↓reduceIte]
          have : t < t + (rest.length + 1) := by omega
          simp [this]
        · by_cases h2 : x = halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2)
          · have hne : halfEdgeOf n xs[j + 1] xs[j] hlt.2.1 hlt.1 (Ne.symm hlt.2.2) ≠
                halfEdgeOf n xs[j] xs[j + 1] hlt.1 hlt.2.1 hlt.2.2 := by
              rw [← h2]; exact h1
            simp only [h2, hne, ↓reduceIte]
            have : t < t + (rest.length + 1) := by omega
            simp [this]
          · simp only [h1, h2, ↓reduceIte]
            rw [ih (swapAdj j xs) (t + 1)]
            have hlen : t + 1 + rest.length = t + (rest.length + 1) := by omega
            rw [hlen]
      · rw [dite_eq_right hlt, dite_eq_right hlt]
        rw [ih (swapAdj j xs) (t + 1)]
        have hlen : t + 1 + rest.length = t + (rest.length + 1) := by omega
        rw [hlen]
    · simp only [hj, ↓reduceDIte]
      rw [ih (swapAdj j xs) (t + 1)]
      have hlen : t + 1 + rest.length = t + (rest.length + 1) := by omega
      rw [hlen]

theorem lineHalfEdgesAux_halfEdgeOf_eq (n l a b : Nat) (ha : a < n) (hb : b < n) (hab : a ≠ b) :
    ∀ (u xs : List Nat), halfEdgeOf n a b ha hb hab ∈ lineHalfEdgesAux n l u xs → a = l := by
  intro u
  induction u with
  | nil => intro xs hx; cases hx
  | cons j rest ih =>
    intro xs hx
    dsimp [lineHalfEdgesAux] at hx
    by_cases hj : j + 1 < xs.length
    · simp only [hj, ↓reduceDIte] at hx
      cases hs : stepHalfEdge n l xs[j] xs[j + 1] with
      | none => rw [hs] at hx; exact ih _ hx
      | some e =>
        rw [hs] at hx
        rcases List.mem_cons.mp hx with heq | hrest
        · dsimp [stepHalfEdge] at hs
          by_cases ha' : xs[j] < n <;> by_cases hb' : xs[j + 1] < n <;> by_cases hab' : xs[j] ≠ xs[j + 1]
          · simp only [ha', hb', hab', ↓reduceDIte] at hs
            by_cases hal : xs[j] = l
            · simp only [hal, ↓reduceDIte] at hs
              have h' := Option.some.inj hs; rw [← h'] at heq; exact (halfEdgeOf_inj heq).1
            · by_cases hbl : xs[j + 1] = l
              · simp only [hal, hbl, ↓reduceDIte] at hs
                have h' := Option.some.inj hs; rw [← h'] at heq; exact (halfEdgeOf_inj heq).1
              · simp only [hal, hbl, ↓reduceDIte] at hs; cases hs
          all_goals (simp only [ha', hb', hab', ↓reduceDIte] at hs; cases hs)
        · exact ih _ hrest
    · simp only [hj, ↓reduceDIte] at hx; exact ih _ hx

theorem heStepDataAux_level_eq (n l : Nat) (_hl : l < n) :
    ∀ (u xs : List Nat) (t : Nat) (x : Fin (n * (n - 1))),
      (∀ z ∈ xs, z < n) → xs.Nodup →
      x ∈ lineHalfEdgesAux n l u xs →
      let d := heStepDataAux n u xs t x
      let s := d.1 - t
      (applySwaps (u.take s) xs)[d.2.1]?.getD n = l ∧
      (applySwaps (u.take (s + 1)) xs)[d.2.2]?.getD n = l ∧
      (s < u.length) ∧
      ((d.2.1 = u[s]! ∧ d.2.2 = u[s]! + 1) ∨ (d.2.1 = u[s]! + 1 ∧ d.2.2 = u[s]!)) := by
  intro u
  induction u with
  | nil => intro xs t x _ _ hx; cases hx
  | cons j rest ih =>
    intro xs t x hlt_xs hnd_xs hx
    have hlt_aux := heStepDataAux_lt n l (j :: rest) xs t x hx
    dsimp [lineHalfEdgesAux] at hx
    dsimp [heStepDataAux]
    by_cases hj : j + 1 < xs.length
    · simp only [hj, ↓reduceDIte] at hx ⊢
      have ha : xs[j] < n := hlt_xs _ (List.getElem_mem _)
      have hb : xs[j + 1] < n := hlt_xs _ (List.getElem_mem _)
      have hab : xs[j] ≠ xs[j + 1] := nodup_getElem_ne hnd_xs (by omega) hj (by omega)
      have hcond : xs[j] < n ∧ xs[j + 1] < n ∧ xs[j] ≠ xs[j + 1] := ⟨ha, hb, hab⟩
      rw [dite_eq_left hcond]
      by_cases h1 : x = halfEdgeOf n xs[j] xs[j + 1] ha hb hab
      · simp only [h1, ↓reduceIte]
        have hal : xs[j] = l := by
          rw [h1] at hx
          exact lineHalfEdgesAux_halfEdgeOf_eq n l _ _ ha hb hab (j :: rest) xs (by
            dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte]; exact hx)
        have hsub : t - t = 0 := Nat.sub_self t
        rw [hsub]
        refine ⟨?_, ?_, Nat.zero_lt_succ _, Or.inl ⟨rfl, rfl⟩⟩
        · simp [applySwaps, List.getElem?_eq_getElem (by omega : j < xs.length), hal]
        · have hj1_sw : j + 1 < (swapAdj j xs).length := by rw [swapAdj_length]; exact hj
          simp [applySwaps, List.getElem?_eq_getElem hj1_sw, swapAdj_getElem_k1 j xs hj, hal]
      · by_cases h2 : x = halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab)
        · have hne : halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) ≠
              halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by rw [← h2]; exact h1
          simp only [h2, hne, ↓reduceIte]
          have hbl : xs[j + 1] = l := by
            rw [h2] at hx
            exact lineHalfEdgesAux_halfEdgeOf_eq n l _ _ hb ha (Ne.symm hab) (j :: rest) xs (by
              dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte]; exact hx)
          have hsub : t - t = 0 := Nat.sub_self t
          rw [hsub]
          refine ⟨?_, ?_, Nat.zero_lt_succ _, Or.inr ⟨rfl, rfl⟩⟩
          · simp [applySwaps, List.getElem?_eq_getElem hj, hbl]
          · have hj_sw : j < (swapAdj j xs).length := by rw [swapAdj_length]; omega
            simp [applySwaps, List.getElem?_eq_getElem hj_sw, swapAdj_getElem_k j xs hj, hbl]
        · simp only [h1, h2, ↓reduceIte]
          have hrest : x ∈ lineHalfEdgesAux n l rest (swapAdj j xs) := by
            by_cases hal : xs[j] = l
            · rw [stepHalfEdge_left ha hb hab hal] at hx; dsimp only at hx
              rcases List.mem_cons.mp hx with heq | hr
              · exact absurd (by rw [heq]; simp [hal]) h1
              · exact hr
            · by_cases hbl : xs[j + 1] = l
              · rw [stepHalfEdge_right ha hb hab hal hbl] at hx; dsimp only at hx
                rcases List.mem_cons.mp hx with heq | hr
                · exact absurd (by rw [heq]; simp [hbl]) h2
                · exact hr
              · rw [stepHalfEdge_none (n := n) hal hbl] at hx; dsimp only at hx
                exact hx
          have ih_res := ih (swapAdj j xs) (t + 1) x
            (applySwaps_mem_lt [j] xs hlt_xs) (swapAdj_nodup j hnd_xs) hrest
          have hlt_rest := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) x hrest
          have hs_eq : (heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 - t =
              ((heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 - (t + 1)) + 1 := by omega
          rw [hs_eq]
          refine ⟨?_, ?_, by omega, ?_⟩
          · simpa [List.take_succ_cons, applySwaps] using ih_res.1
          · simpa [List.take_succ_cons, applySwaps] using ih_res.2.1
          · simpa using ih_res.2.2.2
    · simp only [hj, ↓reduceDIte] at hx ⊢
      have ih_res := ih (swapAdj j xs) (t + 1) x
        (applySwaps_mem_lt [j] xs hlt_xs) (swapAdj_nodup j hnd_xs) hx
      have hlt_rest := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) x hx
      have hs_eq : (heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 - t =
          ((heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 - (t + 1)) + 1 := by omega
      rw [hs_eq]
      refine ⟨?_, ?_, by omega, ?_⟩
      · simpa [List.take_succ_cons, applySwaps] using ih_res.1
      · simpa [List.take_succ_cons, applySwaps] using ih_res.2.1
      · simpa using ih_res.2.2.2


theorem lineHalfEdgesAux_head_spec (n l : Nat) (hl : l < n) :
    ∀ (u xs : List Nat) (t h : Nat)
      (hpos : 0 < (lineHalfEdgesAux n l u xs).length)
      (hvalid : ValidWord xs.length u)
      (hlt_xs : ∀ z ∈ xs, z < n) (hnd_xs : xs.Nodup)
      (_hh : xs[h]?.getD n = l),
      let y := (lineHalfEdgesAux n l u xs)[0]'hpos
      let dy := heStepDataAux n u xs t y
      dy.2.1 = h ∧
      (∀ s, s < dy.1 - t →
        (applySwaps (u.take s) xs)[h]?.getD n = l ∧
        (u[s]! ≠ h ∧ u[s]! + 1 ≠ h)) := by
  intro u
  induction u with
  | nil => intro xs t h hpos; simp [lineHalfEdgesAux] at hpos
  | cons j rest ih =>
    intro xs t h hpos hvalid hlt_xs hnd_xs hh
    by_cases hj : j + 1 < xs.length
    · have ha : xs[j] < n := hlt_xs _ (List.getElem_mem _)
      have hb : xs[j + 1] < n := hlt_xs _ (List.getElem_mem _)
      have hab : xs[j] ≠ xs[j + 1] := nodup_getElem_ne hnd_xs (by omega) hj (by omega)
      have hcond : xs[j] < n ∧ xs[j + 1] < n ∧ xs[j] ≠ xs[j + 1] := ⟨ha, hb, hab⟩
      have hh_lt : h < xs.length := by
        by_cases hh_lt : h < xs.length
        · exact hh_lt
        · have hnone : xs[h]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hh_lt)
          rw [hnone] at hh; simp at hh; omega
      have hh_val : xs[h]'hh_lt = l := by
        simpa [List.getElem?_eq_getElem hh_lt] using hh
      by_cases hal : xs[j] = l
      · have hj_eq : j = h := Classical.byContradiction fun hne_jh =>
          nodup_getElem_ne hnd_xs (by omega) hh_lt hne_jh (hal.trans hh_val.symm)
        subst hj_eq
        have hs : stepHalfEdge n l xs[j] xs[j + 1] = some (halfEdgeOf n l xs[j + 1] (by omega) hb (by omega)) :=
          stepHalfEdge_left ha hb hab hal
        have hL : lineHalfEdgesAux n l (j :: rest) xs =
            halfEdgeOf n l xs[j + 1] (by omega) hb (by omega) :: lineHalfEdgesAux n l rest (swapAdj j xs) := by
          dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte, hs]
        have hy : (lineHalfEdgesAux n l (j :: rest) xs)[0]'hpos =
            halfEdgeOf n l xs[j + 1] (by omega) hb (by omega) := by simp [hL]
        have h1 : halfEdgeOf n l xs[j + 1] (by omega) hb (by omega) =
            halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by simp [hal]
        have hdy : heStepDataAux n (j :: rest) xs t (halfEdgeOf n xs[j] xs[j + 1] ha hb hab) = (t, j, j + 1) := by
          dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]; simp
        dsimp only
        rw [hy, h1, hdy]
        refine ⟨rfl, fun s hs_lt => by omega⟩
      · by_cases hbl : xs[j + 1] = l
        · have hj_eq : j + 1 = h := Classical.byContradiction fun hne_jh =>
            nodup_getElem_ne hnd_xs hj hh_lt hne_jh (hbl.trans hh_val.symm)
          subst hj_eq
          have hs : stepHalfEdge n l xs[j] xs[j + 1] = some (halfEdgeOf n l xs[j] (by omega) ha (fun e => hal e.symm)) :=
            stepHalfEdge_right ha hb hab hal hbl
          have hL : lineHalfEdgesAux n l (j :: rest) xs =
              halfEdgeOf n l xs[j] (by omega) ha (fun e => hal e.symm) :: lineHalfEdgesAux n l rest (swapAdj j xs) := by
            dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte, hs]
          have hy : (lineHalfEdgesAux n l (j :: rest) xs)[0]'hpos =
              halfEdgeOf n l xs[j] (by omega) ha (fun e => hal e.symm) := by simp [hL]
          have h2 : halfEdgeOf n l xs[j] (by omega) ha (fun e => hal e.symm) =
              halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) := by simp [hbl]
          have hne12 : halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) ≠
              halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by
            intro e; exact hab (halfEdgeOf_inj e).1.symm
          have hdy : heStepDataAux n (j :: rest) xs t (halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab)) = (t, j + 1, j) := by
            dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]; simp [hne12]
          dsimp only
          rw [hy, h2, hdy]
          refine ⟨rfl, fun s hs_lt => by omega⟩
        · have hs : stepHalfEdge n l xs[j] xs[j + 1] = none := stepHalfEdge_none (n := n) hal hbl
          have hL : lineHalfEdgesAux n l (j :: rest) xs = lineHalfEdgesAux n l rest (swapAdj j xs) := by
            dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte, hs]
          have hpos' : 0 < (lineHalfEdgesAux n l rest (swapAdj j xs)).length := by rw [← hL]; exact hpos
          have hne_hj1 : h ≠ j := fun e => hal (by subst e; exact hh_val)
          have hne_hj2 : h ≠ j + 1 := fun e => hbl (by subst e; exact hh_val)
          have hh_sw : (swapAdj j xs)[h]?.getD n = l := by
            have hh_sw_lt : h < (swapAdj j xs).length := by rw [swapAdj_length]; exact hh_lt
            simp only [List.getElem?_eq_getElem hh_sw_lt, Option.getD_some,
              swapAdj_getElem_of_ne j h xs hh_lt hne_hj1 hne_hj2]; exact hh_val
          have ih_res := ih (swapAdj j xs) (t + 1) h hpos' (by rw [swapAdj_length]; exact hvalid.2)
            (applySwaps_mem_lt [j] xs hlt_xs) (swapAdj_nodup j hnd_xs) hh_sw
          have hy_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' ∈
              lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem hpos'
          have hlt_y := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) _ hy_mem
          have hstep_eq : heStepDataAux n (j :: rest) xs t
              ((lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos') =
              heStepDataAux n rest (swapAdj j xs) (t + 1)
              ((lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos') := by
            dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]
            have hne1 : (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' ≠
                halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by
              intro e; rw [e] at hy_mem
              exact hal (lineHalfEdgesAux_halfEdgeOf_eq n l _ _ ha hb hab _ _ hy_mem)
            have hne2 : (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' ≠
                halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) := by
              intro e; rw [e] at hy_mem
              exact hbl (lineHalfEdgesAux_halfEdgeOf_eq n l _ _ hb ha (Ne.symm hab) _ _ hy_mem)
            simp only [hne1, hne2, ↓reduceIte]
          have hy_eq : (lineHalfEdgesAux n l (j :: rest) xs)[0]'hpos =
              (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' := by
            simp only [hL]
          dsimp only
          rw [hy_eq, hstep_eq]
          refine ⟨ih_res.1, fun s hs_lt => ?_⟩
          cases s with
          | zero =>
            refine ⟨hh, hne_hj1.symm, hne_hj2.symm⟩
          | succ s' =>
            have hs' : s' < (heStepDataAux n rest (swapAdj j xs) (t + 1) ((lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos')).1 - (t + 1) := by omega
            simpa [List.take_succ_cons, applySwaps] using ih_res.2 s' hs'
    · exact absurd hvalid.1 hj


theorem lineHalfEdgesAux_consec_spec (n l : Nat) (hl : l < n) :
    ∀ (u xs : List Nat) (t i : Nat)
      (hi : i + 1 < (lineHalfEdgesAux n l u xs).length)
      (hred : IsReducedFor xs u)
      (_hlt_xs : ∀ z ∈ xs, z < n) (_hnd_xs : xs.Nodup),
      let L := lineHalfEdgesAux n l u xs
      let x := L[i]'(Nat.lt_of_succ_lt hi)
      let y := L[i + 1]'hi
      let dx := heStepDataAux n u xs t x
      let dy := heStepDataAux n u xs t y
      dx.1 < dy.1 ∧ dx.2.2 = dy.2.1 ∧
      (∀ s, dx.1 - t < s → s < dy.1 - t →
        (applySwaps (u.take s) xs)[dx.2.2]?.getD n = l ∧
        (u[s]! ≠ dx.2.2 ∧ u[s]! + 1 ≠ dx.2.2)) := by
  intro u
  induction u with
  | nil => intro xs t i hi; simp [lineHalfEdgesAux] at hi
  | cons j rest ih =>
    intro xs t i hi hred hlt_xs hnd_xs
    have hj : j + 1 < xs.length := hred.1.1
    have ha : xs[j] < n := hlt_xs _ (List.getElem_mem _)
    have hb : xs[j + 1] < n := hlt_xs _ (List.getElem_mem _)
    have hab : xs[j] ≠ xs[j + 1] := nodup_getElem_ne hnd_xs (by omega) hj (by omega)
    have hcond : xs[j] < n ∧ xs[j + 1] < n ∧ xs[j] ≠ xs[j + 1] := ⟨ha, hb, hab⟩
    have hred_rest : IsReducedFor (swapAdj j xs) rest := isReducedFor_tail hred
    have hlt_sw : ∀ z ∈ swapAdj j xs, z < n := applySwaps_mem_lt [j] xs hlt_xs
    have hnd_sw : (swapAdj j xs).Nodup := swapAdj_nodup j hnd_xs
    have hnd_line := lineHalfEdgesAux_nodup n l (j :: rest) xs hred hnd_xs hlt_xs
    by_cases hal : xs[j] = l
    · have hs := stepHalfEdge_left ha hb hab hal
      have hL : lineHalfEdgesAux n l (j :: rest) xs =
          halfEdgeOf n l xs[j + 1] (by omega) hb (by omega) :: lineHalfEdgesAux n l rest (swapAdj j xs) := by
        dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte, hs]
      have h1 : halfEdgeOf n l xs[j + 1] (by omega) hb (by omega) =
          halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by simp [hal]
      have hnot_mem : halfEdgeOf n xs[j] xs[j + 1] ha hb hab ∉ lineHalfEdgesAux n l rest (swapAdj j xs) := by
        rw [hL, List.nodup_cons] at hnd_line
        rw [← h1]; exact hnd_line.1
      have hstep_rest : ∀ z ∈ lineHalfEdgesAux n l rest (swapAdj j xs),
          heStepDataAux n (j :: rest) xs t z = heStepDataAux n rest (swapAdj j xs) (t + 1) z := by
        intro z hz
        dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]
        have hne1 : z ≠ halfEdgeOf n xs[j] xs[j + 1] ha hb hab := fun e => hnot_mem (e ▸ hz)
        have hne2 : z ≠ halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) := by
          intro e; rw [e] at hz
          have := lineHalfEdgesAux_halfEdgeOf_eq n l _ _ hb ha (Ne.symm hab) _ _ hz
          exact hab (hal.trans this.symm)
        simp only [hne1, hne2, ↓reduceIte]
      cases i with
      | zero =>
        have hpos' : 0 < (lineHalfEdgesAux n l rest (swapAdj j xs)).length := by
          rw [hL, List.length_cons] at hi; omega
        have hy_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' ∈
            lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem hpos'
        have hlt_y := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) _ hy_mem
        have hh_sw : (swapAdj j xs)[j + 1]?.getD n = l := by
          have hj1_sw : j + 1 < (swapAdj j xs).length := by rw [swapAdj_length]; exact hj
          simp [List.getElem?_eq_getElem hj1_sw, swapAdj_getElem_k1 j xs hj, hal]
        have hhead := lineHalfEdgesAux_head_spec n l hl rest (swapAdj j xs) (t + 1) (j + 1)
          hpos' hred_rest.1 hlt_sw hnd_sw hh_sw
        have hx_val : (lineHalfEdgesAux n l (j :: rest) xs)[0]'(by omega) =
            halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by simp [hL, h1]
        have hy_val : (lineHalfEdgesAux n l (j :: rest) xs)[1]'hi =
            (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' := by simp [hL]
        have hdx : heStepDataAux n (j :: rest) xs t (halfEdgeOf n xs[j] xs[j + 1] ha hb hab) = (t, j, j + 1) := by
          dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]; simp
        dsimp only
        rw [hx_val, hy_val, hdx, hstep_rest _ hy_mem]
        refine ⟨by omega, hhead.1.symm, fun s hs1 hs2 => ?_⟩
        cases s with
        | zero => omega
        | succ s' =>
          have hs' : s' < (heStepDataAux n rest (swapAdj j xs) (t + 1)
              ((lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos')).1 - (t + 1) := by omega
          simpa [List.take_succ_cons, applySwaps] using hhead.2 s' hs'
      | succ i' =>
        have hi' : i' + 1 < (lineHalfEdgesAux n l rest (swapAdj j xs)).length := by
          rw [hL, List.length_cons] at hi; omega
        have ih_res := ih (swapAdj j xs) (t + 1) i' hi' hred_rest hlt_sw hnd_sw
        have hx_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[i']'(by omega) ∈
            lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem _
        have hy_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[i' + 1]'hi' ∈
            lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem hi'
        have hlt_x := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) _ hx_mem
        have hx_val : (lineHalfEdgesAux n l (j :: rest) xs)[i' + 1]'(by omega) =
            (lineHalfEdgesAux n l rest (swapAdj j xs))[i']'(by omega) := by simp [hL]
        have hy_val : (lineHalfEdgesAux n l (j :: rest) xs)[i' + 1 + 1]'hi =
            (lineHalfEdgesAux n l rest (swapAdj j xs))[i' + 1]'hi' := by simp [hL]
        dsimp only
        rw [hx_val, hy_val, hstep_rest _ hx_mem, hstep_rest _ hy_mem]
        refine ⟨ih_res.1, ih_res.2.1, fun s hs1 hs2 => ?_⟩
        cases s with
        | zero => omega
        | succ s' =>
          have hs'1 : (heStepDataAux n rest (swapAdj j xs) (t + 1) ((lineHalfEdgesAux n l rest (swapAdj j xs))[i']'(Nat.lt_of_succ_lt hi'))).1 - (t + 1) < s' := by omega
          have hs'2 : s' < (heStepDataAux n rest (swapAdj j xs) (t + 1) ((lineHalfEdgesAux n l rest (swapAdj j xs))[i' + 1]'hi')).1 - (t + 1) := by omega
          simpa [List.take_succ_cons, applySwaps] using ih_res.2.2 s' hs'1 hs'2
    · by_cases hbl : xs[j + 1] = l
      · have hs := stepHalfEdge_right ha hb hab hal hbl
        have hL : lineHalfEdgesAux n l (j :: rest) xs =
            halfEdgeOf n l xs[j] (by omega) ha (fun e => hal e.symm) :: lineHalfEdgesAux n l rest (swapAdj j xs) := by
          dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte, hs]
        have h2 : halfEdgeOf n l xs[j] (by omega) ha (fun e => hal e.symm) =
            halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) := by simp [hbl]
        have hnot_mem : halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) ∉ lineHalfEdgesAux n l rest (swapAdj j xs) := by
          rw [hL, List.nodup_cons] at hnd_line
          rw [← h2]; exact hnd_line.1
        have hstep_rest : ∀ z ∈ lineHalfEdgesAux n l rest (swapAdj j xs),
            heStepDataAux n (j :: rest) xs t z = heStepDataAux n rest (swapAdj j xs) (t + 1) z := by
          intro z hz
          dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]
          have hne1 : z ≠ halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by
            intro e; rw [e] at hz
            exact hal (lineHalfEdgesAux_halfEdgeOf_eq n l _ _ ha hb hab _ _ hz)
          have hne2 : z ≠ halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) := fun e => hnot_mem (e ▸ hz)
          simp only [hne1, hne2, ↓reduceIte]
        cases i with
        | zero =>
          have hpos' : 0 < (lineHalfEdgesAux n l rest (swapAdj j xs)).length := by
            rw [hL, List.length_cons] at hi; omega
          have hy_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' ∈
              lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem hpos'
          have hlt_y := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) _ hy_mem
          have hh_sw : (swapAdj j xs)[j]?.getD n = l := by
            have hj_sw : j < (swapAdj j xs).length := by rw [swapAdj_length]; omega
            simp [List.getElem?_eq_getElem hj_sw, swapAdj_getElem_k j xs hj, hbl]
          have hhead := lineHalfEdgesAux_head_spec n l hl rest (swapAdj j xs) (t + 1) j
            hpos' hred_rest.1 hlt_sw hnd_sw hh_sw
          have hx_val : (lineHalfEdgesAux n l (j :: rest) xs)[0]'(by omega) =
              halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) := by simp [hL, h2]
          have hy_val : (lineHalfEdgesAux n l (j :: rest) xs)[1]'hi =
              (lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos' := by simp [hL]
          have hne12 : halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) ≠
              halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by
            intro e; exact hab (halfEdgeOf_inj e).1.symm
          have hdx : heStepDataAux n (j :: rest) xs t (halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab)) = (t, j + 1, j) := by
            dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]; simp [hne12]
          dsimp only
          rw [hx_val, hy_val, hdx, hstep_rest _ hy_mem]
          refine ⟨by omega, hhead.1.symm, fun s hs1 hs2 => ?_⟩
          cases s with
          | zero => omega
          | succ s' =>
            have hs' : s' < (heStepDataAux n rest (swapAdj j xs) (t + 1)
                ((lineHalfEdgesAux n l rest (swapAdj j xs))[0]'hpos')).1 - (t + 1) := by omega
            simpa [List.take_succ_cons, applySwaps] using hhead.2 s' hs'
        | succ i' =>
          have hi' : i' + 1 < (lineHalfEdgesAux n l rest (swapAdj j xs)).length := by
            rw [hL, List.length_cons] at hi; omega
          have ih_res := ih (swapAdj j xs) (t + 1) i' hi' hred_rest hlt_sw hnd_sw
          have hx_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[i']'(by omega) ∈
              lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem _
          have hy_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[i' + 1]'hi' ∈
              lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem hi'
          have hlt_x := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) _ hx_mem
          have hx_val : (lineHalfEdgesAux n l (j :: rest) xs)[i' + 1]'(by omega) =
              (lineHalfEdgesAux n l rest (swapAdj j xs))[i']'(by omega) := by simp [hL]
          have hy_val : (lineHalfEdgesAux n l (j :: rest) xs)[i' + 1 + 1]'hi =
              (lineHalfEdgesAux n l rest (swapAdj j xs))[i' + 1]'hi' := by simp [hL]
          dsimp only
          rw [hx_val, hy_val, hstep_rest _ hx_mem, hstep_rest _ hy_mem]
          refine ⟨ih_res.1, ih_res.2.1, fun s hs1 hs2 => ?_⟩
          cases s with
          | zero => omega
          | succ s' =>
            have hs'1 : (heStepDataAux n rest (swapAdj j xs) (t + 1) ((lineHalfEdgesAux n l rest (swapAdj j xs))[i']'(by omega))).1 - (t + 1) < s' := by omega
            have hs'2 : s' < (heStepDataAux n rest (swapAdj j xs) (t + 1) ((lineHalfEdgesAux n l rest (swapAdj j xs))[i' + 1]'hi')).1 - (t + 1) := by omega
            simpa [List.take_succ_cons, applySwaps] using ih_res.2.2 s' hs'1 hs'2
      · have hs := stepHalfEdge_none (n := n) hal hbl
        have hL : lineHalfEdgesAux n l (j :: rest) xs = lineHalfEdgesAux n l rest (swapAdj j xs) := by
          dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte, hs]
        have hi' : i + 1 < (lineHalfEdgesAux n l rest (swapAdj j xs)).length := by rw [← hL]; exact hi
        have ih_res := ih (swapAdj j xs) (t + 1) i hi' hred_rest hlt_sw hnd_sw
        have hx_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[i]'(Nat.lt_of_succ_lt hi') ∈
            lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem (Nat.lt_of_succ_lt hi')
        have hy_mem : (lineHalfEdgesAux n l rest (swapAdj j xs))[i + 1]'hi' ∈
            lineHalfEdgesAux n l rest (swapAdj j xs) := List.getElem_mem hi'
        have hlt_x := heStepDataAux_lt n l rest (swapAdj j xs) (t + 1) _ hx_mem
        have hstep_rest : ∀ z ∈ lineHalfEdgesAux n l rest (swapAdj j xs),
            heStepDataAux n (j :: rest) xs t z = heStepDataAux n rest (swapAdj j xs) (t + 1) z := by
          intro z hz
          dsimp [heStepDataAux]; simp only [hj, ↓reduceDIte]; rw [dite_eq_left hcond]
          have hne1 : z ≠ halfEdgeOf n xs[j] xs[j + 1] ha hb hab := by
            intro e; rw [e] at hz
            exact hal (lineHalfEdgesAux_halfEdgeOf_eq n l _ _ ha hb hab _ _ hz)
          have hne2 : z ≠ halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab) := by
            intro e; rw [e] at hz
            exact hbl (lineHalfEdgesAux_halfEdgeOf_eq n l _ _ hb ha (Ne.symm hab) _ _ hz)
          simp only [hne1, hne2, ↓reduceIte]
        have hx_val : (lineHalfEdgesAux n l (j :: rest) xs)[i]'(by omega) =
            (lineHalfEdgesAux n l rest (swapAdj j xs))[i]'(by omega) := by simp [hL]
        have hy_val : (lineHalfEdgesAux n l (j :: rest) xs)[i + 1]'hi =
            (lineHalfEdgesAux n l rest (swapAdj j xs))[i + 1]'hi' := by simp [hL]
        dsimp only
        rw [hx_val, hy_val, hstep_rest _ hx_mem, hstep_rest _ hy_mem]
        refine ⟨ih_res.1, ih_res.2.1, fun s hs1 hs2 => ?_⟩
        cases s with
        | zero => omega
        | succ s' =>
          have hs'1 : (heStepDataAux n rest (swapAdj j xs) (t + 1) ((lineHalfEdgesAux n l rest (swapAdj j xs))[i]'(Nat.lt_of_succ_lt hi'))).1 - (t + 1) < s' := by omega
          have hs'2 : s' < (heStepDataAux n rest (swapAdj j xs) (t + 1) ((lineHalfEdgesAux n l rest (swapAdj j xs))[i + 1]'hi')).1 - (t + 1) := by omega
          simpa [List.take_succ_cons, applySwaps] using ih_res.2.2 s' hs'1 hs'2

theorem heStepData_adjPairs_spec (n l : Nat) (hl : l < n) (u : List Nat)
    (hred : IsReducedFor (revList n) u) (x y : Fin (n * (n - 1)))
    (hxy : (x, y) ∈ adjPairs (lineHalfEdges n l u)) :
    let dx := heStepData n u x
    let dy := heStepData n u y
    dx.1 ≠ dy.1 ∧
    (dx.1 < dy.1 → dx.2.2 = dy.2.1 ∧
      (∀ s, dx.1 < s → s < dy.1 →
        (applySwaps (u.take s) (revList n))[dx.2.2]?.getD n = l ∧
        (u[s]! ≠ dx.2.2 ∧ u[s]! + 1 ≠ dx.2.2))) ∧
    (dy.1 < dx.1 → dy.2.2 = dx.2.1 ∧
      (∀ s, dy.1 < s → s < dx.1 →
        (applySwaps (u.take s) (revList n))[dy.2.2]?.getD n = l ∧
        (u[s]! ≠ dy.2.2 ∧ u[s]! + 1 ≠ dy.2.2))) := by
  rw [adjPairs_mem_iff] at hxy
  rcases hxy with ⟨r, hr, hpair⟩
  have hspec := lineHalfEdgesAux_consec_spec n l hl u (revList n) 0 (2 * r) hr
    hred (revList_mem_lt n) (revList_nodup n)
  rcases hspec with ⟨h1, h2, h3⟩
  dsimp only [Nat.sub_zero] at h3
  rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · dsimp only [heStepData, lineHalfEdges]
    refine ⟨Nat.ne_of_lt h1, fun _ => ⟨h2, h3⟩, fun hlt => absurd hlt (Nat.not_lt_of_gt h1)⟩
  · dsimp only [heStepData, lineHalfEdges]
    refine ⟨Nat.ne_of_gt h1, fun hlt => absurd hlt (Nat.not_lt_of_gt h1), fun _ => ⟨h2, h3⟩⟩

theorem heStepData_allLinePairs_spec (n : Nat) (u : List Nat)
    (hred : IsReducedFor (revList n) u) (x y : Fin (n * (n - 1)))
    (hxy : (x, y) ∈ allLinePairs n u) :
    ∃ l < n,
      let dx := heStepData n u x
      let dy := heStepData n u y
      dx.1 ≠ dy.1 ∧
      (dx.1 < dy.1 → dx.2.2 = dy.2.1 ∧
        (∀ s, dx.1 < s → s < dy.1 →
          (applySwaps (u.take s) (revList n))[dx.2.2]?.getD n = l ∧
          (u[s]! ≠ dx.2.2 ∧ u[s]! + 1 ≠ dx.2.2))) ∧
      (dy.1 < dx.1 → dy.2.2 = dx.2.1 ∧
        (∀ s, dy.1 < s → s < dx.1 →
          (applySwaps (u.take s) (revList n))[dy.2.2]?.getD n = l ∧
          (u[s]! ≠ dy.2.2 ∧ u[s]! + 1 ≠ dy.2.2))) := by
  rw [allLinePairs_mem_iff] at hxy
  rcases hxy with ⟨l, hl, hxy_adj⟩
  exact ⟨l, hl, heStepData_adjPairs_spec n l hl u hred x y hxy_adj⟩


/-! ### Part 3F: Non-crossing exterior matching, braid invariance mod 4, and WordEquiv mod 4 -/

def portBoxX (t0 : Nat) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => t0
  | 2 => t0
  | 4 => t0 + 1
  | 1 => t0 + 2
  | 3 => t0 + 2
  | _ => t0 + 2

def portBoxY (k : Nat) (i : Fin 6) : Nat :=
  match i.val with
  | 0 => k
  | 2 => k + 1
  | 4 => k + 2
  | 1 => k + 2
  | 3 => k + 1
  | _ => k

theorem portBox_eq_portEven (t0 k : Nat) (i : Fin 6) :
    (4 * (portBoxX t0 i : Int), 4 * (portBoxY k i : Int)) =
      ((portEven i).1 + 4 * (t0 : Int), (portEven i).2 + 4 * (k : Int)) := by
  rcases i with ⟨i, hi⟩
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [portBoxX, portBoxY, portEven] <;> omega

theorem ilineFin_ne_self (n : Nat) (hodd : n % 2 = 1) (u : List Nat)
    (hred : IsReducedFor (revList n) u) (x : Fin (n * (n - 1))) :
    ilineFin n u x ≠ x := by
  intro heq
  rcases mem_allLinePairs_of_odd n hodd u hred x with ⟨y, hxy⟩
  have hy := ilineFin_eq_of_mem n u hred x y hxy
  rw [hy] at heq
  rw [heq] at hxy
  rcases heStepData_allLinePairs_spec n u hred x x hxy with ⟨_, _, hne, _⟩
  exact hne rfl

theorem ilineFin_invol (n : Nat) (hodd : n % 2 = 1) (u : List Nat)
    (hred : IsReducedFor (revList n) u) (x : Fin (n * (n - 1))) :
    ilineFin n u (ilineFin n u x) = x := by
  rcases mem_allLinePairs_of_odd n hodd u hred x with ⟨y, hxy⟩
  have h1 := ilineFin_eq_of_mem n u hred x y hxy
  have h2 := ilineFin_eq_of_mem n u hred y x (allLinePairs_symm n u x y hxy)
  rw [h1, h2]

theorem ivertFin_ne_self (n : Nat) (x : Fin (n * (n - 1))) :
    ivertFin n x ≠ x := by
  dsimp [ivertFin]
  intro h
  have := congrArg Fin.val h
  dsimp at this
  by_cases hmod : x.val % 2 = 0
  · simp [hmod] at this
  · simp [hmod] at this; omega

theorem orbitCountDisjoint_braid (n : Nat) (hodd : n % 2 = 1)
    (p q : List Nat) (k : Nat) (hred : IsReducedFor (revList n) (p ++ [k, k + 1, k] ++ q)) :
    let u := p ++ [k, k + 1, k] ++ q
    let v := p ++ [k + 1, k, k + 1] ++ q
    let xs := applySwaps p (revList n)
    have hk : k + 2 < xs.length := braid_hk_lt n p q k hred
    have hlt_xs : ∀ z ∈ xs, z < n := applySwaps_mem_lt p (revList n) (revList_mem_lt n)
    have hnd_xs : xs.Nodup := applySwaps_nodup p (revList n) (revList_nodup n)
    have ha : xs[k]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hb : xs[k + 1]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hc : xs[k + 2]'hk < n := hlt_xs _ (List.getElem_mem _)
    have hab : xs[k]'(by omega) ≠ xs[k + 1]'(by omega) := nodup_getElem_ne hnd_xs (by omega) (by omega) (by omega)
    have hac : xs[k]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    have hbc : xs[k + 1]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    let P := portHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc
    let S : Fin (n * (n - 1)) → Bool := fun x => decide (∃ i : Fin 6, P i = x)
    orbitCountDisjoint (pairingPerm n v) S = orbitCountDisjoint (pairingPerm n u) S := by
  intro u v xs hk hlt_xs hnd_xs ha hb hc hab hac hbc P S
  let pa := decide ((lineHalfEdgesAux n (xs[k]'(by omega)) p (revList n)).length % 2 = 1)
  let pb := decide ((lineHalfEdgesAux n (xs[k + 1]'(by omega)) p (revList n)).length % 2 = 1)
  let pc := decide ((lineHalfEdgesAux n (xs[k + 2]'hk) p (revList n)).length % 2 = 1)
  let τ := tauHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc pa pb pc
  have hconj := braid_ilineFin_conj n hodd p q k hred
  dsimp only at hconj
  have hweq : WordEquiv u v := by
    apply WordEquiv.step
    have : ∀ p0 : List Nat, WordStep (p0 ++ [k, k + 1, k] ++ q) (p0 ++ [k + 1, k, k + 1] ++ q) := by
      intro p0; induction p0 with
      | nil => exact WordStep.braidL k q
      | cons hd tl ih => exact WordStep.congr hd ih
    exact this p
  have hred_v : IsReducedFor (revList n) v := (wordEquiv_isReducedFor hweq).mp hred
  let πu := pairingPerm n u
  let πuInv := fun x => ivertFin n (ilineFin n u x)
  let πv := pairingPerm n v
  let πvInv := fun x => ivertFin n (ilineFin n v x)
  have hu1 : ∀ x, πuInv (πu x) = x := fun x => by
    dsimp [πu, πuInv, pairingPerm]
    rw [ilineFin_invol n hodd u hred, ivertFin_invol]
  have hv1 : ∀ x, πvInv (πv x) = x := fun x => by
    dsimp [πv, πvInv, pairingPerm]
    rw [ilineFin_invol n hodd v hred_v, ivertFin_invol]
  apply orbitCountDisjoint_eq πu πuInv πv πvInv hu1 hv1 S
  · intro x hx
    have hSx_ivert : S (ivertFin n x) = false := by
      rw [Bool.eq_false_iff] at hx ⊢
      intro h; apply hx
      rw [decide_eq_true_eq] at h ⊢
      rcases h with ⟨i, hi⟩
      refine ⟨ivert6 i, ?_⟩
      have h' := congrArg (ivertFin n) hi
      rw [ivertFin_portHE, ivertFin_invol] at h'
      exact h'
    have hτ1 : τ (ivertFin n x) = ivertFin n x := by
      apply tauHE_of_not_port
      intro i hi; apply Bool.eq_false_iff.mp hSx_ivert
      exact decide_eq_true_eq.mpr ⟨i, hi.symm⟩
    have hπv : πv x = τ (πu x) := by
      dsimp [πv, πu, pairingPerm, u, v, xs, pa, pb, pc, τ] at hτ1 ⊢
      rw [hconj, hτ1]
    rw [hπv]
    have hSτ : ∀ z, S (τ z) = S z := by
      intro z
      by_cases hSz : S z = true
      · rw [hSz]
        rcases decide_eq_true_eq.mp hSz with ⟨i, rfl⟩
        dsimp [τ, P]; rw [tauHE_portHE]; exact decide_eq_true_eq.mpr ⟨_, rfl⟩
      · have hzf : S z = false := Bool.eq_false_iff.mpr hSz
        rw [hzf]
        have hτz : τ z = z := by
          apply tauHE_of_not_port
          intro i hi; exact hSz (decide_eq_true_eq.mpr ⟨i, hi.symm⟩)
        rw [hτz, hzf]
    rw [hSτ]
  · intro x hx hπux
    have hSx_ivert : S (ivertFin n x) = false := by
      rw [Bool.eq_false_iff] at hx ⊢
      intro h; apply hx
      rw [decide_eq_true_eq] at h ⊢
      rcases h with ⟨i, hi⟩
      refine ⟨ivert6 i, ?_⟩
      have h' := congrArg (ivertFin n) hi
      rw [ivertFin_portHE, ivertFin_invol] at h'
      exact h'
    have hτ1 : τ (ivertFin n x) = ivertFin n x := by
      apply tauHE_of_not_port
      intro i hi; apply Bool.eq_false_iff.mp hSx_ivert
      exact decide_eq_true_eq.mpr ⟨i, hi.symm⟩
    have hτ2 : τ (πu x) = πu x := by
      apply tauHE_of_not_port
      intro i hi
      exact Bool.eq_false_iff.mp hπux (decide_eq_true_eq.mpr ⟨i, hi.symm⟩)
    dsimp [πv, πu, pairingPerm, u, v, xs, pa, pb, pc, τ] at hτ1 hτ2 ⊢
    rw [hconj, hτ1, hτ2]


theorem firstReturn_eq_iterFun_iff {M : Nat} (π πInv : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (P : Fin M → Bool) (x y : Fin M) (hx : P x = true) :
    firstReturn π P x = y ↔ ∃ k, 0 < k ∧ iterFun π k x = y ∧ P y = true ∧
      (∀ j, 0 < j → j < k → P (iterFun π j x) = false) := by
  rcases firstReturn_spec π πInv h1 P x hx with ⟨k0, hk0_pos, _, hPk0, hmin0, hfr⟩
  constructor
  · intro heq; rw [← heq, hfr]; exact ⟨k0, hk0_pos, rfl, hPk0, hmin0⟩
  · rintro ⟨k, hk_pos, hiter, hPy, hmin⟩
    rw [hfr]
    by_cases hlt : k < k0
    · exact absurd hPy (by rw [← hiter, hmin0 k hk_pos hlt]; decide)
    · by_cases hgt : k0 < k
      · exact absurd hPk0 (by rw [hmin k0 hk0_pos hgt]; decide)
      · have heq : k0 = k := by omega
        rw [heq, hiter]

theorem firstReturn_conj_port {M : Nat} (π πInv π' π'Inv τ : Fin M → Fin M)
    (h1 : ∀ x, πInv (π x) = x) (h1' : ∀ x, π'Inv (π' x) = x)
    (P : Fin M → Bool)
    (hPτ : ∀ x, P (τ x) = P x)
    (hτ_fix : ∀ x, P x = false → τ x = x)
    (hstep_out : ∀ x, P x = false → π' x = τ (π x))
    (x x_start : Fin M) (hx : P x = true) (hx_start : P x_start = true)
    (hstep_in : π' x = τ (π x_start)) :
    firstReturn π' P x = τ (firstReturn π P x_start) := by
  rcases firstReturn_spec π πInv h1 P x_start hx_start with ⟨k0, hk0_pos, _, hPk0, hmin0, hfr0⟩
  rw [hfr0]
  have hiter_rel : ∀ j, 0 < j → j ≤ k0 → iterFun π' j x = τ (iterFun π j x_start) := by
    intro j hj_pos hj_le
    induction j with
    | zero => omega
    | succ j ih =>
      cases j with
      | zero => exact hstep_in
      | succ j' =>
        have ih' := ih (by omega) (by omega)
        have hPj : P (iterFun π (j' + 1) x_start) = false := hmin0 (j' + 1) (by omega) (by omega)
        have hPj' : P (iterFun π' (j' + 1) x) = false := by rw [ih', hPτ, hPj]
        change π' (iterFun π' (j' + 1) x) = τ (π (iterFun π (j' + 1) x_start))
        have hτ_eq : τ (iterFun π (j' + 1) x_start) = iterFun π (j' + 1) x_start := hτ_fix _ hPj
        rw [hstep_out _ hPj', ih', hτ_eq]
  symm
  rw [eq_comm, firstReturn_eq_iterFun_iff π' π'Inv h1' P x _ hx]
  refine ⟨k0, hk0_pos, hiter_rel k0 hk0_pos (Nat.le_refl k0), by rw [hPτ, hPk0], fun j hj1 hj2 => ?_⟩
  rw [hiter_rel j hj1 (Nat.le_of_lt hj2), hPτ]
  exact hmin0 j hj1 hj2

theorem firstReturn_invol_port {M : Nat} (L V : Fin M → Fin M)
    (hL : ∀ x, L (L x) = x) (hV : ∀ x, V (V x) = x)
    (P : Fin M → Bool) (hPV : ∀ x, P (V x) = P x)
    (x : Fin M) (hx : P x = true) :
    firstReturn (fun z => L (V z)) P (V (firstReturn (fun z => L (V z)) P (V x))) = x := by
  let π := fun z => L (V z)
  let πInv := fun z => V (L z)
  have h1 : ∀ z, πInv (π z) = z := fun z => by dsimp [π, πInv]; rw [hL, hV]
  have hVx : P (V x) = true := by rw [hPV, hx]
  rcases firstReturn_spec π πInv h1 P (V x) hVx with ⟨k0, hk0_pos, _, hPk0, hmin0, hfr0⟩
  rw [hfr0]
  -- Reverse walk of length k0 from V (iterFun π k0 (V x)) back to x:
  -- iterFun π r (V (iterFun π k0 (V x))) = V (L (iterFun π (k0 - r) (V x)))? Let's check r = k0:
  -- At r = 1: π (V (iterFun π k0 (V x))) = L (iterFun π k0 (V x)) = V (iterFun π (k0 - 1) (V x))!
  -- By induction on r ≤ k0: iterFun π r (V (iterFun π k0 (V x))) = V (iterFun π (k0 - r) (V x))?
  -- Wait: for r = 1: L (V (V (iterFun π k0 (V x)))) = L (L (V (iterFun π (k0-1) (V x)))) = V (iterFun π (k0-1) (V x))! YES!!
  have hrev : ∀ r, r ≤ k0 → iterFun π r (V (iterFun π k0 (V x))) = V (iterFun π (k0 - r) (V x)) := by
    intro r hr
    induction r with
    | zero => simp [iterFun]
    | succ r ih =>
      have ih' := ih (by omega)
      have hsub : k0 - r = (k0 - (r + 1)) + 1 := by omega
      change π (iterFun π r (V (iterFun π k0 (V x)))) = _
      rw [ih', hsub]
      dsimp [π]
      change L (V (V (L (V (iterFun π (k0 - (r + 1)) (V x)))))) = _
      rw [hV, hL]
  symm
  rw [eq_comm, firstReturn_eq_iterFun_iff π πInv h1 P _ x (by rw [hPV, hPk0])]
  refine ⟨k0, hk0_pos, ?_, hx, fun j hj1 hj2 => ?_⟩
  · rw [hrev k0 (Nat.le_refl k0), Nat.sub_self]; simp [iterFun, hV]
  · rw [hrev j (Nat.le_of_lt hj2), hPV]
    exact hmin0 (k0 - j) (by omega) (by omega)


/-! ### Part 3G: Port step data and grid segment specs -/

theorem heStepDataAux_lt_mem (n : Nat) :
    ∀ (u xs : List Nat) (t : Nat) (x : Fin (n * (n - 1))),
      (heStepDataAux n u xs t x).1 < t + u.length →
      (∀ z ∈ xs, z < n) → xs.Nodup →
      ∃ l < n, x ∈ lineHalfEdgesAux n l u xs := by
  intro u
  induction u with
  | nil => intro xs t x hlt; simp [heStepDataAux] at hlt
  | cons j rest ih =>
    intro xs t x hlt hlt_xs hnd_xs
    dsimp [heStepDataAux] at hlt
    by_cases hj : j + 1 < xs.length
    · simp only [hj, ↓reduceDIte] at hlt
      have ha : xs[j] < n := hlt_xs _ (List.getElem_mem _)
      have hb : xs[j + 1] < n := hlt_xs _ (List.getElem_mem _)
      have hab : xs[j] ≠ xs[j + 1] := nodup_getElem_ne hnd_xs (by omega) hj (by omega)
      have hcond : xs[j] < n ∧ xs[j + 1] < n ∧ xs[j] ≠ xs[j + 1] := ⟨ha, hb, hab⟩
      rw [dite_eq_left hcond] at hlt
      by_cases h1 : x = halfEdgeOf n xs[j] xs[j + 1] ha hb hab
      · refine ⟨xs[j], ha, ?_⟩
        dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte]
        rw [stepHalfEdge_left ha hb hab rfl]; simp [h1]
      · by_cases h2 : x = halfEdgeOf n xs[j + 1] xs[j] hb ha (Ne.symm hab)
        · refine ⟨xs[j + 1], hb, ?_⟩
          dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte]
          rw [stepHalfEdge_right ha hb hab hab rfl]; simp [h2]
        · simp only [h1, h2, ↓reduceIte] at hlt
          have hlt' : (heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 < (t + 1) + rest.length := by
            omega
          rcases ih (swapAdj j xs) (t + 1) x hlt' (applySwaps_mem_lt [j] xs hlt_xs) (swapAdj_nodup j hnd_xs) with ⟨l, hl, hmem⟩
          refine ⟨l, hl, ?_⟩
          dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte]
          cases hs : stepHalfEdge n l xs[j] xs[j + 1] with
          | none => exact hmem
          | some e => exact List.mem_cons_of_mem e hmem
    · simp only [hj, ↓reduceDIte] at hlt
      have hlt' : (heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 < (t + 1) + rest.length := by
        omega
      rcases ih (swapAdj j xs) (t + 1) x hlt' (applySwaps_mem_lt [j] xs hlt_xs) (swapAdj_nodup j hnd_xs) with ⟨l, hl, hmem⟩
      refine ⟨l, hl, ?_⟩
      dsimp [lineHalfEdgesAux]; simp only [hj, ↓reduceDIte]; exact hmem

theorem heStepData_port_vals (n : Nat) (p q : List Nat) (k : Nat)
    (hred : IsReducedFor (revList n) (p ++ [k, k + 1, k] ++ q)) :
    let u := p ++ [k, k + 1, k] ++ q
    let xs := applySwaps p (revList n)
    have hk : k + 2 < xs.length := braid_hk_lt n p q k hred
    have hlt_xs : ∀ z ∈ xs, z < n := applySwaps_mem_lt p (revList n) (revList_mem_lt n)
    have hnd_xs : xs.Nodup := applySwaps_nodup p (revList n) (revList_nodup n)
    have ha : xs[k]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hb : xs[k + 1]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hc : xs[k + 2]'hk < n := hlt_xs _ (List.getElem_mem _)
    have hab : xs[k]'(by omega) ≠ xs[k + 1]'(by omega) := nodup_getElem_ne hnd_xs (by omega) (by omega) (by omega)
    have hac : xs[k]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    have hbc : xs[k + 1]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    let P := portHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc
    let t0 := p.length
    heStepData n u (P 0) = (t0, k, k + 1) ∧
    heStepData n u (P 2) = (t0, k + 1, k) ∧
    heStepData n u (P 1) = (t0 + 1, k + 1, k + 2) ∧
    heStepData n u (P 4) = (t0 + 1, k + 2, k + 1) ∧
    heStepData n u (P 3) = (t0 + 2, k, k + 1) ∧
    heStepData n u (P 5) = (t0 + 2, k + 1, k) := by
  intro u xs hk hlt_xs hnd_xs ha hb hc hab hac hbc P t0
  have hbraid := lineHalfEdgesAux_braid_3 n k xs hk hlt_xs hnd_xs
  dsimp at hbraid
  have hnot_p : ∀ i : Fin 6, ¬((heStepDataAux n p (revList n) 0 (P i)).1 < p.length) := by
    intro i hlt_p
    rcases heStepDataAux_lt_mem n p (revList n) 0 (P i) (by simpa using hlt_p) (revList_mem_lt n) (revList_nodup n) with ⟨l, _, hl_mem⟩
    have hmem_u : P i ∈ lineHalfEdges n l u := by
      dsimp [lineHalfEdges, u]
      rw [List.append_assoc, lineHalfEdgesAux_append]
      exact List.mem_append_left _ hl_mem
    have hmem_braid : ∀ l0, (P i ∈ lineHalfEdgesAux n l0 [k, k + 1, k] xs) → l0 = l := by
      intro l0 hl0
      have hmem_u0 : P i ∈ lineHalfEdges n l0 u := by
        dsimp [lineHalfEdges, u]
        rw [List.append_assoc, lineHalfEdgesAux_append, lineHalfEdgesAux_append]
        exact List.mem_append_right _ (List.mem_append_left _ hl0)
      exact Classical.byContradiction fun hne => lineHalfEdges_disjoint n l0 l u hne hred _ hmem_u0 hmem_u
    have hnodup_check : ∀ l0, P i ∈ lineHalfEdgesAux n l0 [k, k + 1, k] xs → False := by
      intro l0 hl0
      have heq_l := hmem_braid l0 hl0
      rw [← heq_l] at hl_mem
      have hnd_u := lineHalfEdges_nodup n l0 u hred
      have hlu : lineHalfEdges n l0 u = lineHalfEdgesAux n l0 p (revList n) ++
          (lineHalfEdgesAux n l0 [k, k + 1, k] xs ++ lineHalfEdgesAux n l0 q (applySwaps (p ++ [k, k + 1, k]) (revList n))) := by
        dsimp [lineHalfEdges, u]
        rw [List.append_assoc, lineHalfEdgesAux_append, lineHalfEdgesAux_append, applySwaps_append]
      rw [hlu, List.nodup_append] at hnd_u
      exact hnd_u.2.2 _ hl_mem _ (List.mem_append_left _ hl0) rfl
    rcases i with ⟨i, hi⟩
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact hnodup_check (xs[k]'(by omega)) (by dsimp [P]; rw [hbraid.1.1]; exact List.mem_cons_self)
    · exact hnodup_check (xs[k]'(by omega)) (by dsimp [P]; rw [hbraid.1.1]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hnodup_check (xs[k + 1]'(by omega)) (by dsimp [P]; rw [hbraid.2.1.1]; exact List.mem_cons_self)
    · exact hnodup_check (xs[k + 1]'(by omega)) (by dsimp [P]; rw [hbraid.2.1.1]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    · exact hnodup_check (xs[k + 2]'hk) (by dsimp [P]; rw [hbraid.2.2.1.1]; exact List.mem_cons_self)
    · exact hnodup_check (xs[k + 2]'hk) (by dsimp [P]; rw [hbraid.2.2.1.1]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have heq_mid : ∀ i : Fin 6, heStepData n u (P i) = heStepDataAux n ([k, k + 1, k] ++ q) xs t0 (P i) := by
    intro i
    dsimp [heStepData, u]
    rw [List.append_assoc, heStepDataAux_append]
    have hnf : ¬((heStepDataAux n p (revList n) 0 (P i)).1 < 0 + p.length) := by
      simpa using hnot_p i
    simp only [hnf, ↓reduceIte, xs, t0]
    simp
  have h1k : k + 1 < (swapAdj k xs).length := by rw [swapAdj_length]; omega
  have h1k1 : k + 2 < (swapAdj k xs).length := by rw [swapAdj_length]; exact hk
  have h2k : k + 1 < (swapAdj (k + 1) (swapAdj k xs)).length := by rw [swapAdj_length, swapAdj_length]; omega
  have ha1 : (swapAdj k xs)[k + 1]'h1k = xs[k]'(by omega) := swapAdj_getElem_k1 k xs (by omega)
  have hc1 : (swapAdj k xs)[k + 2]'h1k1 = xs[k + 2]'hk := swapAdj_getElem_of_ne k (k + 2) xs hk (by omega) (by omega)
  have hb1 : (swapAdj k xs)[k]'(by omega) = xs[k + 1]'(by omega) := swapAdj_getElem_k k xs (by omega)
  have hb2 : (swapAdj (k + 1) (swapAdj k xs))[k]'(by omega) = xs[k + 1]'(by omega) := by
    rw [swapAdj_getElem_of_ne (k + 1) k (swapAdj k xs) (by rw [swapAdj_length]; omega) (by omega) (by omega)]; exact hb1
  have hc2 : (swapAdj (k + 1) (swapAdj k xs))[k + 1]'h2k = xs[k + 2]'hk := by
    rw [swapAdj_getElem_k (k + 1) (swapAdj k xs) h1k1]; exact hc1
  have hP0 : P 0 = halfEdgeOf n xs[k] xs[k + 1] ha hb hab := rfl
  have hP1 : P 1 = halfEdgeOf n xs[k] xs[k + 2] ha hc hac := rfl
  have hP2 : P 2 = halfEdgeOf n xs[k + 1] xs[k] hb ha hab.symm := rfl
  have hP3 : P 3 = halfEdgeOf n xs[k + 1] xs[k + 2] hb hc hbc := rfl
  have hP4 : P 4 = halfEdgeOf n xs[k + 2] xs[k] hc ha hac.symm := rfl
  have hP5 : P 5 = halfEdgeOf n xs[k + 2] xs[k + 1] hc hb hbc.symm := rfl
  have hP_inj : ∀ i j : Fin 6, P i = P j → i = j := portHE_inj n _ _ _ ha hb hc hab hac hbc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq_mid 0]
    dsimp [heStepDataAux]; simp only [show k + 1 < xs.length by omega, ↓reduceDIte]
    rw [dite_eq_left ⟨ha, hb, hab⟩, ← hP0, if_pos rfl]
  · rw [heq_mid 2]
    dsimp [heStepDataAux]; simp only [show k + 1 < xs.length by omega, ↓reduceDIte]
    rw [dite_eq_left ⟨ha, hb, hab⟩, ← hP0, ← hP2, if_neg (fun e => by have := hP_inj 2 0 e; contradiction), if_pos rfl]
  · rw [heq_mid 1]
    dsimp [heStepDataAux]; simp only [show k + 1 < xs.length by omega, h1k1, ↓reduceDIte]
    rw [dite_eq_left ⟨ha, hb, hab⟩, ← hP0, ← hP2,
        if_neg (fun e => by have := hP_inj 1 0 e; contradiction),
        if_neg (fun e => by have := hP_inj 1 2 e; contradiction)]
    rw [dite_eq_left (by simp only [ha1, hc1]; exact ⟨ha, hc, hac⟩)]
    rw [halfEdgeOf_congr (hl2 := ha) (hd2 := hc) (h2 := hac) ha1 hc1, ← hP1, if_pos rfl]
  · rw [heq_mid 4]
    dsimp [heStepDataAux]; simp only [show k + 1 < xs.length by omega, h1k1, ↓reduceDIte]
    rw [dite_eq_left ⟨ha, hb, hab⟩, ← hP0, ← hP2,
        if_neg (fun e => by have := hP_inj 4 0 e; contradiction),
        if_neg (fun e => by have := hP_inj 4 2 e; contradiction)]
    rw [dite_eq_left (by simp only [ha1, hc1]; exact ⟨ha, hc, hac⟩)]
    rw [halfEdgeOf_congr (hl2 := ha) (hd2 := hc) (h2 := hac) ha1 hc1, ← hP1,
        if_neg (fun e => by have := hP_inj 4 1 e; contradiction)]
    rw [halfEdgeOf_congr (hl2 := hc) (hd2 := ha) (h2 := hac.symm) hc1 ha1, ← hP4, if_pos rfl]
  · rw [heq_mid 3]
    dsimp [heStepDataAux]; simp only [show k + 1 < xs.length by omega, h1k1, h2k, ↓reduceDIte]
    rw [dite_eq_left ⟨ha, hb, hab⟩, ← hP0, ← hP2,
        if_neg (fun e => by have := hP_inj 3 0 e; contradiction),
        if_neg (fun e => by have := hP_inj 3 2 e; contradiction)]
    rw [dite_eq_left (by simp only [ha1, hc1]; exact ⟨ha, hc, hac⟩)]
    rw [halfEdgeOf_congr (hl2 := ha) (hd2 := hc) (h2 := hac) ha1 hc1, ← hP1,
        if_neg (fun e => by have := hP_inj 3 1 e; contradiction)]
    rw [halfEdgeOf_congr (hl2 := hc) (hd2 := ha) (h2 := hac.symm) hc1 ha1, ← hP4,
        if_neg (fun e => by have := hP_inj 3 4 e; contradiction)]
    rw [dite_eq_left (by simp only [hb2, hc2]; exact ⟨hb, hc, hbc⟩)]
    rw [halfEdgeOf_congr (hl2 := hb) (hd2 := hc) (h2 := hbc) hb2 hc2, ← hP3, if_pos rfl]
  · rw [heq_mid 5]
    dsimp [heStepDataAux]; simp only [show k + 1 < xs.length by omega, h1k1, h2k, ↓reduceDIte]
    rw [dite_eq_left ⟨ha, hb, hab⟩, ← hP0, ← hP2,
        if_neg (fun e => by have := hP_inj 5 0 e; contradiction),
        if_neg (fun e => by have := hP_inj 5 2 e; contradiction)]
    rw [dite_eq_left (by simp only [ha1, hc1]; exact ⟨ha, hc, hac⟩)]
    rw [halfEdgeOf_congr (hl2 := ha) (hd2 := hc) (h2 := hac) ha1 hc1, ← hP1,
        if_neg (fun e => by have := hP_inj 5 1 e; contradiction)]
    rw [halfEdgeOf_congr (hl2 := hc) (hd2 := ha) (h2 := hac.symm) hc1 ha1, ← hP4,
        if_neg (fun e => by have := hP_inj 5 4 e; contradiction)]
    rw [dite_eq_left (by simp only [hb2, hc2]; exact ⟨hb, hc, hbc⟩)]
    rw [halfEdgeOf_congr (hl2 := hb) (hd2 := hc) (h2 := hbc) hb2 hc2, ← hP3,
        if_neg (fun e => by have := hP_inj 5 3 e; contradiction)]
    rw [halfEdgeOf_congr (hl2 := hc) (hd2 := hb) (h2 := hbc.symm) hc2 hb2, ← hP5, if_pos rfl]


/-! ### Part 3H: Exterior walk Jordan contradiction, braid mod 4, and WordEquiv mod 4 -/

theorem stepsDirCount_mem_spec (dx dy : Int) (dir : GridDir) :
    ∀ (m : Nat) (x y : Int) (s : GridStep),
      s ∈ stepsDirCount dx dy dir x y m →
      ∃ j : Nat, j < m ∧ s = ⟨x + j * dx, y + j * dy, dir⟩ := by
  intro m
  induction m with
  | zero => intro x y s hs; cases hs
  | succ m ih =>
    intro x y s hs
    dsimp [stepsDirCount] at hs
    rcases List.mem_cons.mp hs with rfl | hrest
    · exact ⟨0, Nat.zero_lt_succ m, by simp⟩
    · rcases ih (x + dx) (y + dy) s hrest with ⟨j, hj, rfl⟩
      refine ⟨j + 1, by omega, ?_⟩
      congr 1
      · have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]; omega
      · have : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
        rw [this, Int.add_mul, Int.one_mul]; omega

theorem stepsHoriz_mem_spec (x1 x2 y : Int) (hx1 : x1 % 2 = 0) (hx2 : x2 % 2 = 0) (hy : y % 2 = 0)
    (s : GridStep) (hs : s ∈ stepsHoriz x1 x2 y) :
    s.x % 2 = 0 ∧ s.y % 2 = 0 ∧ s.isHoriz = true ∧ s.mid.2 = y ∧
    min x1 x2 < s.mid.1 ∧ s.mid.1 < max x1 x2 := by
  dsimp [stepsHoriz] at hs
  split at hs
  · next hle =>
    rcases stepsDirCount_mem_spec 2 0 .east _ x1 y s hs with ⟨j, hj, rfl⟩
    have hj_nat : 2 * j + 1 < (x2 - x1).toNat := Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le (x2 - x1).toNat 2)
    have hj_int : ((2 * j + 1 : Nat) : Int) < ((x2 - x1).toNat : Int) := Int.ofNat_lt.mpr hj_nat
    have hj_lt : 2 * (j : Int) < x2 - x1 := by omega
    simp [GridStep.isHoriz, GridStep.mid]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · next hgt =>
    rcases stepsDirCount_mem_spec (-2) 0 .west _ x1 y s hs with ⟨j, hj, rfl⟩
    have hj_nat : 2 * j + 1 < (x1 - x2).toNat := Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le (x1 - x2).toNat 2)
    have hj_int : ((2 * j + 1 : Nat) : Int) < ((x1 - x2).toNat : Int) := Int.ofNat_lt.mpr hj_nat
    have hj_lt : 2 * (j : Int) < x1 - x2 := by omega
    simp [GridStep.isHoriz, GridStep.mid]
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem stepsVert_mem_spec (x y1 y2 : Int) (hx : x % 2 = 0) (hy1 : y1 % 2 = 0) (hy2 : y2 % 2 = 0)
    (s : GridStep) (hs : s ∈ stepsVert x y1 y2) :
    s.x % 2 = 0 ∧ s.y % 2 = 0 ∧ s.isHoriz = false ∧ s.mid.1 = x ∧
    min y1 y2 < s.mid.2 ∧ s.mid.2 < max y1 y2 := by
  dsimp [stepsVert] at hs
  split at hs
  · next hle =>
    rcases stepsDirCount_mem_spec 0 2 .north _ x y1 s hs with ⟨j, hj, rfl⟩
    have hj_nat : 2 * j + 1 < (y2 - y1).toNat := Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le (y2 - y1).toNat 2)
    have hj_int : ((2 * j + 1 : Nat) : Int) < ((y2 - y1).toNat : Int) := Int.ofNat_lt.mpr hj_nat
    have hj_lt : 2 * (j : Int) < y2 - y1 := by omega
    simp [GridStep.isHoriz, GridStep.mid]
    refine ⟨by omega, by omega, by omega, by omega⟩
  · next hgt =>
    rcases stepsDirCount_mem_spec 0 (-2) .south _ x y1 s hs with ⟨j, hj, rfl⟩
    have hj_nat : 2 * j + 1 < (y1 - y2).toNat := Nat.lt_of_lt_of_le (by omega) (Nat.mul_div_le (y1 - y2).toNat 2)
    have hj_int : ((2 * j + 1 : Nat) : Int) < ((y1 - y2).toNat : Int) := Int.ofNat_lt.mpr hj_nat
    have hj_lt : 2 * (j : Int) < y1 - y2 := by omega
    simp [GridStep.isHoriz, GridStep.mid]
    refine ⟨by omega, by omega, by omega, by omega⟩

theorem stepsHoriz_endpoints (x1 x2 y : Int) (hx1 : x1 % 2 = 0) (hx2 : x2 % 2 = 0) (hne : x1 ≠ x2) :
    stepsHoriz x1 x2 y ≠ [] ∧
    (stepsHoriz x1 x2 y).head!.src = (x1, y) ∧
    (stepsHoriz x1 x2 y).getLast!.dst = (x2, y) := by
  dsimp [stepsHoriz]
  split
  · next hle =>
    have hpos : 0 < (x2 - x1).toNat / 2 := by omega
    have hne' : stepsDirCount 2 0 .east x1 y ((x2 - x1).toNat / 2) ≠ [] := by
      cases hk : (x2 - x1).toNat / 2 with
      | zero => omega
      | succ k => simp [stepsDirCount]
    refine ⟨hne', stepsDirCount_head hpos, ?_⟩
    rw [stepsDirCount_last 2 0 .east (fun _ _ => by simp [GridStep.dst]) _ _ _ hpos]
    have hmul := Nat.mul_div_cancel' (show 2 ∣ (x2 - x1).toNat by omega)
    apply Prod.ext <;> omega
  · next hgt =>
    have hpos : 0 < (x1 - x2).toNat / 2 := by omega
    have hne' : stepsDirCount (-2) 0 .west x1 y ((x1 - x2).toNat / 2) ≠ [] := by
      cases hk : (x1 - x2).toNat / 2 with
      | zero => omega
      | succ k => simp [stepsDirCount]
    refine ⟨hne', stepsDirCount_head hpos, ?_⟩
    rw [stepsDirCount_last (-2) 0 .west (fun _ _ => by simp [GridStep.dst]; omega) _ _ _ hpos]
    have hmul := Nat.mul_div_cancel' (show 2 ∣ (x1 - x2).toNat by omega)
    apply Prod.ext <;> omega

theorem stepsVert_endpoints (x y1 y2 : Int) (hy1 : y1 % 2 = 0) (hy2 : y2 % 2 = 0) (hne : y1 ≠ y2) :
    stepsVert x y1 y2 ≠ [] ∧
    (stepsVert x y1 y2).head!.src = (x, y1) ∧
    (stepsVert x y1 y2).getLast!.dst = (x, y2) := by
  dsimp [stepsVert]
  split
  · next hle =>
    have hpos : 0 < (y2 - y1).toNat / 2 := by omega
    have hne' : stepsDirCount 0 2 .north x y1 ((y2 - y1).toNat / 2) ≠ [] := by
      cases hk : (y2 - y1).toNat / 2 with
      | zero => omega
      | succ k => simp [stepsDirCount]
    refine ⟨hne', stepsDirCount_head hpos, ?_⟩
    rw [stepsDirCount_last 0 2 .north (fun _ _ => by simp [GridStep.dst]) _ _ _ hpos]
    have hmul := Nat.mul_div_cancel' (show 2 ∣ (y2 - y1).toNat by omega)
    apply Prod.ext <;> omega
  · next hgt =>
    have hpos : 0 < (y1 - y2).toNat / 2 := by omega
    have hne' : stepsDirCount 0 (-2) .south x y1 ((y1 - y2).toNat / 2) ≠ [] := by
      cases hk : (y1 - y2).toNat / 2 with
      | zero => omega
      | succ k => simp [stepsDirCount]
    refine ⟨hne', stepsDirCount_head hpos, ?_⟩
    rw [stepsDirCount_last 0 (-2) .south (fun _ _ => by simp [GridStep.dst]; omega) _ _ _ hpos]
    have hmul := Nat.mul_div_cancel' (show 2 ∣ (y1 - y2).toNat by omega)
    apply Prod.ext <;> omega


theorem port_partner_outside (n : Nat) (hodd : n % 2 = 1) (p q : List Nat) (k : Nat)
    (hred : IsReducedFor (revList n) (p ++ [k, k + 1, k] ++ q))
    (hpa : decide ((lineHalfEdgesAux n ((applySwaps p (revList n))[k]'(by have := braid_hk_lt n p q k hred; omega)) p (revList n)).length % 2 = 1) = true)
    (hpb : decide ((lineHalfEdgesAux n ((applySwaps p (revList n))[k + 1]'(by have := braid_hk_lt n p q k hred; omega)) p (revList n)).length % 2 = 1) = true)
    (hpc : decide ((lineHalfEdgesAux n ((applySwaps p (revList n))[k + 2]'(braid_hk_lt n p q k hred)) p (revList n)).length % 2 = 1) = true) :
    let u := p ++ [k, k + 1, k] ++ q
    let xs := applySwaps p (revList n)
    have hk : k + 2 < xs.length := braid_hk_lt n p q k hred
    have hlt_xs : ∀ z ∈ xs, z < n := applySwaps_mem_lt p (revList n) (revList_mem_lt n)
    have hnd_xs : xs.Nodup := applySwaps_nodup p (revList n) (revList_nodup n)
    have ha : xs[k]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hb : xs[k + 1]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hc : xs[k + 2]'hk < n := hlt_xs _ (List.getElem_mem _)
    have hab : xs[k]'(by omega) ≠ xs[k + 1]'(by omega) := nodup_getElem_ne hnd_xs (by omega) (by omega) (by omega)
    have hac : xs[k]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    have hbc : xs[k + 1]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    let P := portHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc
    let t0 := p.length
    (∀ i : Fin 6, i = 0 ∨ i = 2 ∨ i = 4 → (heStepData n u (ilineFin n u (P i))).1 < t0) ∧
    (∀ i : Fin 6, i = 1 ∨ i = 3 ∨ i = 5 → t0 + 3 ≤ (heStepData n u (ilineFin n u (P i))).1) := by
  intro u xs hk hlt_xs hnd_xs ha hb hc hab hac hbc P t0
  have hbraid := lineHalfEdgesAux_braid_3 n k xs hk hlt_xs hnd_xs
  dsimp at hbraid
  have hlen_a : (lineHalfEdgesAux n (xs[k]'(by omega)) p (revList n)).length % 2 = 1 := of_decide_eq_true hpa
  have hlen_b : (lineHalfEdgesAux n (xs[k + 1]'(by omega)) p (revList n)).length % 2 = 1 := of_decide_eq_true hpb
  have hlen_c : (lineHalfEdgesAux n (xs[k + 2]'hk) p (revList n)).length % 2 = 1 := of_decide_eq_true hpc
  have hlu : ∀ l, lineHalfEdges n l u = lineHalfEdgesAux n l p (revList n) ++
      lineHalfEdgesAux n l [k, k + 1, k] xs ++
      lineHalfEdgesAux n l q (applySwaps (p ++ [k, k + 1, k]) (revList n)) := by
    intro l; dsimp [lineHalfEdges, u, xs]
    rw [List.append_assoc, lineHalfEdgesAux_append, lineHalfEdgesAux_append, ← applySwaps_append, ← List.append_assoc]
  have hp_lt : ∀ l y, y ∈ lineHalfEdgesAux n l p (revList n) → (heStepData n u y).1 < t0 := by
    intro l y hy
    have hlt := heStepDataAux_lt n l p (revList n) 0 y hy
    have hlt_p : (heStepDataAux n p (revList n) 0 y).1 < 0 + p.length := hlt.2
    dsimp [heStepData, u]
    rw [List.append_assoc, heStepDataAux_append]
    simp only [hlt_p, ↓reduceIte]; dsimp [t0]; omega
  have hq_ge : ∀ l (hl : l < n) y, y ∈ lineHalfEdgesAux n l q (applySwaps (p ++ [k, k + 1, k]) (revList n)) →
      t0 + 3 ≤ (heStepData n u y).1 := by
    intro l hl y hy
    have hnd_u := lineHalfEdges_nodup n l u hred
    have hnot_p : ¬((heStepDataAux n p (revList n) 0 y).1 < p.length) := by
      intro hlt
      rcases heStepDataAux_lt_mem n p (revList n) 0 y (by simpa using hlt) (revList_mem_lt n) (revList_nodup n) with ⟨l', _, hl'⟩
      have hy_u : y ∈ lineHalfEdges n l u := by
        rw [hlu l]; exact List.mem_append_right _ hy
      have hy_u' : y ∈ lineHalfEdges n l' u := by
        rw [hlu l']; exact List.mem_append_left _ (List.mem_append_left _ hl')
      have heq_l : l = l' := Classical.byContradiction fun hne => lineHalfEdges_disjoint n l l' u hne hred y hy_u hy_u'
      subst heq_l
      rw [hlu l, List.append_assoc, List.nodup_append] at hnd_u
      exact hnd_u.2.2 y hl' y (List.mem_append_right _ hy) rfl
    have hnot_m : ¬((heStepDataAux n [k, k + 1, k] xs p.length y).1 < p.length + 3) := by
      intro hlt
      rcases heStepDataAux_lt_mem n [k, k + 1, k] xs p.length y (by simpa [List.length] using hlt) hlt_xs hnd_xs with ⟨l', _, hl'⟩
      have hy_u : y ∈ lineHalfEdges n l u := by
        rw [hlu l]; exact List.mem_append_right _ hy
      have hy_u' : y ∈ lineHalfEdges n l' u := by
        rw [hlu l']; exact List.mem_append_left _ (List.mem_append_right _ hl')
      have heq_l : l = l' := Classical.byContradiction fun hne => lineHalfEdges_disjoint n l l' u hne hred y hy_u hy_u'
      subst heq_l
      rw [hlu l, List.nodup_append] at hnd_u
      have hnd_r := hnd_u.2.1
      -- Actually, simpler: y ∈ q and y ∈ [k,k+1,k] contradicts nodup of (p ++ [k,k+1,k]) ++ q!
      have hnd_pq := lineHalfEdges_nodup n l u hred
      rw [hlu l, List.nodup_append] at hnd_pq
      exact hnd_pq.2.2 y (List.mem_append_right _ hl') y hy rfl
    dsimp [heStepData, u]
    rw [List.append_assoc, heStepDataAux_append]
    have hnf1 : ¬((heStepDataAux n p (revList n) 0 y).1 < 0 + p.length) := by simpa using hnot_p
    rw [if_neg hnf1, Nat.zero_add]
    rw [heStepDataAux_append]
    have hnf2 : ¬((heStepDataAux n [k, k + 1, k] xs p.length y).1 < p.length + [k, k + 1, k].length) := by
      simpa [List.length] using hnot_m
    rw [if_neg hnf2]
    have hlt_q := heStepDataAux_lt n l q (applySwaps [k, k + 1, k] xs) (p.length + [k, k + 1, k].length) y (by
      dsimp [xs]; rw [← applySwaps_append]; exact hy)
    have h1 := hlt_q.1; simp only [List.length_cons, List.length_nil] at h1; dsimp [t0, xs] at h1 ⊢; omega
  -- Helper: in pref ++ [e0, e1] ++ suf with pref.length % 2 = 1 and full length even,
  -- e0 is paired with pref.getLast!, and e1 is paired with suf.head!
  have hadj_odd : ∀ {α : Type} [DecidableEq α] (pref suf : List α) (e0 e1 : α),
      (pref ++ [e0, e1] ++ suf).length % 2 = 0 →
      pref.length % 2 = 1 →
      (∃ x ∈ pref, (x, e0) ∈ adjPairs (pref ++ [e0, e1] ++ suf)) ∧
      (∃ y ∈ suf, (e1, y) ∈ adjPairs (pref ++ [e0, e1] ++ suf)) := by
    intro α _ pref suf e0 e1 hlen hp_odd
    have hs_odd : suf.length % 2 = 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
    have hp_ne : pref ≠ [] := by intro h; rw [h] at hp_odd; simp at hp_odd
    have hs_ne : suf ≠ [] := by intro h; rw [h] at hs_odd; simp at hs_odd
    have hp_len : 0 < pref.length := by cases pref <;> simp_all
    have hs_len : 0 < suf.length := by cases suf <;> simp_all
    constructor
    · refine ⟨pref[pref.length - 1]'(by omega), List.getElem_mem _, ?_⟩
      rw [adjPairs_mem_iff]
      refine ⟨pref.length / 2, ?_, Or.inl ⟨?_, ?_⟩⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have hidx : 2 * (pref.length / 2) = pref.length - 1 := by omega
        simp [hidx, List.getElem_append_left (show pref.length - 1 < pref.length by omega)]
      · have hidx : 2 * (pref.length / 2) + 1 = pref.length := by omega
        simp [hidx, List.getElem_append_right (Nat.le_refl pref.length)]
    · refine ⟨suf[0]'hs_len, List.getElem_mem _, ?_⟩
      rw [adjPairs_mem_iff]
      refine ⟨pref.length / 2 + 1, ?_, Or.inl ⟨?_, ?_⟩⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have hidx : 2 * (pref.length / 2 + 1) = pref.length + 1 := by omega
        simp only [hidx, List.append_assoc, List.getElem_append_right (show pref.length ≤ pref.length + 1 by omega),
          show pref.length + 1 - pref.length = 1 by omega]; rfl
      · have hidx : 2 * (pref.length / 2 + 1) + 1 = pref.length + 2 := by omega
        simp only [hidx, List.append_assoc, List.getElem_append_right (show pref.length ≤ pref.length + 2 by omega),
          show pref.length + 2 - pref.length = 2 by omega]; rfl
  have ha_pair := hadj_odd (lineHalfEdgesAux n xs[k] p (revList n))
    (lineHalfEdgesAux n xs[k] q (applySwaps (p ++ [k, k + 1, k]) (revList n))) (P 0) (P 1)
    (by have := lineHalfEdges_length n xs[k] u ha hred; rw [hlu, hbraid.1.1] at this; dsimp [P]; rw [this]; omega)
    hlen_a
  have hb_pair := hadj_odd (lineHalfEdgesAux n xs[k + 1] p (revList n))
    (lineHalfEdgesAux n xs[k + 1] q (applySwaps (p ++ [k, k + 1, k]) (revList n))) (P 2) (P 3)
    (by have := lineHalfEdges_length n xs[k + 1] u hb hred; rw [hlu, hbraid.2.1.1] at this; dsimp [P]; rw [this]; omega)
    hlen_b
  have hc_pair := hadj_odd (lineHalfEdgesAux n xs[k + 2] p (revList n))
    (lineHalfEdgesAux n xs[k + 2] q (applySwaps (p ++ [k, k + 1, k]) (revList n))) (P 4) (P 5)
    (by have := lineHalfEdges_length n xs[k + 2] u hc hred; rw [hlu, hbraid.2.2.1.1] at this; dsimp [P]; rw [this]; omega)
    hlen_c
  constructor
  · intro i hi
    rcases hi with rfl | rfl | rfl
    · rcases ha_pair.1 with ⟨y, hy, hadj⟩
      have hadj' : (y, P 0) ∈ adjPairs (lineHalfEdges n xs[k] u) := by
        rw [hlu, hbraid.1.1]; exact hadj
      have hmem : (P 0, y) ∈ allLinePairs n u :=
        allLinePairs_symm n u y (P 0) ((allLinePairs_mem_iff n u y (P 0)).mpr ⟨xs[k], ha, hadj'⟩)
      rw [ilineFin_eq_of_mem n u hred (P 0) y hmem]
      exact hp_lt _ y hy
    · rcases hb_pair.1 with ⟨y, hy, hadj⟩
      have hadj' : (y, P 2) ∈ adjPairs (lineHalfEdges n xs[k + 1] u) := by
        rw [hlu, hbraid.2.1.1]; exact hadj
      have hmem : (P 2, y) ∈ allLinePairs n u :=
        allLinePairs_symm n u y (P 2) ((allLinePairs_mem_iff n u y (P 2)).mpr ⟨xs[k + 1], hb, hadj'⟩)
      rw [ilineFin_eq_of_mem n u hred (P 2) y hmem]
      exact hp_lt _ y hy
    · rcases hc_pair.1 with ⟨y, hy, hadj⟩
      have hadj' : (y, P 4) ∈ adjPairs (lineHalfEdges n xs[k + 2] u) := by
        rw [hlu, hbraid.2.2.1.1]; exact hadj
      have hmem : (P 4, y) ∈ allLinePairs n u :=
        allLinePairs_symm n u y (P 4) ((allLinePairs_mem_iff n u y (P 4)).mpr ⟨xs[k + 2], hc, hadj'⟩)
      rw [ilineFin_eq_of_mem n u hred (P 4) y hmem]
      exact hp_lt _ y hy
  · intro i hi
    rcases hi with rfl | rfl | rfl
    · rcases ha_pair.2 with ⟨y, hy, hadj⟩
      have hadj' : (P 1, y) ∈ adjPairs (lineHalfEdges n xs[k] u) := by
        rw [hlu, hbraid.1.1]; exact hadj
      have hmem : (P 1, y) ∈ allLinePairs n u :=
        (allLinePairs_mem_iff n u (P 1) y).mpr ⟨xs[k], ha, hadj'⟩
      rw [ilineFin_eq_of_mem n u hred (P 1) y hmem]
      exact hq_ge _ ha y hy
    · rcases hb_pair.2 with ⟨y, hy, hadj⟩
      have hadj' : (P 3, y) ∈ adjPairs (lineHalfEdges n xs[k + 1] u) := by
        rw [hlu, hbraid.2.1.1]; exact hadj
      have hmem : (P 3, y) ∈ allLinePairs n u :=
        (allLinePairs_mem_iff n u (P 3) y).mpr ⟨xs[k + 1], hb, hadj'⟩
      rw [ilineFin_eq_of_mem n u hred (P 3) y hmem]
      exact hq_ge _ hb y hy
    · rcases hc_pair.2 with ⟨y, hy, hadj⟩
      have hadj' : (P 5, y) ∈ adjPairs (lineHalfEdges n xs[k + 2] u) := by
        rw [hlu, hbraid.2.2.1.1]; exact hadj
      have hmem : (P 5, y) ∈ allLinePairs n u :=
        (allLinePairs_mem_iff n u (P 5) y).mpr ⟨xs[k + 2], hc, hadj'⟩
      rw [ilineFin_eq_of_mem n u hred (P 5) y hmem]
      exact hq_ge _ hc y hy


theorem boxWalkEven0_s_mid_bounds (a b : Fin 6) (s : GridStep) (hs : s ∈ boxWalkEven0 a b) :
    s.x % 2 = 0 ∧ s.y % 2 = 0 ∧
    1 ≤ s.mid.1 ∧ s.mid.1 ≤ 7 ∧ 0 ≤ s.mid.2 ∧ s.mid.2 ≤ 8 ∧
    (s.mid.2 = 7 → 4 ≤ s.mid.1) ∧ (s.mid.2 = 8 → 5 ≤ s.mid.1) := by
  have hall : (List.finRange 6).all (fun a0 =>
      (List.finRange 6).all (fun b0 =>
        (boxWalkEven0 a0 b0).all (fun s0 =>
          decide (s0.x % 2 = 0) && decide (s0.y % 2 = 0) &&
          decide (1 ≤ s0.mid.1) && decide (s0.mid.1 ≤ 7) &&
          decide (0 ≤ s0.mid.2) && decide (s0.mid.2 ≤ 8) &&
          (if s0.mid.2 == 7 then decide (4 ≤ s0.mid.1) else true) &&
          (if s0.mid.2 == 8 then decide (5 ≤ s0.mid.1) else true)))) = true := by decide
  rw [List.all_eq_true] at hall
  have ha := hall a (List.mem_finRange a)
  rw [List.all_eq_true] at ha
  have hb := ha b (List.mem_finRange b)
  rw [List.all_eq_true] at hb
  have hs0 := hb s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs0
  refine ⟨hs0.1.1.1.1.1.1.1, hs0.1.1.1.1.1.1.2, hs0.1.1.1.1.1.2, hs0.1.1.1.1.2,
    hs0.1.1.1.2, hs0.1.1.2, ?_, ?_⟩
  · intro h7; have := hs0.1.2; simp [h7] at this; exact this
  · intro h8; have := hs0.2; simp [h8] at this; exact this

theorem heStepDataAux_ge (n : Nat) :
    ∀ (u xs : List Nat) (t : Nat) (x : Fin (n * (n - 1))),
      t ≤ (heStepDataAux n u xs t x).1 := by
  intro u
  induction u with
  | nil => intro xs t x; exact Nat.le_refl _
  | cons j rest ih =>
    intro xs t x
    dsimp [heStepDataAux]
    split
    · split
      · split
        · exact Nat.le_refl _
        · split
          · exact Nat.le_refl _
          · exact Nat.le_trans (Nat.le_succ t) (ih _ _ _)
      · exact Nat.le_trans (Nat.le_succ t) (ih _ _ _)
    · exact Nat.le_trans (Nat.le_succ t) (ih _ _ _)

theorem heStepDataAux_fst_eq_iff (n : Nat) :
    ∀ (u xs : List Nat) (t : Nat) (x y : Fin (n * (n - 1))),
      (heStepDataAux n u xs t x).1 < t + u.length →
      (heStepDataAux n u xs t x).1 = (heStepDataAux n u xs t y).1 →
      y = x ∨ y = ivertFin n x := by
  intro u
  induction u with
  | nil => intro xs t x y hlt; simp [heStepDataAux] at hlt
  | cons j rest ih =>
    intro xs t x y hlt heq
    by_cases hj : j + 1 < xs.length
    · by_cases hcond : xs[j] < n ∧ xs[j + 1] < n ∧ xs[j] ≠ xs[j + 1]
      · have h_heA : ∀ z, z = halfEdgeOf n xs[j] xs[j + 1] hcond.1 hcond.2.1 hcond.2.2 →
            (heStepDataAux n (j :: rest) xs t z).1 = t := fun z hz => by
          dsimp [heStepDataAux]; simp [hj, hcond, hz]
        have h_heB : ∀ z, z = halfEdgeOf n xs[j + 1] xs[j] hcond.2.1 hcond.1 (Ne.symm hcond.2.2) →
            (heStepDataAux n (j :: rest) xs t z).1 = t := fun z hz => by
          have hne : halfEdgeOf n xs[j + 1] xs[j] hcond.2.1 hcond.1 (Ne.symm hcond.2.2) ≠
              halfEdgeOf n xs[j] xs[j + 1] hcond.1 hcond.2.1 hcond.2.2 := by
            intro h; exact hcond.2.2 (halfEdgeOf_inj h).1.symm
          dsimp [heStepDataAux]; simp [hj, hcond, hz, hne]
        have h_other : ∀ z,
            z ≠ halfEdgeOf n xs[j] xs[j + 1] hcond.1 hcond.2.1 hcond.2.2 →
            z ≠ halfEdgeOf n xs[j + 1] xs[j] hcond.2.1 hcond.1 (Ne.symm hcond.2.2) →
            (heStepDataAux n (j :: rest) xs t z).1 = (heStepDataAux n rest (swapAdj j xs) (t + 1) z).1 :=
          fun z h1 h2 => by dsimp [heStepDataAux]; simp [hj, hcond, h1, h2]
        by_cases hx1 : x = halfEdgeOf n xs[j] xs[j + 1] hcond.1 hcond.2.1 hcond.2.2
        · rw [h_heA x hx1] at heq
          by_cases hy1 : y = halfEdgeOf n xs[j] xs[j + 1] hcond.1 hcond.2.1 hcond.2.2
          · exact Or.inl (hy1.trans hx1.symm)
          · by_cases hy2 : y = halfEdgeOf n xs[j + 1] xs[j] hcond.2.1 hcond.1 (Ne.symm hcond.2.2)
            · right; rw [hx1, ivertFin_halfEdgeOf]; exact hy2
            · rw [h_other y hy1 hy2] at heq
              have hge := heStepDataAux_ge n rest (swapAdj j xs) (t + 1) y
              omega
        · by_cases hx2 : x = halfEdgeOf n xs[j + 1] xs[j] hcond.2.1 hcond.1 (Ne.symm hcond.2.2)
          · rw [h_heB x hx2] at heq
            by_cases hy1 : y = halfEdgeOf n xs[j] xs[j + 1] hcond.1 hcond.2.1 hcond.2.2
            · right; rw [hx2, ivertFin_halfEdgeOf]; exact hy1
            · by_cases hy2 : y = halfEdgeOf n xs[j + 1] xs[j] hcond.2.1 hcond.1 (Ne.symm hcond.2.2)
              · exact Or.inl (hy2.trans hx2.symm)
              · rw [h_other y hy1 hy2] at heq
                have hge := heStepDataAux_ge n rest (swapAdj j xs) (t + 1) y
                omega
          · rw [h_other x hx1 hx2] at hlt heq
            have hge := heStepDataAux_ge n rest (swapAdj j xs) (t + 1) x
            by_cases hy1 : y = halfEdgeOf n xs[j] xs[j + 1] hcond.1 hcond.2.1 hcond.2.2
            · rw [h_heA y hy1] at heq; omega
            · by_cases hy2 : y = halfEdgeOf n xs[j + 1] xs[j] hcond.2.1 hcond.1 (Ne.symm hcond.2.2)
              · rw [h_heB y hy2] at heq; omega
              · rw [h_other y hy1 hy2] at heq
                have hlt' : (heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 < (t + 1) + rest.length := by
                  simp only [List.length_cons] at hlt; omega
                exact ih (swapAdj j xs) (t + 1) x y hlt' heq
      · have h_skip : ∀ z, (heStepDataAux n (j :: rest) xs t z).1 =
            (heStepDataAux n rest (swapAdj j xs) (t + 1) z).1 := fun z => by
          dsimp [heStepDataAux]; simp [hj, hcond]
        rw [h_skip x] at hlt heq; rw [h_skip y] at heq
        have hlt' : (heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 < (t + 1) + rest.length := by
          simp only [List.length_cons] at hlt; omega
        exact ih (swapAdj j xs) (t + 1) x y hlt' heq
    · have h_skip : ∀ z, (heStepDataAux n (j :: rest) xs t z).1 =
          (heStepDataAux n rest (swapAdj j xs) (t + 1) z).1 := fun z => by
        dsimp [heStepDataAux]; simp [hj]
      rw [h_skip x] at hlt heq; rw [h_skip y] at heq
      have hlt' : (heStepDataAux n rest (swapAdj j xs) (t + 1) x).1 < (t + 1) + rest.length := by
        simp only [List.length_cons] at hlt; omega
      exact ih (swapAdj j xs) (t + 1) x y hlt' heq

theorem ivert6_invol (i : Fin 6) : ivert6 (ivert6 i) = i := by
  revert i; decide

theorem ivert6_inj {i j : Fin 6} (h : ivert6 i = ivert6 j) : i = j := by
  have := congrArg ivert6 h; simpa [ivert6_invol] using this

theorem chordsCrossGeom6_distinct (a b c d : Fin 6)
    (h : chordsCrossGeom6 a b c d = true) :
    a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  revert h a b c d
  decide

theorem head!_append_ne_left {α : Type} [Inhabited α] {xs : List α} (ys : List α) (hne : xs ≠ []) :
    (xs ++ ys).head! = xs.head! := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a rest => rfl

theorem getLast!_cons_ne {α : Type} [Inhabited α] (a : α) {xs : List α} (hne : xs ≠ []) :
    (a :: xs).getLast! = xs.getLast! := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons b rest => rfl

theorem getLast!_append_ne_right {α : Type} [Inhabited α] (xs : List α) {ys : List α} (hne : ys ≠ []) :
    (xs ++ ys).getLast! = ys.getLast! := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    have hne2 : rest ++ ys ≠ [] := by
      cases rest with
      | nil => exact hne
      | cons _ _ => simp
    change (a :: (rest ++ ys)).getLast! = ys.getLast!
    rw [getLast!_cons_ne a hne2, ih]

theorem shiftStep_src (dx dy : Int) (s : GridStep) :
    (shiftStep dx dy s).src = (s.src.1 + dx, s.src.2 + dy) := rfl

theorem shiftStep_dst (dx dy : Int) (s : GridStep) :
    (shiftStep dx dy s).dst = (s.dst.1 + dx, s.dst.2 + dy) := by
  cases s with | mk x y d => cases d <;> simp [shiftStep, GridStep.dst] <;> omega

theorem shiftStep_mid (dx dy : Int) (s : GridStep) :
    (shiftStep dx dy s).mid = (s.mid.1 + dx, s.mid.2 + dy) := by
  cases s with | mk x y d => cases d <;> simp [shiftStep, GridStep.mid] <;> omega

theorem shiftWalk_chain (L : List GridStep) (dx dy : Int) (hL : isWalkChain L) :
    isWalkChain (shiftWalk dx dy L) := by
  induction L with
  | nil => trivial
  | cons s1 rest ih =>
    cases rest with
    | nil => trivial
    | cons s2 rest' =>
      dsimp [shiftWalk] at ih ⊢
      refine ⟨?_, ih hL.2⟩
      rw [shiftStep_dst, shiftStep_src, hL.1]

theorem shiftWalk_getLast!_dst (L : List GridStep) (dx dy : Int) (hne : L ≠ []) :
    (shiftWalk dx dy L).getLast!.dst = (L.getLast!.dst.1 + dx, L.getLast!.dst.2 + dy) := by
  induction L with
  | nil => exact absurd rfl hne
  | cons s rest ih =>
    cases rest with
    | nil => exact shiftStep_dst dx dy s
    | cons s2 rest' =>
      have hne' : s2 :: rest' ≠ [] := by simp
      have hne_sh : shiftWalk dx dy (s2 :: rest') ≠ [] := by simp [shiftWalk]
      change (shiftStep dx dy s :: shiftWalk dx dy (s2 :: rest')).getLast!.dst = _
      rw [getLast!_cons_ne _ hne_sh, ih hne', getLast!_cons_ne _ hne']

def extWalkRecAux (n : Nat) (u : List Nat) (P : Fin 6 → Fin (n * (n - 1)))
    (t0 k : Nat) (S : Fin (n * (n - 1)) → Bool)
    (L_partner V_partner : Fin (n * (n - 1)) → Fin (n * (n - 1)))
    (hLevel : Fin (n * (n - 1)) → Nat)
    (xPos : Fin (n * (n - 1)) → Nat × Nat) :
    Nat → Fin (n * (n - 1)) → List GridStep
  | 0, _ => []
  | r + 1, x =>
    let y := L_partner x
    let px := xPos x
    let py := if S y then (portBoxX t0 (portIdx P y), portBoxY k (portIdx P y)) else ((heStepData n u y).1, hLevel x)
    let lseg := stepsHoriz (4 * (px.1 : Int)) (4 * (py.1 : Int)) (4 * (px.2 : Int))
    match r with
    | 0 => lseg
    | r' + 1 =>
      let x' := V_partner y
      let px' := xPos x'
      let vseg := stepsVert (4 * (py.1 : Int)) (4 * (py.2 : Int)) (4 * (px'.2 : Int))
      lseg ++ vseg ++ extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos (r' + 1) x'

theorem extWalkRecAux_one (n : Nat) (u : List Nat) (P : Fin 6 → Fin (n * (n - 1)))
    (t0 k : Nat) (S : Fin (n * (n - 1)) → Bool)
    (L_partner V_partner : Fin (n * (n - 1)) → Fin (n * (n - 1)))
    (hLevel : Fin (n * (n - 1)) → Nat)
    (xPos : Fin (n * (n - 1)) → Nat × Nat) (x : Fin (n * (n - 1))) :
    extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos 1 x =
      let y := L_partner x
      let px := xPos x
      let py := if S y then (portBoxX t0 (portIdx P y), portBoxY k (portIdx P y)) else ((heStepData n u y).1, hLevel x)
      stepsHoriz (4 * (px.1 : Int)) (4 * (py.1 : Int)) (4 * (px.2 : Int)) := rfl

theorem extWalkRecAux_succ (n : Nat) (u : List Nat) (P : Fin 6 → Fin (n * (n - 1)))
    (t0 k : Nat) (S : Fin (n * (n - 1)) → Bool)
    (L_partner V_partner : Fin (n * (n - 1)) → Fin (n * (n - 1)))
    (hLevel : Fin (n * (n - 1)) → Nat)
    (xPos : Fin (n * (n - 1)) → Nat × Nat) (r'' : Nat) (x : Fin (n * (n - 1))) :
    extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos (r'' + 2) x =
      let y := L_partner x
      let px := xPos x
      let py := if S y then (portBoxX t0 (portIdx P y), portBoxY k (portIdx P y)) else ((heStepData n u y).1, hLevel x)
      let lseg := stepsHoriz (4 * (px.1 : Int)) (4 * (py.1 : Int)) (4 * (px.2 : Int))
      let x' := V_partner y
      let px' := xPos x'
      let vseg := stepsVert (4 * (py.1 : Int)) (4 * (py.2 : Int)) (4 * (px'.2 : Int))
      lseg ++ vseg ++ extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos (r'' + 1) x' := rfl

set_option maxHeartbeats 800000 in
theorem braid_firstReturn_noncrossing (n : Nat) (hodd : n % 2 = 1) (p q : List Nat) (k : Nat)
    (hred : IsReducedFor (revList n) (p ++ [k, k + 1, k] ++ q))
    (hpa : decide ((lineHalfEdgesAux n ((applySwaps p (revList n))[k]'(by have := braid_hk_lt n p q k hred; omega)) p (revList n)).length % 2 = 1) = true)
    (hpb : decide ((lineHalfEdgesAux n ((applySwaps p (revList n))[k + 1]'(by have := braid_hk_lt n p q k hred; omega)) p (revList n)).length % 2 = 1) = true)
    (hpc : decide ((lineHalfEdgesAux n ((applySwaps p (revList n))[k + 2]'(braid_hk_lt n p q k hred)) p (revList n)).length % 2 = 1) = true) :
    let u := p ++ [k, k + 1, k] ++ q
    let xs := applySwaps p (revList n)
    have hk : k + 2 < xs.length := braid_hk_lt n p q k hred
    have hlt_xs : ∀ z ∈ xs, z < n := applySwaps_mem_lt p (revList n) (revList_mem_lt n)
    have hnd_xs : xs.Nodup := applySwaps_nodup p (revList n) (revList_nodup n)
    have ha : xs[k]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hb : xs[k + 1]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
    have hc : xs[k + 2]'hk < n := hlt_xs _ (List.getElem_mem _)
    have hab : xs[k]'(by omega) ≠ xs[k + 1]'(by omega) := nodup_getElem_ne hnd_xs (by omega) (by omega) (by omega)
    have hac : xs[k]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    have hbc : xs[k + 1]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
    let P := portHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc
    let S : Fin (n * (n - 1)) → Bool := fun x => decide (∃ i : Fin 6, P i = x)
    let M_ext : Fin 6 → Fin 6 := fun i => portIdx P (firstReturn (pairingPerm n u) S (P (ivert6 i)))
    isNonCrossingGeom6 M_ext = true := by
  intro u xs hk hlt_xs hnd_xs ha hb hc hab hac hbc P S M_ext
  apply Classical.byContradiction
  intro hnc
  have hnc_false : isNonCrossingGeom6 M_ext = false := Bool.eq_false_iff.mpr hnc
  dsimp [isNonCrossingGeom6] at hnc_false
  have hex : ∃ a0 c0 : Fin 6, chordsCrossGeom6 a0 (M_ext a0) c0 (M_ext c0) = true := by
    apply Classical.byContradiction
    intro hnone
    have hall : (List.finRange 6).all (fun a => (List.finRange 6).all (fun c => !chordsCrossGeom6 a (M_ext a) c (M_ext c))) = true := by
      rw [List.all_eq_true]; intro a _; rw [List.all_eq_true]; intro c _
      have : ¬(chordsCrossGeom6 a (M_ext a) c (M_ext c) = true) := fun hc => hnone ⟨a, c, hc⟩
      cases hc' : chordsCrossGeom6 a (M_ext a) c (M_ext c)
      · rfl
      · exact absurd hc' this
    rw [hall] at hnc_false; cases hnc_false
  rcases hex with ⟨a0, c0, hcross⟩
  have hdist := chordsCrossGeom6_distinct a0 (M_ext a0) c0 (M_ext c0) hcross
  let t0 := p.length
  let π := pairingPerm n u
  let πInv := fun x => ivertFin n (ilineFin n u x)
  have hπ1 : ∀ x, πInv (π x) = x := fun x => by
    dsimp [π, πInv, pairingPerm]; rw [ilineFin_invol n hodd u hred, ivertFin_invol]
  have hπ2 : ∀ x, π (πInv x) = x := fun x => by
    dsimp [π, πInv, pairingPerm]; rw [ivertFin_invol, ilineFin_invol n hodd u hred]
  have hP_inj : ∀ i j : Fin 6, P i = P j → i = j := portHE_inj n _ _ _ ha hb hc hab hac hbc
  have hports := heStepData_port_vals n p q k hred
  dsimp at hports
  have hout := port_partner_outside n hodd p q k hred hpa hpb hpc
  dsimp at hout
  let L_partner := ilineFin n u
  let V_partner := ivertFin n
  let hLevel (x : Fin (n * (n - 1))) : Nat :=
    let dx := heStepData n u x
    let dy := heStepData n u (L_partner x)
    if dx.1 < dy.1 then dx.2.2 else dx.2.1
  let xPos (x : Fin (n * (n - 1))) : Nat × Nat :=
    if S x then (portBoxX t0 (portIdx P x), portBoxY k (portIdx P x))
    else ((heStepData n u x).1, hLevel x)
  let extWalkRec := extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos
  have hext1 := extWalkRecAux_one n u P t0 k S L_partner V_partner hLevel xPos
  have hext_succ := extWalkRecAux_succ n u P t0 k S L_partner V_partner hLevel xPos
  have hSa : S (P (ivert6 a0)) = true := decide_eq_true_eq.mpr ⟨ivert6 a0, rfl⟩
  have hSc : S (P (ivert6 c0)) = true := decide_eq_true_eq.mpr ⟨ivert6 c0, rfl⟩
  rcases firstReturn_spec π πInv hπ1 S (P (ivert6 a0)) hSa with ⟨Ka, hKa_pos, _, hPKa, hminKa, hfrKa⟩
  rcases firstReturn_spec π πInv hπ1 S (P (ivert6 c0)) hSc with ⟨Kc, hKc_pos, _, hPKc, hminKc, hfrKc⟩
  have hMa_eq : P (M_ext a0) = iterFun π Ka (P (ivert6 a0)) := by
    dsimp [M_ext]; rw [← hfrKa]; exact portIdx_spec P _ (by rw [hfrKa]; exact hPKa)
  have hMc_eq : P (M_ext c0) = iterFun π Kc (P (ivert6 c0)) := by
    dsimp [M_ext]; rw [← hfrKc]; exact portIdx_spec P _ (by rw [hfrKc]; exact hPKc)
  have hL_not_S : ∀ i : Fin 6, S (L_partner (P i)) = false := by
    intro i
    rw [Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
    rintro ⟨j, hj⟩
    have ht_j : (heStepData n u (P j)).1 = t0 ∨ (heStepData n u (P j)).1 = t0 + 1 ∨ (heStepData n u (P j)).1 = t0 + 2 := by
      rcases j with ⟨j, hj6⟩
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (congrArg Prod.fst hports.1)
      · exact Or.inr (Or.inl (congrArg Prod.fst hports.2.2.1))
      · exact Or.inl (congrArg Prod.fst hports.2.1)
      · exact Or.inr (Or.inr (congrArg Prod.fst hports.2.2.2.2.1))
      · exact Or.inr (Or.inl (congrArg Prod.fst hports.2.2.2.1))
      · exact Or.inr (Or.inr (congrArg Prod.fst hports.2.2.2.2.2))
    have hi_all : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
    rcases hi_all i with rfl | rfl | rfl | rfl | rfl | rfl
    · have := hout.1 0 (Or.inl rfl); dsimp [L_partner, P, u, t0] at hj ht_j this; rw [← hj] at this; omega
    · have := hout.2 1 (Or.inl rfl); dsimp [L_partner, P, u, t0] at hj ht_j this; rw [← hj] at this; omega
    · have := hout.1 2 (Or.inr (Or.inl rfl)); dsimp [L_partner, P, u, t0] at hj ht_j this; rw [← hj] at this; omega
    · have := hout.2 3 (Or.inr (Or.inl rfl)); dsimp [L_partner, P, u, t0] at hj ht_j this; rw [← hj] at this; omega
    · have := hout.1 4 (Or.inr (Or.inr rfl)); dsimp [L_partner, P, u, t0] at hj ht_j this; rw [← hj] at this; omega
    · have := hout.2 5 (Or.inr (Or.inr rfl)); dsimp [L_partner, P, u, t0] at hj ht_j this; rw [← hj] at this; omega
  have hKa_ge2 : 2 ≤ Ka := by
    apply Classical.byContradiction; intro hlt
    have hKa1 : Ka = 1 := by omega
    rw [hKa1] at hPKa
    have h1 : iterFun π 1 (P (ivert6 a0)) = L_partner (P a0) := by
      dsimp [iterFun, π, pairingPerm, L_partner]
      rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
    rw [h1, hL_not_S a0] at hPKa; cases hPKa
  have hKc_ge2 : 2 ≤ Kc := by
    apply Classical.byContradiction; intro hlt
    have hKc1 : Kc = 1 := by omega
    rw [hKc1] at hPKc
    have h1 : iterFun π 1 (P (ivert6 c0)) = L_partner (P c0) := by
      dsimp [iterFun, π, pairingPerm, L_partner]
      rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
    rw [h1, hL_not_S c0] at hPKc; cases hPKc
  -- Helper: iterFun πInv m (iterFun π m x) = x
  have hiter_cancel : ∀ m x, iterFun πInv m (iterFun π m x) = x := by
    intro m; induction m with
    | zero => intro x; rfl
    | succ m ih =>
      intro x
      rw [iterFun_succ_inner π m x]
      change πInv (iterFun πInv m (iterFun π m (π x))) = x
      rw [ih (π x), hπ1]
  have hiter_diff : ∀ m r x, m ≤ r → iterFun πInv m (iterFun π r x) = iterFun π (r - m) x := by
    intro m r x hle
    have hrm : iterFun π r x = iterFun π m (iterFun π (r - m) x) := by
      rw [← iterFun_add_eq, show m + (r - m) = r by omega]
    rw [hrm, hiter_cancel]
  -- Orbit disjointness
  have horb_disj_pt : ∀ ja jc, 0 < ja → ja < Ka → 0 < jc → jc < Kc →
      iterFun π ja (P (ivert6 a0)) ≠ iterFun π jc (P (ivert6 c0)) := by
    intro ja jc hja1 hja2 hjc1 hjc2 heq
    by_cases hle : ja ≤ jc
    · have := congrArg (iterFun πInv ja) heq
      rw [hiter_cancel, hiter_diff ja jc _ hle] at this
      by_cases heq_j : jc - ja = 0
      · rw [heq_j] at this; dsimp [iterFun] at this
        exact hdist.2.1 (ivert6_inj (hP_inj _ _ this))
      · have hS_eq := hminKc (jc - ja) (by omega) (by omega)
        rw [← this, hSa] at hS_eq; cases hS_eq
    · have hle' : jc ≤ ja := by omega
      have := congrArg (iterFun πInv jc) heq.symm
      rw [hiter_cancel, hiter_diff jc ja _ hle'] at this
      have hS_eq := hminKa (ja - jc) (by omega) (by omega)
      rw [← this, hSc] at hS_eq; cases hS_eq
  have hrev_orb : ∀ s_port K (hK : 0 < K) (hPK : S (iterFun π K (P (ivert6 s_port))) = true)
      (hminK : ∀ j, 0 < j → j < K → S (iterFun π j (P (ivert6 s_port))) = false)
      (r : Nat) (hr : r ≤ K),
      V_partner (iterFun π r (P (ivert6 s_port))) =
        iterFun π (K - r) (P (ivert6 (portIdx P (iterFun π K (P (ivert6 s_port)))))) := by
    intro s_port K hK hPK hminK r hr
    have hPV : ∀ x, S (V_partner x) = S x := fun x => by
      by_cases hx : S x = true
      · rcases decide_eq_true_eq.mp hx with ⟨i, rfl⟩
        dsimp [V_partner]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
        rw [hx]; dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, rfl⟩
      · have hxf : S x = false := Bool.eq_false_iff.mpr hx
        rw [hxf, Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
        rintro ⟨i, hi⟩
        have h' := congrArg (ivertFin n) hi
        rw [ivertFin_invol, ivertFin_portHE n _ _ _ ha hb hc hab hac hbc] at h'
        exact hx (by dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, h'⟩)
    have hP_end : P (portIdx P (iterFun π K (P (ivert6 s_port)))) = iterFun π K (P (ivert6 s_port)) :=
      portIdx_spec P _ hPK
    have hV_end : V_partner (P (portIdx P (iterFun π K (P (ivert6 s_port))))) =
        P (ivert6 (portIdx P (iterFun π K (P (ivert6 s_port))))) := by
      dsimp [V_partner, P]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
    rw [hP_end] at hV_end
    rw [← hV_end]
    change V_partner (iterFun π r (P (ivert6 s_port))) = iterFun π (K - r) (V_partner (iterFun π K (P (ivert6 s_port))))
    -- By induction on K - r: iterFun π m (V_partner (iterFun π K z)) = V_partner (iterFun π (K - m) z)
    have hrev_aux : ∀ m, m ≤ K →
        iterFun π m (V_partner (iterFun π K (P (ivert6 s_port)))) = V_partner (iterFun π (K - m) (P (ivert6 s_port))) := by
      intro m hm
      induction m with
      | zero => simp [iterFun]
      | succ m ihm =>
        have hsub : K - m = (K - (m + 1)) + 1 := by omega
        change π (iterFun π m (V_partner (iterFun π K (P (ivert6 s_port))))) = _
        rw [ihm (by omega), hsub]
        dsimp [π, pairingPerm, V_partner]
        change ilineFin n u (ivertFin n (ivertFin n (ilineFin n u (ivertFin n (iterFun π (K - (m + 1)) (P (ivert6 s_port))))))) = _
        rw [ivertFin_invol, ilineFin_invol n hodd u hred]
    have hres := (hrev_aux (K - r) (by omega)).symm; rw [show K - (K - r) = r by omega] at hres; exact hres
  have horb_disj_V : ∀ ja jc, 0 < ja → ja < Ka → 0 < jc → jc < Kc →
      V_partner (iterFun π ja (P (ivert6 a0))) ≠ iterFun π jc (P (ivert6 c0)) := by
    intro ja jc hja1 hja2 hjc1 hjc2 heq
    rw [hrev_orb a0 Ka hKa_pos hPKa hminKa ja (by omega)] at heq
    -- Now iterFun π (Ka - ja) (P (ivert6 (M_ext a0))) = iterFun π jc (P (ivert6 c0))
    have hMa_idx : portIdx P (iterFun π Ka (P (ivert6 a0))) = M_ext a0 := by
      rw [← hMa_eq, portIdx_port P hP_inj]
    rw [hMa_idx] at heq
    by_cases hle : Ka - ja ≤ jc
    · have := congrArg (iterFun πInv (Ka - ja)) heq
      rw [hiter_cancel, hiter_diff (Ka - ja) jc _ hle] at this
      by_cases heq_j : jc - (Ka - ja) = 0
      · rw [heq_j] at this; dsimp [iterFun] at this
        exact hdist.2.2.2.1 (ivert6_inj (hP_inj _ _ this))
      · have hS_eq := hminKc (jc - (Ka - ja)) (by omega) (by omega)
        rw [← this] at hS_eq
        have hS_Ma : S (P (ivert6 (M_ext a0))) = true := decide_eq_true_eq.mpr ⟨ivert6 (M_ext a0), rfl⟩
        rw [hS_Ma] at hS_eq; cases hS_eq
    · have hle' : jc ≤ Ka - ja := by omega
      have := congrArg (iterFun πInv jc) heq.symm
      rw [hiter_cancel, hiter_diff jc (Ka - ja) _ hle'] at this
      have hS_eq := firstReturn_spec π πInv hπ1 S (P (ivert6 (M_ext a0))) (decide_eq_true_eq.mpr ⟨ivert6 (M_ext a0), rfl⟩)
      -- Wait: even simpler, firstReturn_invol_port gives firstReturn π S (P (ivert6 (M_ext a0))) = P a0,
      -- so Ka - ja - jc < Ka_M? Even simpler: iterFun π (Ka - ja - jc) (P (ivert6 (M_ext a0))) = P (ivert6 c0) ∈ S,
      -- so applying iterFun π ja + jc gives P (M_ext a0) = iterFun π (ja + jc) (P (ivert6 c0))? No,
      -- wait: heq is V_partner (iterFun π ja (P (ivert6 a0))) = iterFun π jc (P (ivert6 c0)).
      -- Apply π^ja? No, V_partner (iterFun π (Ka - ja) ...) -> let's just use hrev_orb on c0!
      have hc_rev := hrev_orb c0 Kc hKc_pos hPKc hminKc (Kc - jc) (by omega)
      -- Simpler: iterFun π (Ka - ja - jc) (P (ivert6 (M_ext a0))) = P (ivert6 c0) means
      -- V_partner (iterFun π (ja + jc) (P (ivert6 a0)))? No:
      -- Apply iterFun π jc to `P (ivert6 c0)` = `iterFun π (Ka - ja) ...` gives `iterFun π (Ka - ja) ...`,
      -- wait: `jc < Ka - ja`, so `iterFun π (Ka - ja - jc) (P (ivert6 (M_ext a0))) = P (ivert6 c0)`.
      -- Since `S (P (ivert6 c0)) = true`, `firstReturn` from `P (ivert6 (M_ext a0))` hits `S` at `≤ Ka - ja - jc < Ka`!
      -- Wait: `hminKa` is for `a0`, and `Ka` is ALSO the first return time for `M_ext a0`!
      -- Why? Because `iterFun π Ka (P (ivert6 (M_ext a0))) = P a0` and for `0 < m < Ka`:
      -- `iterFun π m (P (ivert6 (M_ext a0))) = V_partner (iterFun π (Ka - m) (P (ivert6 a0))) ∉ S`!
      have hmin_Ma : ∀ m, 0 < m → m < Ka → S (iterFun π m (P (ivert6 (M_ext a0)))) = false := by
        intro m hm1 hm2
        have hm_rev := hrev_orb a0 Ka hKa_pos hPKa hminKa (Ka - m) (by omega)
        rw [hMa_idx, show Ka - (Ka - m) = m by omega] at hm_rev
        rw [← hm_rev]
        have hPV' : ∀ z, S (V_partner z) = S z := fun z => by
          by_cases hz : S z = true
          · rcases decide_eq_true_eq.mp hz with ⟨i, rfl⟩
            dsimp [V_partner]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
            rw [hz]; dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, rfl⟩
          · have hzf : S z = false := Bool.eq_false_iff.mpr hz
            rw [hzf, Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
            rintro ⟨i, hi⟩
            have h' := congrArg (ivertFin n) hi
            rw [ivertFin_invol, ivertFin_portHE n _ _ _ ha hb hc hab hac hbc] at h'
            exact hz (by dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, h'⟩)
        rw [hPV']
        exact hminKa (Ka - m) (by omega) (by omega)
      have hS_Ma := hmin_Ma (Ka - ja - jc) (by omega) (by omega)
      rw [← this, hSc] at hS_Ma; cases hS_Ma
  -- Now we have complete disjointness of the two orbits!
  -- Define L1 and L2 and apply crossingsParity_closedWalk
  -- Helper: (heStepData n u z).1 ∉ {t0, t0+1, t0+2} when S z = false
  have hnot_box_t : ∀ z, S z = false →
      (heStepData n u z).1 < t0 ∨ t0 + 3 ≤ (heStepData n u z).1 := by
    intro z hz
    -- If t0 ≤ (heStepData n u z).1 < t0 + 3, then z is created in [k, k+1, k], so z ∈ {P 0..P 5}, contradicting hz!
    by_cases hlt_t0 : (heStepData n u z).1 < t0
    · exact Or.inl hlt_t0
    · by_cases hge_t3 : t0 + 3 ≤ (heStepData n u z).1
      · exact Or.inr hge_t3
      · exfalso
        -- z has step time in {t0, t0+1, t0+2}
        have hlt_u : (heStepData n u z).1 < u.length := by
          rcases mem_allLinePairs_of_odd n hodd u hred z with ⟨y, hy⟩
          rw [allLinePairs_mem_iff] at hy
          rcases hy with ⟨l, _, hadj⟩
          have hz_mem := (adjPairs_mem_endpoints _ _ _ hadj).1
          have hlt_u0 := (heStepDataAux_lt n l u (revList n) 0 z hz_mem).2; dsimp [heStepData]; omega
        -- Decompose heStepData n u z = heStepDataAux n ([k,k+1,k] ++ q) xs t0 z
        have hstep_mid : heStepData n u z = heStepDataAux n ([k, k + 1, k] ++ q) xs t0 z := by
          dsimp [heStepData, u]
          rw [List.append_assoc, heStepDataAux_append]
          have hnf : ¬((heStepDataAux n p (revList n) 0 z).1 < 0 + p.length) := by
            intro h
            have heq_t : (heStepData n u z).1 = (heStepDataAux n p (revList n) 0 z).1 := by
              dsimp [heStepData, u]; rw [List.append_assoc, heStepDataAux_append, if_pos h]
            dsimp [t0] at hlt_t0; omega
          rw [if_neg hnf]; simp [xs, t0]
        rw [hstep_mid, heStepDataAux_append] at hge_t3
        have hlt_m : (heStepDataAux n [k, k + 1, k] xs t0 z).1 < t0 + [k, k + 1, k].length := by
          by_cases h : (heStepDataAux n [k, k + 1, k] xs t0 z).1 < t0 + [k, k + 1, k].length
          · exact h
          · rw [if_neg h] at hge_t3
            -- Wait: if not in [k,k+1,k], then it's in q, which has time ≥ t0 + 3
            have hz_q : ∃ l < n, z ∈ lineHalfEdgesAux n l q (applySwaps [k, k + 1, k] xs) := by
              have hlt' : (heStepDataAux n q (applySwaps [k, k + 1, k] xs) (t0 + [k, k + 1, k].length) z).1 <
                  (t0 + [k, k + 1, k].length) + q.length := by
                rw [hstep_mid, heStepDataAux_append, if_neg h] at hlt_u
                simp only [u, t0, List.length_append, List.length_cons, List.length_nil] at hlt_u ⊢; omega
              exact heStepDataAux_lt_mem n q (applySwaps [k, k + 1, k] xs) (t0 + [k, k + 1, k].length) z hlt'
                (applySwaps_mem_lt [k, k + 1, k] xs hlt_xs) (applySwaps_nodup [k, k + 1, k] xs hnd_xs)
            rcases hz_q with ⟨l, hl, hzq⟩
            have hlt_q := heStepDataAux_lt n l q (applySwaps [k, k + 1, k] xs) (t0 + [k, k + 1, k].length) z hzq
            simp only [List.length_cons, List.length_nil] at hlt_q hge_t3
            omega
        rcases heStepDataAux_lt_mem n [k, k + 1, k] xs t0 z hlt_m hlt_xs hnd_xs with ⟨l, _, hzm⟩
        have hbraid := lineHalfEdgesAux_braid_3 n k xs hk hlt_xs hnd_xs
        dsimp at hbraid
        by_cases hla : l = xs[k]'(by omega)
        · rw [hla, hbraid.1.1] at hzm
          rcases List.mem_cons.mp hzm with rfl | hzm2
          · exact Bool.eq_false_iff.mp hz (decide_eq_true_eq.mpr ⟨0, rfl⟩)
          · rw [List.mem_singleton] at hzm2; subst hzm2
            exact Bool.eq_false_iff.mp hz (decide_eq_true_eq.mpr ⟨1, rfl⟩)
        · by_cases hlb : l = xs[k + 1]'(by omega)
          · rw [hlb, hbraid.2.1.1] at hzm
            rcases List.mem_cons.mp hzm with rfl | hzm2
            · exact Bool.eq_false_iff.mp hz (decide_eq_true_eq.mpr ⟨2, rfl⟩)
            · rw [List.mem_singleton] at hzm2; subst hzm2
              exact Bool.eq_false_iff.mp hz (decide_eq_true_eq.mpr ⟨3, rfl⟩)
          · by_cases hlc : l = xs[k + 2]'hk
            · subst hlc; rw [hbraid.2.2.1.1] at hzm
              rcases List.mem_cons.mp hzm with rfl | hzm2
              · exact Bool.eq_false_iff.mp hz (decide_eq_true_eq.mpr ⟨4, rfl⟩)
              · rw [List.mem_singleton] at hzm2; subst hzm2
                exact Bool.eq_false_iff.mp hz (decide_eq_true_eq.mpr ⟨5, rfl⟩)
            · rw [(hbraid.2.2.2 l hla hlb hlc).1] at hzm; cases hzm
  -- Port xPos and hLevel values
  have hport_L_match : ∀ i : Fin 6,
      (heStepData n u (P i)).2 =
        if (heStepData n u (P i)).1 < (heStepData n u (L_partner (P i))).1 then
          ((heStepData n u (P i)).2.1, (heStepData n u (P i)).2.2)
        else ((heStepData n u (P i)).2.1, (heStepData n u (P i)).2.2) := by
    intro i; split <;> rfl
  have hport_y_match : ∀ i : Fin 6, hLevel (P i) = portBoxY k i := by
    intro i
    dsimp [hLevel]
    have hi_all : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 := by decide
    rcases hi_all i with rfl | rfl | rfl | rfl | rfl | rfl
    · have h0 := hports.1; have hlt := hout.1 0 (Or.inl rfl); have hf0 := congrArg Prod.fst h0
      dsimp [P, L_partner, u, t0, xs] at *; rw [if_neg (by omega)]; exact congrArg (fun p => p.2.1) h0
    · have h1 := hports.2.2.1; have hge := hout.2 1 (Or.inl rfl); have hf1 := congrArg Prod.fst h1
      dsimp [P, L_partner, u, t0, xs] at *; rw [if_pos (by omega)]; exact congrArg (fun p => p.2.2) h1
    · have h2 := hports.2.1; have hlt := hout.1 2 (Or.inr (Or.inl rfl)); have hf2 := congrArg Prod.fst h2
      dsimp [P, L_partner, u, t0, xs] at *; rw [if_neg (by omega)]; exact congrArg (fun p => p.2.1) h2
    · have h3 := hports.2.2.2.2.1; have hge := hout.2 3 (Or.inr (Or.inl rfl)); have hf3 := congrArg Prod.fst h3
      dsimp [P, L_partner, u, t0, xs] at *; rw [if_pos (by omega)]; exact congrArg (fun p => p.2.2) h3
    · have h4 := hports.2.2.2.1; have hlt := hout.1 4 (Or.inr (Or.inr rfl)); have hf4 := congrArg Prod.fst h4
      dsimp [P, L_partner, u, t0, xs] at *; rw [if_neg (by omega)]; exact congrArg (fun p => p.2.1) h4
    · have h5 := hports.2.2.2.2.2; have hge := hout.2 5 (Or.inr (Or.inr rfl)); have hf5 := congrArg Prod.fst h5
      dsimp [P, L_partner, u, t0, xs] at *; rw [if_pos (by omega)]; exact congrArg (fun p => p.2.2) h5
  -- Also hLevel (L_partner x) = hLevel x when S (L_partner x) = false, and = portBoxY when S (L_partner x) = true!
  have hLevel_pair : ∀ x, hLevel (L_partner x) = hLevel x := by
    intro x
    let y := L_partner x
    have hyx : L_partner y = x := ilineFin_invol n hodd u hred x
    rcases mem_allLinePairs_of_odd n hodd u hred x with ⟨y0, hxy0⟩
    have hy_eq : y = y0 := ilineFin_eq_of_mem n u hred x y0 hxy0
    rw [← hy_eq] at hxy0
    rcases heStepData_allLinePairs_spec n u hred x y hxy0 with ⟨l, hl, hne, h1, h2⟩
    dsimp [hLevel]; change (if (heStepData n u y).1 < (heStepData n u (L_partner y)).1 then _ else _) = _
    rw [hyx]
    by_cases hlt : (heStepData n u x).1 < (heStepData n u y).1
    · rw [if_pos hlt, if_neg (by omega)]; exact (h1 hlt).1.symm
    · have hgt : (heStepData n u y).1 < (heStepData n u x).1 := by omega
      rw [if_neg hlt, if_pos hgt]; exact (h2 hgt).1
  -- Helper: (heStepData n u z).2.1 ≠ (heStepData n u z).2.2 and their values are {u[t]!, u[t]!+1}
  have hhe_in_out : ∀ z, ∃ l < n, z ∈ lineHalfEdges n l u ∧
      let d := heStepData n u z
      d.1 < u.length ∧
      (applySwaps (u.take d.1) (revList n))[d.2.1]?.getD n = l ∧
      (applySwaps (u.take (d.1 + 1)) (revList n))[d.2.2]?.getD n = l ∧
      ((d.2.1 = u[d.1]! ∧ d.2.2 = u[d.1]! + 1) ∨ (d.2.1 = u[d.1]! + 1 ∧ d.2.2 = u[d.1]!)) := by
    intro z
    rcases mem_allLinePairs_of_odd n hodd u hred z with ⟨y, hy⟩
    rw [allLinePairs_mem_iff] at hy
    rcases hy with ⟨l, hl, hadj⟩
    have hz := (adjPairs_mem_endpoints _ _ _ hadj).1
    have hlev := heStepDataAux_level_eq n l hl u (revList n) 0 z (revList_mem_lt n) (revList_nodup n) hz
    dsimp [heStepData]
    simp only [Nat.sub_zero] at hlev
    exact ⟨l, hl, hz, hlev.2.2.1, hlev.1, hlev.2.1, hlev.2.2.2⟩
  -- Properties of extWalkRec along a firstReturn orbit (r ranges from 1 to K, j0 = K - r)
  have hextWalk_spec : ∀ (s_port : Fin 6) (K : Nat) (hK : 2 ≤ K)
      (hPK : S (iterFun π K (P (ivert6 s_port))) = true)
      (hminK : ∀ j, 0 < j → j < K → S (iterFun π j (P (ivert6 s_port))) = false)
      (r : Nat) (hr1 : 1 ≤ r) (hr2 : r ≤ K),
      let j0 := K - r
      let x := if j0 = 0 then P s_port else V_partner (iterFun π j0 (P (ivert6 s_port)))
      let W := extWalkRec r x
      let end_port := portIdx P (iterFun π K (P (ivert6 s_port)))
      W ≠ [] ∧
      isWalkChain W ∧
      W.head!.src = (4 * ((xPos x).1 : Int), 4 * ((xPos x).2 : Int)) ∧
      W.getLast!.dst = (4 * (portBoxX t0 end_port : Int), 4 * (portBoxY k end_port : Int)) ∧
      (∀ s ∈ W, s.x % 2 = 0 ∧ s.y % 2 = 0 ∧
        ((s.isHoriz = true ∧ ∃ j, j < K ∧
            let xj := if j = 0 then P s_port else V_partner (iterFun π j (P (ivert6 s_port)))
            let yj := L_partner xj
            let pxj := xPos xj
            let pyj := if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)
            s ∈ stepsHoriz (4 * (pxj.1 : Int)) (4 * (pyj.1 : Int)) (4 * (pxj.2 : Int)) ∧
            (heStepData n u xj).1 ≠ (heStepData n u yj).1 ∧
            (pxj.2 = hLevel xj)) ∨
         (s.isHoriz = false ∧ ∃ j, 0 < j ∧ j < K ∧
            let yj := iterFun π j (P (ivert6 s_port))
            let dj := heStepData n u yj
            s.mid.1 = 4 * (dj.1 : Int) ∧
            4 * (min dj.2.1 dj.2.2 : Int) < s.mid.2 ∧
            s.mid.2 < 4 * (max dj.2.1 dj.2.2 : Int)))) := by
    intro s_port K hK hPK hminK r
    induction r with
    | zero => intro hr1; omega
    | succ r' ih =>
      intro hr1 hr2
      let j0 := K - (r' + 1)
      let x := if j0 = 0 then P s_port else V_partner (iterFun π j0 (P (ivert6 s_port)))
      let y := L_partner x
      have hy_eq : y = iterFun π (j0 + 1) (P (ivert6 s_port)) := by
        dsimp [y, x]
        by_cases hj0 : j0 = 0
        · rw [if_pos hj0, hj0]; dsimp [iterFun, π, pairingPerm, L_partner]
          rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
        · rw [if_neg hj0]; rfl
      have hSx : (j0 = 0 → S x = true) ∧ (0 < j0 → S x = false) := by
        constructor
        · intro hj0; dsimp [x]; rw [if_pos hj0]; exact decide_eq_true_eq.mpr ⟨s_port, rfl⟩
        · intro hj0; dsimp [x]; rw [if_neg (by omega)]
          have hPV : ∀ z, S (V_partner z) = S z := fun z => by
            by_cases hz : S z = true
            · rcases decide_eq_true_eq.mp hz with ⟨i, rfl⟩
              dsimp [V_partner]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
              rw [hz]; dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, rfl⟩
            · have hzf : S z = false := Bool.eq_false_iff.mpr hz
              rw [hzf, Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
              rintro ⟨i, hi⟩
              have h' := congrArg (ivertFin n) hi
              rw [ivertFin_invol, ivertFin_portHE n _ _ _ ha hb hc hab hac hbc] at h'
              exact hz (by dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, h'⟩)
          rw [hPV]; exact hminK j0 hj0 (by omega)
      have hxy_pair : (x, y) ∈ allLinePairs n u := by
        rcases mem_allLinePairs_of_odd n hodd u hred x with ⟨y0, hy0⟩
        have heq := ilineFin_eq_of_mem n u hred x y0 hy0
        change L_partner x = y0 at heq
        rw [← heq] at hy0; exact hy0
      rcases heStepData_allLinePairs_spec n u hred x y hxy_pair with ⟨l, hl, htxy_ne, h12, h21⟩
      have hx_pos2 : (xPos x).2 = hLevel x := by
        dsimp [xPos]
        by_cases hj0 : j0 = 0
        · rw [hSx.1 hj0, if_pos rfl]
          have hx_eq : x = P s_port := by dsimp [x]; rw [if_pos hj0]
          rw [hx_eq, portIdx_port P hP_inj, hport_y_match s_port]
        · rw [hSx.2 (by omega), if_neg (by decide)]
      have hpxy_ne : (xPos x).1 ≠ (if S y then (portBoxX t0 (portIdx P y), portBoxY k (portIdx P y)) else ((heStepData n u y).1, hLevel x)).1 := by
        dsimp [xPos]
        by_cases hSx_t : S x = true
        · have hj0 : j0 = 0 := Classical.byContradiction fun h => by
            have := hSx.2 (by omega); rw [hSx_t] at this; cases this
          have hx_eq : x = P s_port := by dsimp [x]; rw [if_pos hj0]
          have hSy_f : S y = false := by
            rw [hy_eq, hj0]; exact hminK 1 (by omega) (by omega)
          rw [if_pos hSx_t, if_neg (by rw [hSy_f]; decide)]
          rw [hx_eq, portIdx_port P hP_inj]
          dsimp [y]; rw [hx_eq]
          have hsp_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
          rcases hsp_all s_port with rfl | rfl | rfl | rfl | rfl | rfl
          · have h0 : (heStepData n u (L_partner (P 0))).1 < t0 := hout.1 0 (Or.inl rfl)
            have hbx : portBoxX t0 0 = t0 := rfl; rw [hbx]; omega
          · have h1 : t0 + 3 ≤ (heStepData n u (L_partner (P 1))).1 := hout.2 1 (Or.inl rfl)
            have hbx : portBoxX t0 1 = t0 + 2 := rfl; rw [hbx]; omega
          · have h2 : (heStepData n u (L_partner (P 2))).1 < t0 := hout.1 2 (Or.inr (Or.inl rfl))
            have hbx : portBoxX t0 2 = t0 := rfl; rw [hbx]; omega
          · have h3 : t0 + 3 ≤ (heStepData n u (L_partner (P 3))).1 := hout.2 3 (Or.inr (Or.inl rfl))
            have hbx : portBoxX t0 3 = t0 + 2 := rfl; rw [hbx]; omega
          · have h4 : (heStepData n u (L_partner (P 4))).1 < t0 := hout.1 4 (Or.inr (Or.inr rfl))
            have hbx : portBoxX t0 4 = t0 + 1 := rfl; rw [hbx]; omega
          · have h5 : t0 + 3 ≤ (heStepData n u (L_partner (P 5))).1 := hout.2 5 (Or.inr (Or.inr rfl))
            have hbx : portBoxX t0 5 = t0 + 2 := rfl; rw [hbx]; omega
        · have hSx_f : S x = false := Bool.eq_false_iff.mpr hSx_t
          rw [if_neg (by rw [hSx_f]; decide)]
          by_cases hSy_t : S y = true
          · rw [if_pos hSy_t]
            have hnot_box := hnot_box_t x hSx_f
            have hpy_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
            rcases hpy_all (portIdx P y) with hpy | hpy | hpy | hpy | hpy | hpy
            · rw [hpy]; have hbx : portBoxX t0 0 = t0 := rfl; rw [hbx]; rcases hnot_box with h | h <;> omega
            · rw [hpy]; have hbx : portBoxX t0 1 = t0 + 2 := rfl; rw [hbx]; rcases hnot_box with h | h <;> omega
            · rw [hpy]; have hbx : portBoxX t0 2 = t0 := rfl; rw [hbx]; rcases hnot_box with h | h <;> omega
            · rw [hpy]; have hbx : portBoxX t0 3 = t0 + 2 := rfl; rw [hbx]; rcases hnot_box with h | h <;> omega
            · rw [hpy]; have hbx : portBoxX t0 4 = t0 + 1 := rfl; rw [hbx]; rcases hnot_box with h | h <;> omega
            · rw [hpy]; have hbx : portBoxX t0 5 = t0 + 2 := rfl; rw [hbx]; rcases hnot_box with h | h <;> omega
          · have hSy_f : S y = false := Bool.eq_false_iff.mpr hSy_t
            rw [if_neg (by rw [hSy_f]; decide)]
            exact htxy_ne
      have hlseg := stepsHoriz_endpoints (4 * ((xPos x).1 : Int))
        (4 * ((if S y then (portBoxX t0 (portIdx P y), portBoxY k (portIdx P y)) else ((heStepData n u y).1, hLevel x)).1 : Int))
        (4 * ((xPos x).2 : Int)) (by omega) (by omega) (by omega)
      have hlseg_mem : ∀ s ∈ stepsHoriz (4 * ((xPos x).1 : Int))
          (4 * ((if S y then (portBoxX t0 (portIdx P y), portBoxY k (portIdx P y)) else ((heStepData n u y).1, hLevel x)).1 : Int))
          (4 * ((xPos x).2 : Int)),
          s.x % 2 = 0 ∧ s.y % 2 = 0 ∧
          ((s.isHoriz = true ∧ ∃ j, j < K ∧
              let xj := if j = 0 then P s_port else V_partner (iterFun π j (P (ivert6 s_port)))
              let yj := L_partner xj
              let pxj := xPos xj
              let pyj := if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)
              s ∈ stepsHoriz (4 * (pxj.1 : Int)) (4 * (pyj.1 : Int)) (4 * (pxj.2 : Int)) ∧
              (heStepData n u xj).1 ≠ (heStepData n u yj).1 ∧
              (pxj.2 = hLevel xj)) ∨
           (s.isHoriz = false ∧ ∃ j, 0 < j ∧ j < K ∧
              let yj := iterFun π j (P (ivert6 s_port))
              let dj := heStepData n u yj
              s.mid.1 = 4 * (dj.1 : Int) ∧
              4 * (min dj.2.1 dj.2.2 : Int) < s.mid.2 ∧
              s.mid.2 < 4 * (max dj.2.1 dj.2.2 : Int))) := by
        intro s hs
        have hsm := stepsHoriz_mem_spec _ _ _ (by omega) (by omega) (by omega) s hs
        refine ⟨hsm.1, hsm.2.1, Or.inl ⟨hsm.2.2.1, j0, by omega, ?_⟩⟩
        exact ⟨hs, htxy_ne, hx_pos2⟩
      cases r' with
      | zero =>
        have hj0_eq : j0 = K - 1 := rfl
        have hy_end : y = iterFun π K (P (ivert6 s_port)) := by
          rw [hy_eq, hj0_eq, show K - 1 + 1 = K by omega]
        have hSy_t : S y = true := by rw [hy_end]; exact hPK
        have hy_lev : hLevel x = portBoxY k (portIdx P y) := by
          rw [← hLevel_pair x]
          have hpy_eq := portIdx_spec P y hSy_t
          have hm := hport_y_match (portIdx P y)
          rw [hpy_eq] at hm; exact hm
        change extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos 1 x ≠ [] ∧
          isWalkChain (extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos 1 x) ∧
          (extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos 1 x).head!.src = (4 * ((xPos x).1 : Int), 4 * ((xPos x).2 : Int)) ∧
          (extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos 1 x).getLast!.dst = _ ∧
          ∀ s ∈ extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos 1 x, _
        rw [hext1]
        refine ⟨hlseg.1, stepsHoriz_chain _ _ _, hlseg.2.1, ?_, hlseg_mem⟩
        rw [hlseg.2.2]
        rw [if_pos hSy_t, hx_pos2, hy_lev, hy_end]
      | succ r'' =>
        have hj0_lt : j0 + 1 < K := by omega
        have hSy_f : S y = false := by rw [hy_eq]; exact hminK (j0 + 1) (by omega) hj0_lt
        have ih_res := ih (by omega) (by omega)
        let x' := V_partner y
        have hx'_eq : (if K - (r'' + 1) = 0 then P s_port else V_partner (iterFun π (K - (r'' + 1)) (P (ivert6 s_port)))) = x' := by
          rw [if_neg (by omega), show K - (r'' + 1) = j0 + 1 by omega, ← hy_eq]
        dsimp only at ih_res
        rw [hx'_eq] at ih_res
        have hSx'_f : S x' = false := by
          dsimp [x']; rw [hy_eq]
          have hPV : ∀ z, S (V_partner z) = S z := fun z => by
            by_cases hz : S z = true
            · rcases decide_eq_true_eq.mp hz with ⟨i, rfl⟩
              dsimp [V_partner]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
              rw [hz]; dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, rfl⟩
            · have hzf : S z = false := Bool.eq_false_iff.mpr hz
              rw [hzf, Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
              rintro ⟨i, hi⟩
              have h' := congrArg (ivertFin n) hi
              rw [ivertFin_invol, ivertFin_portHE n _ _ _ ha hb hc hab hac hbc] at h'
              exact hz (by dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, h'⟩)
          rw [hPV]; exact hminK (j0 + 1) (by omega) hj0_lt
        have hx'_pos : xPos x' = ((heStepData n u y).1, hLevel x') := by
          dsimp [xPos]; rw [if_neg (by rw [hSx'_f]; exact Bool.false_ne_true)]
          have ht_eq : (heStepData n u x').1 = (heStepData n u y).1 := by
            dsimp [x', V_partner, heStepData]
            rw [heStepDataAux_ivertFin]
          rw [ht_eq]
        have hW_eq : extWalkRec (r'' + 1 + 1) x =
            stepsHoriz (4 * ((xPos x).1 : Int)) (4 * ((heStepData n u y).1 : Int)) (4 * ((xPos x).2 : Int)) ++
            stepsVert (4 * ((heStepData n u y).1 : Int)) (4 * (hLevel x : Int)) (4 * ((xPos x').2 : Int)) ++
            extWalkRec (r'' + 1) x' := by
          have hS_neg : (S y = true) → False := by rw [hSy_f]; exact Bool.false_ne_true
          change extWalkRecAux n u P t0 k S L_partner V_partner hLevel xPos (r'' + 2) x = _
          rw [hext_succ]; dsimp only; rw [if_neg hS_neg, hx_pos2]
        have hlseg' : stepsHoriz (4 * ((xPos x).1 : Int)) (4 * ((heStepData n u y).1 : Int)) (4 * ((xPos x).2 : Int)) ≠ [] ∧
            (stepsHoriz (4 * ((xPos x).1 : Int)) (4 * ((heStepData n u y).1 : Int)) (4 * ((xPos x).2 : Int))).head!.src =
              (4 * ((xPos x).1 : Int), 4 * ((xPos x).2 : Int)) ∧
            (stepsHoriz (4 * ((xPos x).1 : Int)) (4 * ((heStepData n u y).1 : Int)) (4 * ((xPos x).2 : Int))).getLast!.dst =
              (4 * ((heStepData n u y).1 : Int), 4 * ((xPos x).2 : Int)) := by
          simpa [hSy_f] using hlseg
        have hv_chain : isWalkChain (stepsVert (4 * ((heStepData n u y).1 : Int)) (4 * (hLevel x : Int)) (4 * ((xPos x').2 : Int))) :=
          stepsVert_chain _ _ _
        have hv_mem : ∀ s ∈ stepsVert (4 * ((heStepData n u y).1 : Int)) (4 * (hLevel x : Int)) (4 * ((xPos x').2 : Int)),
            s.x % 2 = 0 ∧ s.y % 2 = 0 ∧
            (s.isHoriz = false ∧ ∃ j, 0 < j ∧ j < K ∧
              let yj := iterFun π j (P (ivert6 s_port))
              let dj := heStepData n u yj
              s.mid.1 = 4 * (dj.1 : Int) ∧
              4 * (min dj.2.1 dj.2.2 : Int) < s.mid.2 ∧
              s.mid.2 < 4 * (max dj.2.1 dj.2.2 : Int)) := by
          intro s hs
          have hsm := stepsVert_mem_spec _ _ _ (by omega) (by omega) (by omega) s hs
          refine ⟨hsm.1, hsm.2.1, hsm.2.2.1, j0 + 1, by omega, hj0_lt, ?_⟩
          rw [← hy_eq]
          -- Show hLevel x ∈ {dy.2.1, dy.2.2} and (xPos x').2 ∈ {dy.2.1, dy.2.2}
          have hy_lev1 : hLevel x = (heStepData n u y).2.1 ∨ hLevel x = (heStepData n u y).2.2 := by
            rw [← hLevel_pair x]
            dsimp [hLevel]; rw [show L_partner y = x from ilineFin_invol n hodd u hred x]
            split; exact Or.inr rfl; exact Or.inl rfl
          have hy_lev2 : (xPos x').2 = (heStepData n u y).2.1 ∨ (xPos x').2 = (heStepData n u y).2.2 := by
            rw [hx'_pos]; dsimp
            -- hLevel x' is either dx'.2.2 or dx'.2.1, and dx' = (dy.1, dy.2.2, dy.2.1)!
            dsimp [hLevel, x', V_partner, heStepData]
            have hiv := heStepDataAux_ivertFin n u (revList n) 0 y
            dsimp at hiv; rw [hiv]
            split; exact Or.inl rfl; exact Or.inr rfl
          refine ⟨hsm.2.2.2.1, ?_, ?_⟩
          · rcases hy_lev1 with h1 | h1 <;> rcases hy_lev2 with h2 | h2 <;> rw [h1, h2] at hsm <;> omega
          · rcases hy_lev1 with h1 | h1 <;> rcases hy_lev2 with h2 | h2 <;> rw [h1, h2] at hsm <;> omega
        -- Assemble W = (lseg ++ vseg) ++ extWalkRec (r''+1) x'
        dsimp only
        rw [hW_eq]
        have hne_W : (stepsHoriz (4 * ((xPos x).1 : Int)) (4 * ((heStepData n u y).1 : Int)) (4 * ((xPos x).2 : Int)) ++
            stepsVert (4 * ((heStepData n u y).1 : Int)) (4 * (hLevel x : Int)) (4 * ((xPos x').2 : Int))) ++
            extWalkRec (r'' + 1) x' ≠ [] := by
          intro h
          have := List.append_eq_nil_iff.mp h
          exact ih_res.1 this.2
        refine ⟨hne_W, ?_, ?_, ?_, ?_⟩
        · apply isWalkChain_append
          · apply isWalkChain_append _ _ (stepsHoriz_chain _ _ _) hv_chain
            intro _ hvn
            by_cases hyeq : hLevel x = (xPos x').2
            · rw [hyeq] at hvn; exfalso; apply hvn
              dsimp [stepsVert]; split <;> simp [stepsDirCount]
            · rw [hlseg'.2.2, hx_pos2, (stepsVert_endpoints _ _ _ (by omega) (by omega) (by omega)).2.1]
          · exact ih_res.2.1
          · intro _ _
            by_cases hyeq : hLevel x = (xPos x').2
            · have hv_nil : stepsVert (4 * ((heStepData n u y).1 : Int)) (4 * (hLevel x : Int)) (4 * ((xPos x').2 : Int)) = [] := by
                rw [hyeq]; dsimp [stepsVert]; split <;> simp [stepsDirCount]
              rw [hv_nil, List.append_nil, hlseg'.2.2, ih_res.2.2.1, hx'_pos, hx_pos2, hyeq, hx'_pos]
            · have hv_ep := stepsVert_endpoints (4 * ((heStepData n u y).1 : Int)) (4 * (hLevel x : Int)) (4 * ((xPos x').2 : Int))
                (by omega) (by omega) (by omega)
              rw [getLast!_append_ne_right _ hv_ep.1, hv_ep.2.2, ih_res.2.2.1, hx'_pos]
        · have hne1 : stepsHoriz (4 * ((xPos x).1 : Int)) (4 * ((heStepData n u y).1 : Int)) (4 * ((xPos x).2 : Int)) ++
              stepsVert (4 * ((heStepData n u y).1 : Int)) (4 * (hLevel x : Int)) (4 * ((xPos x').2 : Int)) ≠ [] := by
            intro h; exact hlseg'.1 (List.append_eq_nil_iff.mp h).1
          rw [head!_append_ne_left _ hne1, head!_append_ne_left _ hlseg'.1, hlseg'.2.1]
        · rw [getLast!_append_ne_right _ ih_res.1, ih_res.2.2.2.1]
        · intro s hs
          rcases List.mem_append.mp hs with hs12 | hs3
          · rcases List.mem_append.mp hs12 with hs1 | hs2
            · exact hlseg_mem s (by simpa [hSy_f] using hs1)
            · rcases hv_mem s hs2 with ⟨h1, h2, h3⟩; exact ⟨h1, h2, Or.inr h3⟩
          · exact ih_res.2.2.2.2 s hs3
  -- Instantiate hextWalk_spec for a0 and c0
  have ha_spec := hextWalk_spec a0 Ka hKa_ge2 hPKa hminKa Ka (by omega) (Nat.le_refl Ka)
  have hc_spec := hextWalk_spec c0 Kc hKc_ge2 hPKc hminKc Kc (by omega) (Nat.le_refl Kc)
  simp only [Nat.sub_self, ↓reduceIte] at ha_spec hc_spec
  let L_a := extWalkRec Ka (P a0)
  let L_c := extWalkRec Kc (P c0)
  let W1 := L_a ++ boxWalkEven t0 k (M_ext a0) a0
  let W2 := shiftWalk 1 1 L_c ++ boxWalkOdd t0 k (M_ext c0) c0
  -- Helper: boxWalkEven properties
  have hbox_valid : ∀ p1 q1 : Fin 6,
      let B := boxWalkEven t0 k p1 q1
      B ≠ [] ∧ isWalkChain B ∧
      B.head!.src = (4 * (portBoxX t0 p1 : Int), 4 * (portBoxY k p1 : Int)) ∧
      B.getLast!.dst = (4 * (portBoxX t0 q1 : Int), 4 * (portBoxY k q1 : Int)) ∧
      (∀ s ∈ B, s.x % 2 = 0 ∧ s.y % 2 = 0 ∧
        4 * (t0 : Int) + 1 ≤ s.mid.1 ∧ s.mid.1 ≤ 4 * (t0 : Int) + 7 ∧
        4 * (k : Int) ≤ s.mid.2 ∧ s.mid.2 ≤ 4 * (k : Int) + 8 ∧
        (s.mid.2 = 4 * (k : Int) + 7 → 4 * (t0 : Int) + 4 ≤ s.mid.1) ∧
        (s.mid.2 = 4 * (k : Int) + 8 → 4 * (t0 : Int) + 5 ≤ s.mid.1)) := by
    intro p1 q1
    have hall := boxWalkEven0_valid_aux
    rw [List.all_eq_true] at hall
    have hp := hall p1 (List.mem_finRange p1)
    rw [List.all_eq_true] at hp
    have hq := hp q1 (List.mem_finRange q1)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hq
    have hne0 : boxWalkEven0 p1 q1 ≠ [] := by
      intro h; have := hq.1.1.1.1; simp [h] at this
    have hch0 : isWalkChain (boxWalkEven0 p1 q1) := isWalkChain_of_bool _ hq.1.2
    have hhd0 : (boxWalkEven0 p1 q1).head!.src = portEven p1 := hq.1.1.1.2
    have hlt0 : (boxWalkEven0 p1 q1).getLast!.dst = portEven q1 := hq.1.1.2
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; apply hne0
      cases hL : boxWalkEven0 p1 q1 with
      | nil => rfl
      | cons s rest => simp [boxWalkEven, shiftWalk, hL] at h
    · exact shiftWalk_chain _ _ _ hch0
    · cases hL : boxWalkEven0 p1 q1 with
      | nil => exact absurd hL hne0
      | cons s rest =>
        rw [hL] at hhd0
        dsimp [boxWalkEven, shiftWalk]; rw [hL]
        change (s.src.1 + 4 * (t0 : Int), s.src.2 + 4 * (k : Int)) = _
        rw [show s.src = (s :: rest).head!.src from rfl, hhd0]
        exact (portBox_eq_portEven t0 k p1).symm
    · dsimp [boxWalkEven]
      rw [shiftWalk_getLast!_dst _ _ _ hne0, hlt0]
      exact (portBox_eq_portEven t0 k q1).symm
    · intro s hs
      dsimp [boxWalkEven, shiftWalk] at hs
      rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
      have hb := boxWalkEven0_s_mid_bounds p1 q1 s0 hs0
      have hmid_x : (shiftStep (4 * (t0 : Int)) (4 * (k : Int)) s0).mid.1 = s0.mid.1 + 4 * (t0 : Int) :=
        congrArg Prod.fst (shiftStep_mid _ _ s0)
      have hmid_y : (shiftStep (4 * (t0 : Int)) (4 * (k : Int)) s0).mid.2 = s0.mid.2 + 4 * (k : Int) :=
        congrArg Prod.snd (shiftStep_mid _ _ s0)
      refine ⟨by simp [shiftStep]; omega, by simp [shiftStep]; omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · omega
      · omega
      · intro h7; have := hb.2.2.2.2.2.2.1 (by omega); omega
      · intro h8; have := hb.2.2.2.2.2.2.2 (by omega); omega
  have hba := hbox_valid (M_ext a0) a0
  have hbc_box := hbox_valid (M_ext c0) c0
  -- Closed walk & grid parity for W1 and W2
  have hW1_closed : IsClosedWalk W1 := by
    have hne : W1 ≠ [] := fun h => ha_spec.1 (List.append_eq_nil_iff.mp h).1
    have hch : isWalkChain W1 := by
      dsimp [W1, L_a]; apply isWalkChain_append _ _ ha_spec.2.1 hba.2.1
      intro _ _
      rw [ha_spec.2.2.2.1, hba.2.2.1, ← hfrKa]
    cases hW : W1 with
    | nil => exact absurd hW hne
    | cons s rest =>
      refine ⟨hW ▸ hch, ?_⟩
      change (s :: rest).getLast!.dst = (s :: rest).head!.src
      rw [← hW]
      dsimp [W1, L_a]; rw [getLast!_append_ne_right _ hba.1, hba.2.2.2.1, head!_append_ne_left (boxWalkEven t0 k (M_ext a0) a0) ha_spec.1, ha_spec.2.2.1]
      dsimp [xPos]
      rw [if_pos (decide_eq_true_eq.mpr ⟨a0, rfl⟩), portIdx_port P hP_inj]
  have hW1_even : OnEvenGrid W1 := by
    intro s hs
    rcases List.mem_append.mp hs with hs1 | hs2
    · exact ⟨(ha_spec.2.2.2.2 s hs1).1, (ha_spec.2.2.2.2 s hs1).2.1⟩
    · exact ⟨(hba.2.2.2.2 s hs2).1, (hba.2.2.2.2 s hs2).2.1⟩
  have hW2_closed : IsClosedWalk W2 := by
    have hLc_sh : shiftWalk 1 1 L_c ≠ [] := by
      intro h; apply hc_spec.1
      rcases List.exists_cons_of_ne_nil hc_spec.1 with ⟨s0, rest0, hLc⟩
      change L_c = s0 :: rest0 at hLc
      rw [hLc] at h; cases h
    have hbo_eq : boxWalkOdd t0 k (M_ext c0) c0 = shiftWalk 1 1 (boxWalkEven t0 k (M_ext c0) c0) := by
      dsimp [boxWalkOdd, boxWalkEven, shiftWalk]
      rw [List.map_map]
      congr 1; funext s; simp [shiftStep]; omega
    have hW2_sh : W2 = shiftWalk 1 1 (L_c ++ boxWalkEven t0 k (M_ext c0) c0) := by
      dsimp [W2, shiftWalk]; rw [hbo_eq, List.map_append]; rfl
    have hch_base : isWalkChain (L_c ++ boxWalkEven t0 k (M_ext c0) c0) := by
      dsimp [L_c]; apply isWalkChain_append _ _ hc_spec.2.1 hbc_box.2.1
      intro _ _
      rw [hc_spec.2.2.2.1, hbc_box.2.2.1, ← hfrKc]
    have hW2_ne : W2 ≠ [] := fun h => hLc_sh (List.append_eq_nil_iff.mp h).1
    cases hW : W2 with
    | nil => exact absurd hW hW2_ne
    | cons s rest =>
      refine ⟨hW ▸ (hW2_sh ▸ shiftWalk_chain _ 1 1 hch_base), ?_⟩
      change (s :: rest).getLast!.dst = (s :: rest).head!.src
      rw [← hW]
      have hlast_bo : (boxWalkOdd t0 k (M_ext c0) c0).getLast!.dst =
          (4 * (portBoxX t0 c0 : Int) + 1, 4 * (portBoxY k c0 : Int) + 1) := by
        rw [hbo_eq, shiftWalk_getLast!_dst _ 1 1 hbc_box.1, hbc_box.2.2.2.1]
      have hne_bo : boxWalkOdd t0 k (M_ext c0) c0 ≠ [] := by
        rw [hbo_eq]; intro h; apply hbc_box.1
        cases hbe : boxWalkEven t0 k (M_ext c0) c0 with | nil => rfl | cons _ _ => dsimp [shiftWalk] at h; rw [hbe] at h; cases h
      rw [getLast!_append_ne_right _ hne_bo, hlast_bo, head!_append_ne_left (boxWalkOdd t0 k (M_ext c0) c0) hLc_sh]
      rcases List.exists_cons_of_ne_nil hc_spec.1 with ⟨s0, rest0, hLc⟩
      have hhd := hc_spec.2.2.1
      rw [hLc] at hhd
      change L_c = s0 :: rest0 at hLc
      dsimp [shiftWalk]; rw [hLc]
      change _ = (s0.src.1 + 1, s0.src.2 + 1)
      rw [show s0.src = (s0 :: rest0).head!.src from rfl, hhd]
      dsimp [xPos]
      rw [if_pos (decide_eq_true_eq.mpr ⟨c0, rfl⟩), portIdx_port P hP_inj]
  have hW2_odd : OnOddGrid W2 := by
    intro s hs
    rcases List.mem_append.mp hs with hs1 | hs2
    · dsimp [shiftWalk] at hs1
      rcases List.mem_map.mp hs1 with ⟨s0, hs0, rfl⟩
      have := hc_spec.2.2.2.2 s0 hs0
      simp [shiftStep]; omega
    · dsimp [boxWalkOdd, shiftWalk] at hs2
      rcases List.mem_map.mp hs2 with ⟨s0, hs0, rfl⟩
      have hb := boxWalkEven0_s_mid_bounds (M_ext c0) c0 s0 hs0
      simp [shiftStep]; omega
  -- Now prove the 4 crossingsParity pieces!
  have hcp_La_Lc : crossingsParity L_a (shiftWalk 1 1 L_c) = false := by
    apply crossingsParity_false_of_disjoint
    intro s1 hs1 s2 hs2
    dsimp [shiftWalk] at hs2
    rcases List.mem_map.mp hs2 with ⟨s2', hs2', rfl⟩
    have h1 := (ha_spec.2.2.2.2 s1 hs1).2.2
    have h2 := (hc_spec.2.2.2.2 s2' hs2').2.2
    have hmid_x : (shiftStep 1 1 s2').mid.1 = s2'.mid.1 + 1 := congrArg Prod.fst (shiftStep_mid 1 1 s2')
    have hmid_y : (shiftStep 1 1 s2').mid.2 = s2'.mid.2 + 1 := congrArg Prod.snd (shiftStep_mid 1 1 s2')
    have hisH : (shiftStep 1 1 s2').isHoriz = s2'.isHoriz := by
      cases s2'.dir <;> rfl
    rcases h1 with ⟨h1H, ja, hja, hs1_mem, hne_a, hlev_a⟩ | ⟨h1V, ja, hja1, hja2, h1m1, h1m2, h1m3⟩ <;>
      rcases h2 with ⟨h2H, jc, hjc, hs2_mem, hne_c, hlev_c⟩ | ⟨h2V, jc, hjc1, hjc2, h2m1, h2m2, h2m3⟩
    · simp [GridStep.crosses, h1H, h2H, hisH]
    · -- s1 is H on a0's orbit, s2 is V on c0's orbit
      by_cases hcr : s1.crosses (shiftStep 1 1 s2') = true
      · exfalso
        have hmid_eq : s1.mid = (shiftStep 1 1 s2').mid := by
          simp [GridStep.crosses, decide_eq_true_eq] at hcr; exact hcr.2
        have hm1 : s1.mid.1 = s2'.mid.1 + 1 := by rw [← hmid_x, hmid_eq]
        have hm2 : s1.mid.2 = s2'.mid.2 + 1 := by rw [← hmid_y, hmid_eq]
        have hs1_b := stepsHoriz_mem_spec _ _ _ (by omega) (by omega) (by omega) s1 hs1_mem
        let xj := if ja = 0 then P a0 else V_partner (iterFun π ja (P (ivert6 a0)))
        let yj := L_partner xj
        let yc := iterFun π jc (P (ivert6 c0))
        let tc := (heStepData n u yc).1
        -- Show tc is strictly between (heStepData n u xj).1 and (heStepData n u yj).1!
        have htc_not_box : tc < t0 ∨ t0 + 3 ≤ tc := hnot_box_t yc (hminKc jc hjc1 hjc2)
        have htc_ne_x : tc ≠ (heStepData n u xj).1 := by
          intro heq
          by_cases hja0 : ja = 0
          · have hxj_eq : xj = P a0 := by dsimp [xj]; rw [if_pos hja0]
            rw [hxj_eq] at heq
            rcases a0 with ⟨a0v, ha0v⟩
            rcases (show a0v = 0 ∨ a0v = 1 ∨ a0v = 2 ∨ a0v = 3 ∨ a0v = 4 ∨ a0v = 5 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · dsimp [P, u] at heq; rw [hports.1] at heq; dsimp [tc, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.2.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.2.2.2] at heq; dsimp [tc, u, t0] at *; omega
          · have hxj_eq : xj = V_partner (iterFun π ja (P (ivert6 a0))) := by dsimp [xj]; rw [if_neg hja0]
            have hlt_u : (heStepDataAux n u (revList n) 0 yc).1 < 0 + u.length := by have h0 := (hhe_in_out yc).choose_spec.2.2.1; dsimp [heStepData] at h0; omega
            have heq_or := heStepDataAux_fst_eq_iff n u (revList n) 0 yc xj hlt_u heq
            rcases heq_or with h1 | h2
            · rw [hxj_eq] at h1
              exact horb_disj_V ja jc (by omega) (by omega) hjc1 hjc2 h1
            · rw [hxj_eq] at h2
              have h2' := congrArg (ivertFin n) h2
              dsimp [V_partner] at h2'; rw [ivertFin_invol, ivertFin_invol] at h2'
              exact horb_disj_pt ja jc (by omega) (by omega) hjc1 hjc2 h2'
        have htc_ne_y : tc ≠ (heStepData n u yj).1 := by
          intro heq
          by_cases hj_last : ja = Ka - 1
          · have hyj_eq : yj = P (M_ext a0) := by
              dsimp [yj, xj]
              rw [if_neg (by omega)]
              change iterFun π (ja + 1) (P (ivert6 a0)) = P (M_ext a0)
              rw [hj_last, show Ka - 1 + 1 = Ka by omega, hMa_eq]
            rw [hyj_eq] at heq
            have hma_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
            rcases hma_all (M_ext a0) with hma | hma | hma | hma | hma | hma <;> rw [hma] at heq <;> dsimp [P, u] at heq
            · rw [hports.1] at heq; dsimp [tc, u, t0] at *; omega
            · rw [hports.2.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · rw [hports.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · rw [hports.2.2.2.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · rw [hports.2.2.2.1] at heq; dsimp [tc, u, t0] at *; omega
            · rw [hports.2.2.2.2.2] at heq; dsimp [tc, u, t0] at *; omega
          · have hyj_eq : yj = iterFun π (ja + 1) (P (ivert6 a0)) := by
              dsimp [yj, xj]
              by_cases hja0 : ja = 0
              · rw [if_pos hja0, hja0]; dsimp [iterFun, π, pairingPerm, L_partner]
                rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
              · rw [if_neg hja0]; rfl
            have hlt_u : (heStepDataAux n u (revList n) 0 yc).1 < 0 + u.length := by have h0 := (hhe_in_out yc).choose_spec.2.2.1; dsimp [heStepData] at h0; omega
            have heq_or := heStepDataAux_fst_eq_iff n u (revList n) 0 yc yj hlt_u heq
            rcases heq_or with h1 | h2
            · rw [hyj_eq] at h1
              exact horb_disj_pt (ja + 1) jc (by omega) (by omega) hjc1 hjc2 h1
            · rw [hyj_eq] at h2
              have h2' := congrArg V_partner h2; dsimp [V_partner] at h2'; rw [ivertFin_invol] at h2'; exact horb_disj_V (ja + 1) jc (by omega) (by omega) hjc1 hjc2 h2'
        -- Now tc is strictly between (heStepData n u xj).1 and (heStepData n u yj).1!
        -- Wait: hm1 says 4 * pxj.1 < s1.mid.1 < 4 * pyj.1 (or vice versa) and s1.mid.1 = 4 * tc + 1!
        -- Note pxj.1 = dx.1 unless xj = P 1 (where pxj.1 = t0 + 2 and dx.1 = t0 + 1) or xj = P 4 (pxj.1 = t0+1 = dx.1)
        -- And pyj.1 = dy.1 unless yj = P 1 (pyj.1 = t0 + 2 and dy.1 = t0 + 1)!
        -- Since tc ∉ {t0, t0+1, t0+2}, 4 * tc + 1 between 4 * pxj.1 and 4 * pyj.1 STILL implies min dx.1 dy.1 < tc < max dx.1 dy.1!
        have htc_between : min (heStepData n u xj).1 (heStepData n u yj).1 < tc ∧
            tc < max (heStepData n u xj).1 (heStepData n u yj).1 := by
          have hx_diff : (xPos xj).1 = (heStepData n u xj).1 ∨
              ((xPos xj).1 = t0 + 2 ∧ (heStepData n u xj).1 = t0 + 1) := by
            dsimp [xPos]
            split
            · next hSx =>
              have := portIdx_spec P xj hSx
              have hi_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
              rcases hi_all (portIdx P xj) with hpi | hpi | hpi | hpi | hpi | hpi <;> rw [hpi] at this ⊢ <;> dsimp [P, u] at this
              · rw [← this, hports.1]; left; rfl
              · rw [← this, hports.2.2.1]; right; exact ⟨rfl, rfl⟩
              · rw [← this, hports.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.2]; left; rfl
            · left; rfl
          have hy_diff : (if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)).1 =
              (heStepData n u yj).1 ∨
              ((if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)).1 = t0 + 2 ∧
               (heStepData n u yj).1 = t0 + 1) := by
            split
            · next hSy =>
              have := portIdx_spec P yj hSy
              have hi_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
              rcases hi_all (portIdx P yj) with hpi | hpi | hpi | hpi | hpi | hpi <;> rw [hpi] at this ⊢ <;> dsimp [P, u] at this
              · rw [← this, hports.1]; left; rfl
              · rw [← this, hports.2.2.1]; right; exact ⟨rfl, rfl⟩
              · rw [← this, hports.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.2]; left; rfl
            · left; rfl
          have h4 : 4 * (tc : Int) + 1 = s1.mid.1 := by rw [hm1, h2m1]
          rcases hx_diff with hxd | ⟨hx1, hx2⟩ <;> rcases hy_diff with hyd | ⟨hy1, hy2⟩
          · rw [hxd, hyd] at hs1_b; omega
          · rw [hxd, hy1] at hs1_b; rw [hy2]; omega
          · rw [hx1, hyd] at hs1_b; rw [hx2]; omega
          · rw [hx1, hy1] at hs1_b; rw [hx2, hy2]; omega
        -- Now apply heStepData_allLinePairs_spec on (xj, yj)
        have hxy_j : (xj, yj) ∈ allLinePairs n u := by
          rcases mem_allLinePairs_of_odd n hodd u hred xj with ⟨y0, hy0⟩
          have heq := ilineFin_eq_of_mem n u hred xj y0 hy0
          change L_partner xj = y0 at heq
          rw [← heq] at hy0; exact hy0
        rcases heStepData_allLinePairs_spec n u hred xj yj hxy_j with ⟨lj, hlj, _, hj12, hj21⟩
        have htc_u : u[tc]! ≠ hLevel xj ∧ u[tc]! + 1 ≠ hLevel xj := by
          by_cases hlt : (heStepData n u xj).1 < (heStepData n u yj).1
          · have hlev_eq : hLevel xj = (heStepData n u xj).2.2 := by dsimp [hLevel]; rw [if_pos hlt]
            rw [hlev_eq]
            exact ((hj12 hlt).2 tc (by omega) (by omega)).2
          · have hgt : (heStepData n u yj).1 < (heStepData n u xj).1 := by omega
            have hlev_eq : hLevel xj = (heStepData n u xj).2.1 := by dsimp [hLevel]; rw [if_neg hlt]
            rw [hlev_eq, ← (hj21 hgt).1]
            exact ((hj21 hgt).2 tc (by omega) (by omega)).2
        have h_yc_in := hhe_in_out yc
        rcases h_yc_in with ⟨_, _, _, _, _, _, h_yc_u⟩
        dsimp [tc] at htc_u h2m2 h2m3
        have h_s1_y : s1.mid.2 = 4 * (hLevel xj : Int) := by rw [hs1_b.2.2.2.1, hlev_a]
        rw [hm2] at h_s1_y
        rcases h_yc_u with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          (rw [hA, hB] at h2m2 h2m3; omega)
      · exact Bool.eq_false_iff.mpr hcr
    · -- s1 is V on a0's orbit, s2 is H on c0's orbit (exact symmetric argument)
      by_cases hcr : s1.crosses (shiftStep 1 1 s2') = true
      · exfalso
        have hmid_eq : s1.mid = (shiftStep 1 1 s2').mid := by
          simp [GridStep.crosses, decide_eq_true_eq] at hcr; exact hcr.2
        have hm1 : s1.mid.1 = s2'.mid.1 + 1 := by rw [← hmid_x, hmid_eq]
        have hm2 : s1.mid.2 = s2'.mid.2 + 1 := by rw [← hmid_y, hmid_eq]
        have hs2_b := stepsHoriz_mem_spec _ _ _ (by omega) (by omega) (by omega) s2' hs2_mem
        let xj := if jc = 0 then P c0 else V_partner (iterFun π jc (P (ivert6 c0)))
        let yj := L_partner xj
        let ya := iterFun π ja (P (ivert6 a0))
        let ta := (heStepData n u ya).1
        have hta_not_box : ta < t0 ∨ t0 + 3 ≤ ta := hnot_box_t ya (hminKa ja hja1 hja2)
        have hta_ne_x : ta ≠ (heStepData n u xj).1 := by
          intro heq
          by_cases hjc0 : jc = 0
          · have hxj_eq : xj = P c0 := by dsimp [xj]; rw [if_pos hjc0]
            rw [hxj_eq] at heq
            rcases c0 with ⟨c0v, hc0v⟩
            rcases (show c0v = 0 ∨ c0v = 1 ∨ c0v = 2 ∨ c0v = 3 ∨ c0v = 4 ∨ c0v = 5 by omega) with
              rfl | rfl | rfl | rfl | rfl | rfl
            · dsimp [P, u] at heq; rw [hports.1] at heq; dsimp [ta, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.2.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · dsimp [P, u] at heq; rw [hports.2.2.2.2.2] at heq; dsimp [ta, u, t0] at *; omega
          · have hxj_eq : xj = V_partner (iterFun π jc (P (ivert6 c0))) := by dsimp [xj]; rw [if_neg hjc0]
            have hlt_u : (heStepDataAux n u (revList n) 0 ya).1 < 0 + u.length := by have h0 := (hhe_in_out ya).choose_spec.2.2.1; dsimp [heStepData] at h0; omega
            have heq_or := heStepDataAux_fst_eq_iff n u (revList n) 0 ya xj hlt_u heq
            rcases heq_or with h1 | h2
            · rw [hxj_eq] at h1
              have h1' := congrArg V_partner h1
              dsimp [V_partner] at h1'; rw [ivertFin_invol] at h1'
              exact horb_disj_V ja jc hja1 hja2 (by omega) (by omega) h1'.symm
            · rw [hxj_eq] at h2
              have h2' := congrArg (ivertFin n) h2
              dsimp [V_partner] at h2'; rw [ivertFin_invol, ivertFin_invol] at h2'
              exact horb_disj_pt ja jc hja1 hja2 (by omega) (by omega) h2'.symm
        have hta_ne_y : ta ≠ (heStepData n u yj).1 := by
          intro heq
          by_cases hj_last : jc = Kc - 1
          · have hyj_eq : yj = P (M_ext c0) := by
              dsimp [yj, xj]; rw [if_neg (by omega)]
              change iterFun π (jc + 1) (P (ivert6 c0)) = P (M_ext c0)
              rw [hj_last, show Kc - 1 + 1 = Kc by omega, hMc_eq]
            rw [hyj_eq] at heq
            have hmc_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
            rcases hmc_all (M_ext c0) with hmc | hmc | hmc | hmc | hmc | hmc <;> rw [hmc] at heq <;> dsimp [P, u] at heq
            · rw [hports.1] at heq; dsimp [ta, u, t0] at *; omega
            · rw [hports.2.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · rw [hports.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · rw [hports.2.2.2.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · rw [hports.2.2.2.1] at heq; dsimp [ta, u, t0] at *; omega
            · rw [hports.2.2.2.2.2] at heq; dsimp [ta, u, t0] at *; omega
          · have hyj_eq : yj = iterFun π (jc + 1) (P (ivert6 c0)) := by
              dsimp [yj, xj]
              by_cases hjc0 : jc = 0
              · rw [if_pos hjc0, hjc0]; dsimp [iterFun, π, pairingPerm, L_partner]
                rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
              · rw [if_neg hjc0]; rfl
            have hlt_u : (heStepDataAux n u (revList n) 0 ya).1 < 0 + u.length := by have h0 := (hhe_in_out ya).choose_spec.2.2.1; dsimp [heStepData] at h0; omega
            have heq_or := heStepDataAux_fst_eq_iff n u (revList n) 0 ya yj hlt_u heq
            rcases heq_or with h1 | h2
            · rw [hyj_eq] at h1
              exact horb_disj_pt ja (jc + 1) hja1 hja2 (by omega) (by omega) h1.symm
            · rw [hyj_eq] at h2
              exact horb_disj_V ja (jc + 1) hja1 hja2 (by omega) (by omega) h2.symm
        have hta_between : min (heStepData n u xj).1 (heStepData n u yj).1 < ta ∧
            ta < max (heStepData n u xj).1 (heStepData n u yj).1 := by
          have hx_diff : (xPos xj).1 = (heStepData n u xj).1 ∨
              ((xPos xj).1 = t0 + 2 ∧ (heStepData n u xj).1 = t0 + 1) := by
            dsimp [xPos]; split
            · next hSx =>
              have := portIdx_spec P xj hSx
              have hi_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
              rcases hi_all (portIdx P xj) with hpi | hpi | hpi | hpi | hpi | hpi <;> rw [hpi] at this ⊢ <;> dsimp [P, u] at this
              · rw [← this, hports.1]; left; rfl
              · rw [← this, hports.2.2.1]; right; exact ⟨rfl, rfl⟩
              · rw [← this, hports.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.2]; left; rfl
            · left; rfl
          have hy_diff : (if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)).1 =
              (heStepData n u yj).1 ∨
              ((if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)).1 = t0 + 2 ∧
               (heStepData n u yj).1 = t0 + 1) := by
            split
            · next hSy =>
              have := portIdx_spec P yj hSy
              have hi_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
              rcases hi_all (portIdx P yj) with hpi | hpi | hpi | hpi | hpi | hpi <;> rw [hpi] at this ⊢ <;> dsimp [P, u] at this
              · rw [← this, hports.1]; left; rfl
              · rw [← this, hports.2.2.1]; right; exact ⟨rfl, rfl⟩
              · rw [← this, hports.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.1]; left; rfl
              · rw [← this, hports.2.2.2.2.2]; left; rfl
            · left; rfl
          have h4 : 4 * (ta : Int) = s2'.mid.1 + 1 := by rw [← hm1, h1m1]
          rcases hx_diff with hxd | ⟨hx1, hx2⟩ <;> rcases hy_diff with hyd | ⟨hy1, hy2⟩
          · rw [hxd, hyd] at hs2_b; omega
          · rw [hxd, hy1] at hs2_b; rw [hy2]; omega
          · rw [hx1, hyd] at hs2_b; rw [hx2]; omega
          · rw [hx1, hy1] at hs2_b; rw [hx2, hy2]; omega
        have hxy_j : (xj, yj) ∈ allLinePairs n u := by
          rcases mem_allLinePairs_of_odd n hodd u hred xj with ⟨y0, hy0⟩
          have heq := ilineFin_eq_of_mem n u hred xj y0 hy0
          change L_partner xj = y0 at heq
          rw [← heq] at hy0; exact hy0
        rcases heStepData_allLinePairs_spec n u hred xj yj hxy_j with ⟨lj, hlj, _, hj12, hj21⟩
        have hta_u : u[ta]! ≠ hLevel xj ∧ u[ta]! + 1 ≠ hLevel xj := by
          by_cases hlt : (heStepData n u xj).1 < (heStepData n u yj).1
          · have hlev_eq : hLevel xj = (heStepData n u xj).2.2 := by dsimp [hLevel]; rw [if_pos hlt]
            rw [hlev_eq]; exact ((hj12 hlt).2 ta (by omega) (by omega)).2
          · have hgt : (heStepData n u yj).1 < (heStepData n u xj).1 := by omega
            have hlev_eq : hLevel xj = (heStepData n u xj).2.1 := by dsimp [hLevel]; rw [if_neg hlt]
            rw [hlev_eq, ← (hj21 hgt).1]; exact ((hj21 hgt).2 ta (by omega) (by omega)).2
        have h_ya_in := hhe_in_out ya
        rcases h_ya_in with ⟨_, _, _, _, _, _, h_ya_u⟩
        dsimp [ta] at hta_u h1m2 h1m3
        have h_s2_y : s2'.mid.2 = 4 * (hLevel xj : Int) := by rw [hs2_b.2.2.2.1, hlev_c]
        rw [h_s2_y] at hm2
        rcases h_ya_u with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;>
          (rw [hA, hB] at h1m2 h1m3; omega)
      · exact Bool.eq_false_iff.mpr hcr
    · simp [GridStep.crosses, h1V, h2V, hisH]
  -- Now prove hcp_La_boxOdd and hcp_boxEven_Lc
  have hL_not_cross_box : ∀ (s_port : Fin 6) (K : Nat) (hK : 2 ≤ K)
      (hPK : S (iterFun π K (P (ivert6 s_port))) = true)
      (hminK : ∀ j, 0 < j → j < K → S (iterFun π j (P (ivert6 s_port))) = false)
      (s : GridStep) (hs : s ∈ extWalkRec K (P s_port))
      (p1 q1 : Fin 6) (sb : GridStep) (hsb : sb ∈ boxWalkEven t0 k p1 q1),
      s.crosses (shiftStep 1 1 sb) = false ∧ sb.crosses (shiftStep 1 1 s) = false := by
    intro s_port K hK hPK hminK s hs p1 q1 sb hsb
    have hsp := hextWalk_spec s_port K hK hPK hminK K (by omega) (Nat.le_refl K)
    simp only [Nat.sub_self, ↓reduceIte] at hsp
    have hs_mem := (hsp.2.2.2.2 s hs).2.2
    have hsb_b := hbox_valid p1 q1 |>.2.2.2.2 sb hsb
    have hsh_b_x : (shiftStep 1 1 sb).mid.1 = sb.mid.1 + 1 := congrArg Prod.fst (shiftStep_mid 1 1 sb)
    have hsh_b_y : (shiftStep 1 1 sb).mid.2 = sb.mid.2 + 1 := congrArg Prod.snd (shiftStep_mid 1 1 sb)
    have hsh_s_x : (shiftStep 1 1 s).mid.1 = s.mid.1 + 1 := congrArg Prod.fst (shiftStep_mid 1 1 s)
    have hsh_s_y : (shiftStep 1 1 s).mid.2 = s.mid.2 + 1 := congrArg Prod.snd (shiftStep_mid 1 1 s)
    rcases hs_mem with ⟨hsH, j, hj, hs_h, hne_j, hlev_j⟩ | ⟨hsV, j, hj1, hj2, hm1, hm2, hm3⟩
    · -- s is Horizontal
      let xj := if j = 0 then P s_port else V_partner (iterFun π j (P (ivert6 s_port)))
      let yj := L_partner xj
      have hs_b := stepsHoriz_mem_spec _ _ _ (by omega) (by omega) (by omega) s hs_h
      have hxy_j : (xj, yj) ∈ allLinePairs n u := by
        rcases mem_allLinePairs_of_odd n hodd u hred xj with ⟨y0, hy0⟩
        have heq := ilineFin_eq_of_mem n u hred xj y0 hy0
        change L_partner xj = y0 at heq
        rw [← heq] at hy0; exact hy0
      rcases heStepData_allLinePairs_spec n u hred xj yj hxy_j with ⟨lj, hlj, _, hj12, hj21⟩
      -- Helper: if min dx.1 dy.1 < t0 ∧ t0 + 2 < max dx.1 dy.1, then hLevel xj ∉ {k, k+1, k+2}
      have hover : min (heStepData n u xj).1 (heStepData n u yj).1 < t0 →
          t0 + 2 < max (heStepData n u xj).1 (heStepData n u yj).1 →
          hLevel xj < k ∨ k + 3 ≤ hLevel xj := by
        intro hlo hhi
        have ht0_u : (applySwaps (u.take t0) (revList n))[hLevel xj]?.getD n = lj ∧
            u[t0]! ≠ hLevel xj ∧ u[t0]! + 1 ≠ hLevel xj := by
          by_cases hlt : (heStepData n u xj).1 < (heStepData n u yj).1
          · have hlev_eq : hLevel xj = (heStepData n u xj).2.2 := by dsimp [hLevel]; rw [if_pos hlt]
            rw [hlev_eq]; exact (hj12 hlt).2 t0 (by omega) (by omega)
          · have hgt : (heStepData n u yj).1 < (heStepData n u xj).1 := by omega
            have hlev_eq : hLevel xj = (heStepData n u xj).2.1 := by dsimp [hLevel]; rw [if_neg hlt]
            rw [hlev_eq, ← (hj21 hgt).1]; exact (hj21 hgt).2 t0 (by omega) (by omega)
        have ht1_u : u[t0 + 1]! ≠ hLevel xj ∧ u[t0 + 1]! + 1 ≠ hLevel xj := by
          by_cases hlt : (heStepData n u xj).1 < (heStepData n u yj).1
          · have hlev_eq : hLevel xj = (heStepData n u xj).2.2 := by dsimp [hLevel]; rw [if_pos hlt]
            rw [hlev_eq]; exact ((hj12 hlt).2 (t0 + 1) (by omega) (by omega)).2
          · have hgt : (heStepData n u yj).1 < (heStepData n u xj).1 := by omega
            have hlev_eq : hLevel xj = (heStepData n u xj).2.1 := by dsimp [hLevel]; rw [if_neg hlt]
            rw [hlev_eq, ← (hj21 hgt).1]; exact ((hj21 hgt).2 (t0 + 1) (by omega) (by omega)).2
        have hu0 : u[t0]! = k := by
          dsimp [u, t0]; simp [List.getElem?_append_right (Nat.le_refl p.length)]
        have hu1 : u[t0 + 1]! = k + 1 := by
          dsimp [u, t0]; rw [List.append_assoc]
          simp [List.getElem?_append_right (show p.length ≤ p.length + 1 by omega),
            show p.length + 1 - p.length = 1 by omega]
        rw [hu0] at ht0_u; rw [hu1] at ht1_u
        omega
      -- Also check all cases of (xj, yj) endpoints relative to {t0, t0+1, t0+2}
      have hSxj_case : (j = 0 ∧ xj = P s_port) ∨ (0 < j ∧ S xj = false) := by
        by_cases hj0 : j = 0
        · left; exact ⟨hj0, by dsimp [xj]; rw [if_pos hj0]⟩
        · right; refine ⟨by omega, ?_⟩
          dsimp [xj]; rw [if_neg hj0]
          have hPV : ∀ z, S (V_partner z) = S z := fun z => by
            by_cases hz : S z = true
            · rcases decide_eq_true_eq.mp hz with ⟨i, rfl⟩
              dsimp [V_partner]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
              rw [hz]; dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, rfl⟩
            · have hzf : S z = false := Bool.eq_false_iff.mpr hz
              rw [hzf, Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
              rintro ⟨i, hi⟩
              have h' := congrArg (ivertFin n) hi
              rw [ivertFin_invol, ivertFin_portHE n _ _ _ ha hb hc hab hac hbc] at h'
              exact hz (by dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, h'⟩)
          rw [hPV]; exact hminK j (by omega) hj
      have hSyj_case : (j + 1 = K ∧ yj = P (portIdx P (iterFun π K (P (ivert6 s_port))))) ∨
          (j + 1 < K ∧ S yj = false) := by
        have hyj_orb : yj = iterFun π (j + 1) (P (ivert6 s_port)) := by
          dsimp [yj, xj]
          by_cases hj0 : j = 0
          · rw [if_pos hj0, hj0]; dsimp [iterFun, π, pairingPerm, L_partner]
            rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
          · rw [if_neg hj0]; rfl
        by_cases hjK : j + 1 = K
        · left; refine ⟨hjK, ?_⟩
          have hpe := portIdx_spec P (iterFun π K (P (ivert6 s_port))) hPK; rw [hyj_orb, hjK]; exact hpe.symm
        · right; refine ⟨by omega, ?_⟩
          rw [hyj_orb]; exact hminK (j + 1) (by omega) (by omega)
      -- Now check both s.crosses (shiftStep 1 1 sb) = false and sb.crosses (shiftStep 1 1 s) = false
      have h_no_cross : s.mid ≠ (shiftStep 1 1 sb).mid ∧ sb.mid ≠ (shiftStep 1 1 s).mid := by
        have hs_y : s.mid.2 = 4 * (hLevel xj : Int) := by rw [hs_b.2.2.2.1, hlev_j]
        -- Case split on whether xj is a port, yj is a port, or both are outside S
        rcases hSxj_case with ⟨rfl, hxj_P⟩ | ⟨hj0, hSxj_f⟩ <;>
          rcases hSyj_case with ⟨hjK, hyj_P⟩ | ⟨hjK, hSyj_f⟩
        · omega -- K ≥ 2, so j = 0 and j + 1 = K is impossible!
        · -- xj = P s_port, S yj = false
          have hnot_y := hnot_box_t yj hSyj_f
          have hy_pos : (if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)).1 =
              (heStepData n u yj).1 := by rw [if_neg (by rw [hSyj_f]; decide)]
          rw [hy_pos] at hs_b
          have hx_pos : (xPos xj).1 = portBoxX t0 s_port := by
            dsimp [xPos]; rw [hxj_P, if_pos (decide_eq_true_eq.mpr ⟨s_port, rfl⟩), portIdx_port P hP_inj]
          rw [hx_pos] at hs_b
          have hsp_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
          rcases hsp_all s_port with rfl | rfl | rfl | rfl | rfl | rfl
          · have h0 : (heStepData n u (L_partner (P 0))).1 < t0 := hout.1 0 (Or.inl rfl)
            rw [← hxj_P] at h0; change (heStepData n u yj).1 < t0 at h0
            have hbx : portBoxX t0 0 = t0 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h1 : t0 + 3 ≤ (heStepData n u (L_partner (P 1))).1 := hout.2 1 (Or.inl rfl)
            rw [← hxj_P] at h1; change t0 + 3 ≤ (heStepData n u yj).1 at h1
            have hbx : portBoxX t0 1 = t0 + 2 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h2 : (heStepData n u (L_partner (P 2))).1 < t0 := hout.1 2 (Or.inr (Or.inl rfl))
            rw [← hxj_P] at h2; change (heStepData n u yj).1 < t0 at h2
            have hbx : portBoxX t0 2 = t0 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h3 : t0 + 3 ≤ (heStepData n u (L_partner (P 3))).1 := hout.2 3 (Or.inr (Or.inl rfl))
            rw [← hxj_P] at h3; change t0 + 3 ≤ (heStepData n u yj).1 at h3
            have hbx : portBoxX t0 3 = t0 + 2 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h4 : (heStepData n u (L_partner (P 4))).1 < t0 := hout.1 4 (Or.inr (Or.inr rfl))
            rw [← hxj_P] at h4; change (heStepData n u yj).1 < t0 at h4
            have hbx : portBoxX t0 4 = t0 + 1 := rfl; rw [hbx] at hs_b
            have hlev4 : hLevel xj = k + 2 := by rw [hxj_P, hport_y_match 4]; rfl
            rw [hlev4] at hs_y
            constructor
            · intro heq
              have h1 : s.mid.1 = sb.mid.1 + 1 := by have := congrArg Prod.fst heq; rw [hsh_b_x] at this; exact this
              have h2 : sb.mid.2 + 1 = 4 * ((k : Int) + 2) := by have := congrArg Prod.snd heq; rw [hs_y, hsh_b_y] at this; exact this.symm
              have h7 := hsb_b.2.2.2.2.2.2.1 (by omega)
              omega
            · intro heq
              have h2 : sb.mid.2 = 4 * ((k : Int) + 2) + 1 := by have := congrArg Prod.snd heq; rw [hsh_s_y, hs_y] at this; exact this
              have hle := hsb_b.2.2.2.2.2.1
              omega
          · have h5 : t0 + 3 ≤ (heStepData n u (L_partner (P 5))).1 := hout.2 5 (Or.inr (Or.inr rfl))
            rw [← hxj_P] at h5; change t0 + 3 ≤ (heStepData n u yj).1 at h5
            have hbx : portBoxX t0 5 = t0 + 2 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
        · -- S xj = false, yj = P end_port
          have hnot_x := hnot_box_t xj hSxj_f
          have hx_pos : (xPos xj).1 = (heStepData n u xj).1 := by
            dsimp [xPos]; rw [if_neg (by rw [hSxj_f]; decide)]
          rw [hx_pos] at hs_b
          let ep := portIdx P yj
          have hy_pos : (if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)).1 =
              portBoxX t0 ep := by
            rw [if_pos (by rw [hyj_P]; exact decide_eq_true_eq.mpr ⟨_, rfl⟩)]
          rw [hy_pos] at hs_b
          have hxj_eq_L : xj = L_partner (P ep) := by
            have hpe : P ep = yj := by dsimp [ep]; rw [hyj_P, portIdx_port P hP_inj]
            rw [hpe]; exact (ilineFin_invol n hodd u hred xj).symm
          have hep_all : ∀ z : Fin 6, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 ∨ z = 5 := by decide
          rcases hep_all ep with hep | hep | hep | hep | hep | hep
          · have h0 : (heStepData n u (L_partner (P 0))).1 < t0 := hout.1 0 (Or.inl rfl)
            rw [← hep, ← hxj_eq_L] at h0; rw [hep] at hs_b
            have hbx : portBoxX t0 0 = t0 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h1 : t0 + 3 ≤ (heStepData n u (L_partner (P 1))).1 := hout.2 1 (Or.inl rfl)
            rw [← hep, ← hxj_eq_L] at h1; rw [hep] at hs_b
            have hbx : portBoxX t0 1 = t0 + 2 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h2 : (heStepData n u (L_partner (P 2))).1 < t0 := hout.1 2 (Or.inr (Or.inl rfl))
            rw [← hep, ← hxj_eq_L] at h2; rw [hep] at hs_b
            have hbx : portBoxX t0 2 = t0 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h3 : t0 + 3 ≤ (heStepData n u (L_partner (P 3))).1 := hout.2 3 (Or.inr (Or.inl rfl))
            rw [← hep, ← hxj_eq_L] at h3; rw [hep] at hs_b
            have hbx : portBoxX t0 3 = t0 + 2 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have h4 : (heStepData n u (L_partner (P 4))).1 < t0 := hout.1 4 (Or.inr (Or.inr rfl))
            rw [← hep, ← hxj_eq_L] at h4; rw [hep] at hs_b
            have hbx : portBoxX t0 4 = t0 + 1 := rfl; rw [hbx] at hs_b
            have hlev4 : hLevel xj = k + 2 := by
              rw [← hLevel_pair xj]; change hLevel yj = k + 2
              have h4_eq : portIdx P (iterFun π K (P (ivert6 s_port))) = 4 := by
                change ep = 4 at hep; dsimp [ep] at hep; rw [hyj_P, portIdx_port P hP_inj] at hep; exact hep
              rw [hyj_P, h4_eq, hport_y_match 4]; rfl
            rw [hlev4] at hs_y
            constructor
            · intro heq
              have h1 : s.mid.1 = sb.mid.1 + 1 := by have := congrArg Prod.fst heq; rw [hsh_b_x] at this; exact this
              have h2 : sb.mid.2 + 1 = 4 * ((k : Int) + 2) := by have := congrArg Prod.snd heq; rw [hs_y, hsh_b_y] at this; exact this.symm
              have h7 := hsb_b.2.2.2.2.2.2.1 (by omega)
              omega
            · intro heq
              have h2 : sb.mid.2 = 4 * ((k : Int) + 2) + 1 := by have := congrArg Prod.snd heq; rw [hsh_s_y, hs_y] at this; exact this
              have hle := hsb_b.2.2.2.2.2.1
              omega
          · have h5 : t0 + 3 ≤ (heStepData n u (L_partner (P 5))).1 := hout.2 5 (Or.inr (Or.inr rfl))
            rw [← hep, ← hxj_eq_L] at h5; rw [hep] at hs_b
            have hbx : portBoxX t0 5 = t0 + 2 := rfl; rw [hbx] at hs_b
            constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
        · -- Both S xj = false and S yj = false
          have hnot_x := hnot_box_t xj hSxj_f
          have hnot_y := hnot_box_t yj hSyj_f
          have hx_pos : (xPos xj).1 = (heStepData n u xj).1 := by
            dsimp [xPos]; rw [if_neg (by rw [hSxj_f]; decide)]
          have hy_pos : (if S yj then (portBoxX t0 (portIdx P yj), portBoxY k (portIdx P yj)) else ((heStepData n u yj).1, hLevel xj)).1 =
              (heStepData n u yj).1 := by rw [if_neg (by rw [hSyj_f]; decide)]
          rw [hx_pos, hy_pos] at hs_b
          rcases hnot_x with hx_l | hx_r <;> rcases hnot_y with hy_l | hy_r
          · constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
          · have hov := hover (by omega) (by omega)
            constructor <;> intro heq
            · have := congrArg Prod.snd heq; rw [hs_y, hsh_b_y] at this; omega
            · have := congrArg Prod.snd heq; rw [hsh_s_y, hs_y] at this; omega
          · have hov := hover (by omega) (by omega)
            constructor <;> intro heq
            · have := congrArg Prod.snd heq; rw [hs_y, hsh_b_y] at this; omega
            · have := congrArg Prod.snd heq; rw [hsh_s_y, hs_y] at this; omega
          · constructor
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_b_x] at this; omega
            · intro heq; have := congrArg Prod.fst heq; rw [hsh_s_x] at this; omega
      constructor
      · by_cases h : s.crosses (shiftStep 1 1 sb) = true
        · exfalso; simp [GridStep.crosses, decide_eq_true_eq] at h; exact h_no_cross.1 h.2
        · exact Bool.eq_false_iff.mpr h
      · by_cases h : sb.crosses (shiftStep 1 1 s) = true
        · exfalso; simp [GridStep.crosses, decide_eq_true_eq] at h; exact h_no_cross.2 h.2
        · exact Bool.eq_false_iff.mpr h
    · -- s is Vertical
      let yj := iterFun π j (P (ivert6 s_port))
      have hnot_y := hnot_box_t yj (hminK j hj1 hj2)
      constructor
      · by_cases h : s.crosses (shiftStep 1 1 sb) = true
        · exfalso; simp [GridStep.crosses, decide_eq_true_eq] at h
          have := congrArg Prod.fst h.2; rw [hm1, hsh_b_x] at this; dsimp [yj] at hnot_y; omega
        · exact Bool.eq_false_iff.mpr h
      · by_cases h : sb.crosses (shiftStep 1 1 s) = true
        · exfalso; simp [GridStep.crosses, decide_eq_true_eq] at h
          have := congrArg Prod.fst h.2; rw [hsh_s_x, hm1] at this; dsimp [yj] at hnot_y; omega
        · exact Bool.eq_false_iff.mpr h
  have hcp_La_boxOdd : crossingsParity L_a (boxWalkOdd t0 k (M_ext c0) c0) = false := by
    apply crossingsParity_false_of_disjoint
    intro s hs s2 hs2
    dsimp [boxWalkOdd, shiftWalk] at hs2
    rcases List.mem_map.mp hs2 with ⟨s2', hs2', rfl⟩
    have hmem_even : shiftStep (4 * (t0 : Int)) (4 * (k : Int)) s2' ∈ boxWalkEven t0 k (M_ext c0) c0 := by
      dsimp [boxWalkEven, shiftWalk]; exact List.mem_map.mpr ⟨s2', hs2', rfl⟩
    have hsh_eq : shiftStep (4 * (t0 : Int) + 1) (4 * (k : Int) + 1) s2' =
        shiftStep 1 1 (shiftStep (4 * (t0 : Int)) (4 * (k : Int)) s2') := by
      simp [shiftStep]; omega
    rw [hsh_eq]
    exact (hL_not_cross_box a0 Ka hKa_ge2 hPKa hminKa s hs (M_ext c0) c0 _ hmem_even).1
  have hcp_boxEven_Lc : crossingsParity (boxWalkEven t0 k (M_ext a0) a0) (shiftWalk 1 1 L_c) = false := by
    apply crossingsParity_false_of_disjoint
    intro sb hsb s2 hs2
    dsimp [shiftWalk] at hs2
    rcases List.mem_map.mp hs2 with ⟨s, hs, rfl⟩
    exact (hL_not_cross_box c0 Kc hKc_ge2 hPKc hminKc s hs (M_ext a0) a0 sb hsb).2
  have hcp_box : crossingsParity (boxWalkEven t0 k (M_ext a0) a0) (boxWalkOdd t0 k (M_ext c0) c0) = true := by
    have hbo_eq : boxWalkOdd t0 k (M_ext c0) c0 =
        shiftWalk (4 * (t0 : Int)) (4 * (k : Int)) (shiftWalk 1 1 (boxWalkEven0 (M_ext c0) c0)) := by
      dsimp [boxWalkOdd, shiftWalk]; rw [List.map_map]; congr 1; funext s; simp [shiftStep]; omega
    dsimp [boxWalkEven]; rw [hbo_eq, shiftWalk_crossingsParity]
    have hall := boxWalkEven0_crosses_odd_aux
    rw [List.all_eq_true] at hall
    have h1 := hall (M_ext a0) (List.mem_finRange _)
    rw [List.all_eq_true] at h1
    have h2 := h1 a0 (List.mem_finRange _)
    rw [List.all_eq_true] at h2
    have h3 := h2 (M_ext c0) (List.mem_finRange _)
    rw [List.all_eq_true] at h3
    have h4 := h3 c0 (List.mem_finRange _)
    have hcross_symm : chordsCrossGeom6 (M_ext a0) a0 (M_ext c0) c0 = true := by
      dsimp [chordsCrossGeom6] at hcross ⊢
      simpa [Nat.min_comm, Nat.max_comm] using hcross
    simp [hcross_symm] at h4
    exact h4
  have hcp_W1_W2_false : crossingsParity W1 W2 = false :=
    crossingsParity_closedWalk W1 W2 hW1_closed hW1_even hW2_closed hW2_odd
  have hcp_W1_W2_true : crossingsParity W1 W2 = true := by
    dsimp [W1, W2]
    rw [crossingsParity_append_left, crossingsParity_append_right, crossingsParity_append_right]
    rw [hcp_La_Lc, hcp_La_boxOdd, hcp_boxEven_Lc, hcp_box]
    rfl
  rw [hcp_W1_W2_false] at hcp_W1_W2_true
  cases hcp_W1_W2_true

theorem wordStep_braid_orbitCount_mod4 (n : Nat) (hodd : n % 2 = 1)
    (u v : List Nat) (hred : IsReducedFor (revList n) u)
    (p q : List Nat) (k : Nat)
    (hu : u = p ++ [k, k + 1, k] ++ q) (hv : v = p ++ [k + 1, k, k + 1] ++ q) :
    orbitCount (pairingPerm n u) % 4 = orbitCount (pairingPerm n v) % 4 := by
  subst hu hv
  let u := p ++ [k, k + 1, k] ++ q
  let v := p ++ [k + 1, k, k + 1] ++ q
  let xs := applySwaps p (revList n)
  have hk : k + 2 < xs.length := braid_hk_lt n p q k hred
  have hlt_xs : ∀ z ∈ xs, z < n := applySwaps_mem_lt p (revList n) (revList_mem_lt n)
  have hnd_xs : xs.Nodup := applySwaps_nodup p (revList n) (revList_nodup n)
  have ha : xs[k]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
  have hb : xs[k + 1]'(by omega) < n := hlt_xs _ (List.getElem_mem _)
  have hc : xs[k + 2]'hk < n := hlt_xs _ (List.getElem_mem _)
  have hab : xs[k]'(by omega) ≠ xs[k + 1]'(by omega) := nodup_getElem_ne hnd_xs (by omega) (by omega) (by omega)
  have hac : xs[k]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
  have hbc : xs[k + 1]'(by omega) ≠ xs[k + 2]'hk := nodup_getElem_ne hnd_xs (by omega) hk (by omega)
  let P := portHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc
  let S : Fin (n * (n - 1)) → Bool := fun x => decide (∃ i : Fin 6, P i = x)
  have hP_inj : ∀ i j : Fin 6, P i = P j → i = j := portHE_inj n _ _ _ ha hb hc hab hac hbc
  let pa := decide ((lineHalfEdgesAux n (xs[k]'(by omega)) p (revList n)).length % 2 = 1)
  let pb := decide ((lineHalfEdgesAux n (xs[k + 1]'(by omega)) p (revList n)).length % 2 = 1)
  let pc := decide ((lineHalfEdgesAux n (xs[k + 2]'hk) p (revList n)).length % 2 = 1)
  let τ := tauHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc pa pb pc
  let σ := applyParitySwaps6 pa pb pc
  have hweq : WordEquiv u v := by
    apply WordEquiv.step
    have : ∀ p0 : List Nat, WordStep (p0 ++ [k, k + 1, k] ++ q) (p0 ++ [k + 1, k, k + 1] ++ q) := by
      intro p0; induction p0 with
      | nil => exact WordStep.braidL k q
      | cons hd tl ih => exact WordStep.congr hd ih
    exact this p
  have hred_v : IsReducedFor (revList n) v := (wordEquiv_isReducedFor hweq).mp hred
  let πu := pairingPerm n u
  let πuInv := fun x => ivertFin n (ilineFin n u x)
  let πv := pairingPerm n v
  let πvInv := fun x => ivertFin n (ilineFin n v x)
  have hu1 : ∀ x, πuInv (πu x) = x := fun x => by
    dsimp [πu, πuInv, pairingPerm]; rw [ilineFin_invol n hodd u hred, ivertFin_invol]
  have hu2 : ∀ x, πu (πuInv x) = x := fun x => by
    dsimp [πu, πuInv, pairingPerm]; rw [ivertFin_invol, ilineFin_invol n hodd u hred]
  have hv1 : ∀ x, πvInv (πv x) = x := fun x => by
    dsimp [πv, πvInv, pairingPerm]; rw [ilineFin_invol n hodd v hred_v, ivertFin_invol]
  have hv2 : ∀ x, πv (πvInv x) = x := fun x => by
    dsimp [πv, πvInv, pairingPerm]; rw [ivertFin_invol, ilineFin_invol n hodd v hred_v]
  rw [orbitCount_split πu πuInv hu1 hu2 S, orbitCount_split πv πvInv hv1 hv2 S]
  have hdisj := orbitCountDisjoint_braid n hodd p q k hred
  dsimp at hdisj
  dsimp [πu, πv] at *
  rw [hdisj]
  -- Now compare orbitCountOn (firstReturn πu S) S and orbitCountOn (firstReturn πv S) S!
  let M_ext : Fin 6 → Fin 6 := fun i => portIdx P (firstReturn πu S (P (ivert6 i)))
  let M' : Fin 6 → Fin 6 := comp6 σ (comp6 M_ext σ)
  have hPV : ∀ x, S (ivertFin n x) = S x := fun x => by
    by_cases hx : S x = true
    · rcases decide_eq_true_eq.mp hx with ⟨i, rfl⟩
      rw [hx]; dsimp [S]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
      rw [decide_eq_true_eq]; exact ⟨ivert6 i, rfl⟩
    · have hxf : S x = false := Bool.eq_false_iff.mpr hx
      rw [hxf, Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
      rintro ⟨i, hi⟩
      have h' := congrArg (ivertFin n) hi
      rw [ivertFin_invol, ivertFin_portHE n _ _ _ ha hb hc hab hac hbc] at h'
      exact hx (by dsimp [S]; rw [decide_eq_true_eq]; exact ⟨ivert6 i, h'⟩)
  have hM_invol : ∀ i, M_ext (M_ext i) = i := by
    intro i
    dsimp [M_ext]
    have hSiv : S (P (ivert6 i)) = true := decide_eq_true_eq.mpr ⟨ivert6 i, rfl⟩
    rcases firstReturn_spec πu πuInv hu1 S (P (ivert6 i)) hSiv with ⟨_, _, _, hP_fr, _, hfr⟩
    have hspec1 : P (portIdx P (firstReturn πu S (P (ivert6 i)))) = firstReturn πu S (P (ivert6 i)) :=
      portIdx_spec P _ (by rw [hfr]; exact hP_fr)
    have hV_spec : P (ivert6 (portIdx P (firstReturn πu S (P (ivert6 i))))) =
        ivertFin n (firstReturn πu S (P (ivert6 i))) := by
      dsimp [P]
      rw [← ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
      exact congrArg (ivertFin n) hspec1
    rw [hV_spec]
    have hSi : S (P i) = true := decide_eq_true_eq.mpr ⟨i, rfl⟩
    have hinv := firstReturn_invol_port (ilineFin n u) (ivertFin n)
      (ilineFin_invol n hodd u hred) (ivertFin_invol n) S hPV (P i) hSi
    dsimp [P] at hinv
    rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc] at hinv
    change firstReturn πu S (ivertFin n (firstReturn πu S (P (ivert6 i)))) = P i at hinv
    rw [hinv]
    exact portIdx_port P hP_inj i
  have hM_fpf : ∀ i, M_ext i ≠ i := by
    intro i heq
    have hSiv : S (P (ivert6 i)) = true := decide_eq_true_eq.mpr ⟨ivert6 i, rfl⟩
    rcases firstReturn_spec πu πuInv hu1 S (P (ivert6 i)) hSiv with ⟨K, hK_pos, _, hP_fr, _, hfr⟩
    have hspec1 : P (M_ext i) = firstReturn πu S (P (ivert6 i)) := by
      dsimp [M_ext]; exact portIdx_spec P _ (by rw [hfr]; exact hP_fr)
    rw [heq, hfr] at hspec1
    have hK_eq : iterFun πu K (P (ivert6 i)) =
        iterFun πu (K - 1) (ilineFin n u (P i)) := by
      have hK1 : K = (K - 1) + 1 := by omega
      rw [hK1]
      have hshift : ∀ m z, iterFun πu (m + 1) z = iterFun πu m (πu z) := by
        intro m; induction m with | zero => intro z; rfl | succ m ih => intro z; rw [iterFun_succ_inner]
      rw [hshift]
      dsimp [πu, pairingPerm, P]; rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
    rw [hK_eq] at hspec1
    exact fpf_alt_ne (ilineFin n u) (ivertFin n)
      (ilineFin_invol n hodd u hred) (ilineFin_ne_self n hodd u hred)
      (ivertFin_invol n) (ivertFin_ne_self n) (K - 1) (P i) hspec1.symm
  have hFu_Q : ∀ i : Fin 6, firstReturn πu S (P i) = P (comp6 M_ext ivert6 i) := by
    intro i
    dsimp [comp6, M_ext]
    have hSi : S (P i) = true := decide_eq_true_eq.mpr ⟨i, rfl⟩
    rcases firstReturn_spec πu πuInv hu1 S (P i) hSi with ⟨_, _, _, hP_fr2, _, hfr2⟩
    rw [ivert6_invol]
    exact (portIdx_spec P _ (by rw [hfr2]; exact hP_fr2)).symm
  have hconj := braid_ilineFin_conj n hodd p q k hred
  dsimp only at hconj
  have hFv_Q : ∀ i : Fin 6, firstReturn πv S (P i) = P (comp6 M' ivert6 i) := by
    intro i
    have hfr_conj : firstReturn πv S (P i) = τ (firstReturn πu S (P (ivert6 (σ (ivert6 i))))) := by
      apply firstReturn_conj_port πu πuInv πv πvInv τ hu1 hv1 S
      · intro z
        by_cases hSz : S z = true
        · rcases decide_eq_true_eq.mp hSz with ⟨j, rfl⟩
          rw [hSz]; dsimp [S, τ, P]; rw [tauHE_portHE, decide_eq_true_eq]; exact ⟨σ j, rfl⟩
        · have hzf : S z = false := Bool.eq_false_iff.mpr hSz
          rw [hzf, Bool.eq_false_iff]; dsimp [S]; rw [decide_eq_true_eq]
          rintro ⟨j, hj⟩
          have h' := congrArg τ hj
          dsimp [τ] at h'
          rw [tauHE_invol, show tauHE n (xs[k]'(by omega)) (xs[k + 1]'(by omega)) (xs[k + 2]'hk) ha hb hc hab hac hbc pa pb pc (P j) = P (σ j) from by dsimp [P]; rw [tauHE_portHE]] at h'
          exact hSz (decide_eq_true_eq.mpr ⟨σ j, h'⟩)
      · intro z hz
        apply tauHE_of_not_port
        intro j hj; exact Bool.eq_false_iff.mp hz (decide_eq_true_eq.mpr ⟨j, hj.symm⟩)
      · intro z hz
        have hSz_iv : S (ivertFin n z) = false := by rw [hPV]; exact hz
        have hτ1 : τ (ivertFin n z) = ivertFin n z := by
          apply tauHE_of_not_port; intro j hj; exact Bool.eq_false_iff.mp hSz_iv (decide_eq_true_eq.mpr ⟨j, hj.symm⟩)
        dsimp [τ] at hτ1
        dsimp [πv, πu, pairingPerm, τ]; rw [hconj, hτ1]
      · exact decide_eq_true_eq.mpr ⟨i, rfl⟩
      · exact decide_eq_true_eq.mpr ⟨ivert6 (σ (ivert6 i)), rfl⟩
      · dsimp [πv, πu, pairingPerm, τ, P]
        rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc]
        rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol]
        rw [hconj, tauHE_portHE]
    rw [hfr_conj, hFu_Q (ivert6 (σ (ivert6 i)))]
    dsimp [comp6]
    rw [ivert6_invol]
    dsimp [τ, P]; rw [tauHE_portHE]
    congr 1
  have hM'_invol : ∀ i, M' (M' i) = i := fun i => by
    dsimp [M', comp6, σ]; rw [applyParitySwaps6_invol, hM_invol, applyParitySwaps6_invol]
  have hQ_u_inv : ∀ i, comp6 ivert6 M_ext (comp6 M_ext ivert6 i) = i := fun i => by
    dsimp [comp6]; rw [hM_invol, ivert6_invol]
  have hQ_v_inv : ∀ i, comp6 ivert6 M' (comp6 M' ivert6 i) = i := fun i => by
    dsimp [comp6]; rw [hM'_invol, ivert6_invol]
  -- Global inverse wrapper for orbitCountOn_port_eq
  let Fu' : Fin (n * (n - 1)) → Fin (n * (n - 1)) := fun x => if S x then firstReturn πu S x else x
  let Fu'Inv : Fin (n * (n - 1)) → Fin (n * (n - 1)) := fun x => if S x then P (comp6 ivert6 M_ext (portIdx P x)) else x
  let Fv' : Fin (n * (n - 1)) → Fin (n * (n - 1)) := fun x => if S x then firstReturn πv S x else x
  let Fv'Inv : Fin (n * (n - 1)) → Fin (n * (n - 1)) := fun x => if S x then P (comp6 ivert6 M' (portIdx P x)) else x
  have horb_wrap : ∀ (F F' : Fin (n * (n - 1)) → Fin (n * (n - 1))),
      (∀ x, S x = true → F' x = F x) →
      (∀ x, S x = true → S (F x) = true) →
      orbitCountOn F' S = orbitCountOn F S := by
    intro F F' hagree hclosed
    have hiter_eq : ∀ x, S x = true → ∀ m, iterFun F' m x = iterFun F m x := by
      intro x hx m
      induction m with
      | zero => rfl
      | succ m ih =>
        have hSm : S (iterFun F m x) = true := by
          clear ih
          induction m with
          | zero => exact hx
          | succ m ihm => exact hclosed _ ihm
        change F' (iterFun F' m x) = F (iterFun F m x)
        rw [ih, hagree _ hSm]
    dsimp [orbitCountOn]
    congr 1
    apply List.filter_congr
    intro x _
    cases hx : S x
    · rfl
    · simp only [Bool.true_and]
      have hmin_iff : isMinInOrbit F' x = isMinInOrbit F x := by
        dsimp [isMinInOrbit]
        rw [Bool.eq_iff_iff]
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
        constructor
        · intro h m hm; rw [← hiter_eq x hx m]; exact h m hm
        · intro h m hm; rw [hiter_eq x hx m]; exact h m hm
      rw [hmin_iff]
  have hu_wrap : orbitCountOn Fu' S = orbitCountOn (firstReturn πu S) S :=
    horb_wrap (firstReturn πu S) Fu'
      (fun x hx => if_pos hx)
      (fun x hx => by
        rcases firstReturn_spec πu πuInv hu1 S x hx with ⟨_, _, _, hP_fr, _, hfr⟩
        rw [hfr]; exact hP_fr)
  have hv_wrap : orbitCountOn Fv' S = orbitCountOn (firstReturn πv S) S :=
    horb_wrap (firstReturn πv S) Fv'
      (fun x hx => if_pos hx)
      (fun x hx => by
        rcases firstReturn_spec πv πvInv hv1 S x hx with ⟨_, _, _, hP_fr, _, hfr⟩
        rw [hfr]; exact hP_fr)
  have hu'_inv : ∀ x, Fu'Inv (Fu' x) = x := by
    intro x
    by_cases hx : S x = true
    · rcases decide_eq_true_eq.mp hx with ⟨i, rfl⟩
      dsimp [Fu', Fu'Inv]
      rw [if_pos hx, hFu_Q i]
      have hS2 : S (P (comp6 M_ext ivert6 i)) = true := decide_eq_true_eq.mpr ⟨_, rfl⟩
      rw [if_pos hS2, portIdx_port P hP_inj, hQ_u_inv i]
    · dsimp [Fu', Fu'Inv]; rw [if_neg hx, if_neg hx]
  have hv'_inv : ∀ x, Fv'Inv (Fv' x) = x := by
    intro x
    by_cases hx : S x = true
    · rcases decide_eq_true_eq.mp hx with ⟨i, rfl⟩
      dsimp [Fv', Fv'Inv]
      rw [if_pos hx, hFv_Q i]
      have hS2 : S (P (comp6 M' ivert6 i)) = true := decide_eq_true_eq.mpr ⟨_, rfl⟩
      rw [if_pos hS2, portIdx_port P hP_inj, hQ_v_inv i]
    · dsimp [Fv', Fv'Inv]; rw [if_neg hx, if_neg hx]
  have hu'_Q : ∀ i : Fin 6, Fu' (P i) = P (comp6 M_ext ivert6 i) := fun i => by
    dsimp [Fu']; rw [if_pos (decide_eq_true_eq.mpr ⟨i, rfl⟩), hFu_Q i]
  have hv'_Q : ∀ i : Fin 6, Fv' (P i) = P (comp6 M' ivert6 i) := fun i => by
    dsimp [Fv']; rw [if_pos (decide_eq_true_eq.mpr ⟨i, rfl⟩), hFv_Q i]
  rw [← hu_wrap, ← hv_wrap]
  rw [orbitCountOn_port_eq Fu' Fu'Inv hu'_inv P hP_inj (comp6 M_ext ivert6) (comp6 ivert6 M_ext) hQ_u_inv hu'_Q]
  rw [orbitCountOn_port_eq Fv' Fv'Inv hv'_inv P hP_inj (comp6 M' ivert6) (comp6 ivert6 M') hQ_v_inv hv'_Q]
  -- Helper for pa/pb/pc = false
  have hbraid_line := lineHalfEdgesAux_braid_3 n k xs hk hlt_xs hnd_xs
  dsimp at hbraid_line
  have hM_even_pair : ∀ (i0 i1 : Fin 6) (l : Nat) (hl : l < n),
      lineHalfEdgesAux n l u (revList n) =
        lineHalfEdgesAux n l p (revList n) ++ [P i0, P i1] ++
          lineHalfEdgesAux n l q (applySwaps [k, k + 1, k] xs) →
      (lineHalfEdgesAux n l p (revList n)).length % 2 = 0 →
      M_ext i0 = i1 := by
    intro i0 i1 l hl hline heven
    have hadj_mem : (P i0, P i1) ∈ adjPairs (lineHalfEdges n l u) := by
      dsimp [lineHalfEdges]; rw [hline, adjPairs_append_odd _ _ (P i0) (P i1) heven]
      simp
    have hall_mem : (P i0, P i1) ∈ allLinePairs n u := by
      rw [allLinePairs_mem_iff]; exact ⟨l, hl, hadj_mem⟩
    have hil : ilineFin n u (P i0) = P i1 := ilineFin_eq_of_mem n u hred (P i0) (P i1) hall_mem
    have hstep1 : πu (P (ivert6 i0)) = P i1 := by
      dsimp [πu, pairingPerm, P]
      rw [ivertFin_portHE n _ _ _ ha hb hc hab hac hbc, ivert6_invol, hil]
    have hS1 : S (P i1) = true := decide_eq_true_eq.mpr ⟨i1, rfl⟩
    have hfr1 : firstReturn πu S (P (ivert6 i0)) = P i1 := by
      have hS0 : S (P (ivert6 i0)) = true := decide_eq_true_eq.mpr ⟨ivert6 i0, rfl⟩
      rcases firstReturn_spec πu πuInv hu1 S (P (ivert6 i0)) hS0 with ⟨K, hK_pos, _, _, hmin, hfr⟩
      have hK1 : K = 1 := by
        apply Classical.byContradiction
        intro hne
        have h1_lt : 1 < K := by omega
        have hS_false := hmin 1 (by omega) h1_lt
        have h1_eq : iterFun πu 1 (P (ivert6 i0)) = P i1 := hstep1
        rw [h1_eq, hS1] at hS_false; cases hS_false
      rw [hfr, hK1]; exact hstep1
    dsimp [M_ext]; rw [hfr1, portIdx_port P hP_inj]
  have hpa_false : pa = false → M_ext 0 = 1 := by
    intro hpf
    have heven : (lineHalfEdgesAux n (xs[k]'(by omega)) p (revList n)).length % 2 = 0 := by
      dsimp [pa] at hpf; have := of_decide_eq_false hpf; omega
    have hline : lineHalfEdgesAux n (xs[k]'(by omega)) u (revList n) =
        lineHalfEdgesAux n (xs[k]'(by omega)) p (revList n) ++ [P 0, P 1] ++
          lineHalfEdgesAux n (xs[k]'(by omega)) q (applySwaps [k, k + 1, k] xs) := by
      dsimp [u]
      rw [List.append_assoc, lineHalfEdgesAux_append, lineHalfEdgesAux_append]
      rw [hbraid_line.1.1, List.append_assoc]
    exact hM_even_pair 0 1 (xs[k]'(by omega)) ha hline heven
  have hpb_false : pb = false → M_ext 2 = 3 := by
    intro hpf
    have heven : (lineHalfEdgesAux n (xs[k + 1]'(by omega)) p (revList n)).length % 2 = 0 := by
      dsimp [pb] at hpf; have := of_decide_eq_false hpf; omega
    have hline : lineHalfEdgesAux n (xs[k + 1]'(by omega)) u (revList n) =
        lineHalfEdgesAux n (xs[k + 1]'(by omega)) p (revList n) ++ [P 2, P 3] ++
          lineHalfEdgesAux n (xs[k + 1]'(by omega)) q (applySwaps [k, k + 1, k] xs) := by
      dsimp [u]
      rw [List.append_assoc, lineHalfEdgesAux_append, lineHalfEdgesAux_append]
      rw [hbraid_line.2.1.1, List.append_assoc]
    exact hM_even_pair 2 3 (xs[k + 1]'(by omega)) hb hline heven
  have hpc_false : pc = false → M_ext 4 = 5 := by
    intro hpf
    have heven : (lineHalfEdgesAux n (xs[k + 2]'hk) p (revList n)).length % 2 = 0 := by
      dsimp [pc] at hpf; have := of_decide_eq_false hpf; omega
    have hline : lineHalfEdgesAux n (xs[k + 2]'hk) u (revList n) =
        lineHalfEdgesAux n (xs[k + 2]'hk) p (revList n) ++ [P 4, P 5] ++
          lineHalfEdgesAux n (xs[k + 2]'hk) q (applySwaps [k, k + 1, k] xs) := by
      dsimp [u]
      rw [List.append_assoc, lineHalfEdgesAux_append, lineHalfEdgesAux_append]
      rw [hbraid_line.2.2.1.1, List.append_assoc]
    exact hM_even_pair 4 5 (xs[k + 2]'hk) hc hline heven
  have hnc_true : pa = true → pb = true → pc = true → isNonCrossingGeom6 M_ext = true := by
    intro hpa_t hpb_t hpc_t
    exact braid_firstReturn_noncrossing n hodd p q k hred hpa_t hpb_t hpc_t
  have hgen := braid_six_port_parity_general M_ext hM_invol hM_fpf pa pb pc hpa_false hpb_false hpc_false hnc_true
  change orbitCount (comp6 M_ext ivert6) % 4 = orbitCount (comp6 M' ivert6) % 4 at hgen
  have hadd : ∀ a b d : Nat, a % 4 = b % 4 → (d + a) % 4 = (d + b) % 4 := fun a b d h => by omega
  exact hadd _ _ _ hgen

theorem isReducedFor_of_wordStep {xs u v : List Nat} (hred : IsReducedFor xs u) (hstep : WordStep u v) :
    IsReducedFor xs v := by
  refine ⟨(wordStep_validWord hstep).mp hred.1, ?_, ?_⟩
  · rw [← wordStep_applySwaps hstep xs hred.1]; exact hred.2.1
  · rw [← wordStep_length hstep]; exact hred.2.2

theorem isReducedFor_of_wordEquiv {xs u v : List Nat} (hred : IsReducedFor xs u) (heq : WordEquiv u v) :
    IsReducedFor xs v := by
  induction heq with
  | refl => exact hred
  | step hs => exact isReducedFor_of_wordStep hred hs
  | symm hs ih =>
    have hboth : ∀ {a b}, WordEquiv a b → (IsReducedFor xs a ↔ IsReducedFor xs b) := by
      intro a b hab
      induction hab with
      | refl => exact Iff.rfl
      | step hst =>
        refine ⟨fun ha => isReducedFor_of_wordStep ha hst, fun hb => ?_⟩
        refine ⟨(wordStep_validWord hst).mpr hb.1, ?_, ?_⟩
        · rw [wordStep_applySwaps hst xs ((wordStep_validWord hst).mpr hb.1)]; exact hb.2.1
        · rw [wordStep_length hst]; exact hb.2.2
      | symm _ ihs => exact ihs.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
    exact (hboth hs).mpr hred
  | trans _ _ ih1 ih2 => exact ih2 (ih1 hred)

theorem wordStep_prefix_form {u v : List Nat} (hstep : WordStep u v) :
    (∃ p q j k, (j + 2 ≤ k ∨ k + 2 ≤ j) ∧ u = p ++ [j, k] ++ q ∧ v = p ++ [k, j] ++ q) ∨
    (∃ p q k, u = p ++ [k, k + 1, k] ++ q ∧ v = p ++ [k + 1, k, k + 1] ++ q) ∨
    (∃ p q k, u = p ++ [k + 1, k, k + 1] ++ q ∧ v = p ++ [k, k + 1, k] ++ q) := by
  induction hstep with
  | comm j k hjk suff =>
    exact Or.inl ⟨[], suff, j, k, hjk, rfl, rfl⟩
  | braidL k suff =>
    exact Or.inr (Or.inl ⟨[], suff, k, rfl, rfl⟩)
  | braidR k suff =>
    exact Or.inr (Or.inr ⟨[], suff, k, rfl, rfl⟩)
  | congr a _ ih =>
    rcases ih with ⟨p, q, j, k, hjk, hu, hv⟩ | ⟨p, q, k, hu, hv⟩ | ⟨p, q, k, hu, hv⟩
    · exact Or.inl ⟨a :: p, q, j, k, hjk, congrArg (a :: ·) hu, congrArg (a :: ·) hv⟩
    · exact Or.inr (Or.inl ⟨a :: p, q, k, congrArg (a :: ·) hu, congrArg (a :: ·) hv⟩)
    · exact Or.inr (Or.inr ⟨a :: p, q, k, congrArg (a :: ·) hu, congrArg (a :: ·) hv⟩)

theorem wordStep_orbitCount_mod4 (n : Nat) (hodd : n % 2 = 1) {u v : List Nat}
    (hred : IsReducedFor (revList n) u) (hstep : WordStep u v) :
    orbitCount (pairingPerm n u) % 4 = orbitCount (pairingPerm n v) % 4 := by
  rcases wordStep_prefix_form hstep with ⟨p, q, j, k, hjk, hu, hv⟩ | ⟨p, q, k, hu, hv⟩ | ⟨p, q, k, hu, hv⟩
  · exact congrArg (· % 4) (wordStep_comm_orbitCount n u v hred p q j k hjk hu hv)
  · exact wordStep_braid_orbitCount_mod4 n hodd u v hred p q k hu hv
  · have hred' : IsReducedFor (revList n) v := isReducedFor_of_wordStep hred hstep
    exact (wordStep_braid_orbitCount_mod4 n hodd v u hred' p q k hv hu).symm

theorem wordEquiv_orbitCount_mod4 (n : Nat) (hodd : n % 2 = 1) {u v : List Nat}
    (heq : WordEquiv u v) :
    IsReducedFor (revList n) u →
    orbitCount (pairingPerm n u) % 4 = orbitCount (pairingPerm n v) % 4 := by
  induction heq with
  | refl => intro _; rfl
  | step hstep => intro hred; exact wordStep_orbitCount_mod4 n hodd hred hstep
  | symm h ih =>
    intro hred
    exact (ih (isReducedFor_of_wordEquiv hred (WordEquiv.symm h))).symm
  | trans h1 _ ih1 ih2 =>
    intro hred
    exact (ih1 hred).trans (ih2 (isReducedFor_of_wordEquiv hred h1))

end MO513798
