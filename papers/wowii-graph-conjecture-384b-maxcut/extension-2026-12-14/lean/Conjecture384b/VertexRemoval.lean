/-
Conjecture384b.VertexRemoval: Theorem 4 (Vertex-Removal Max-Cut Improvement).
Fixing `u ∈ V_3` in `D` and taking a local Max Cut on `G - u` yields
`2 * |D| ≤ 2 * n - (|V_3| - 1 + |N_2(u)|)`, where `N_2(u)` is the set of
degree-2 neighbors of `u`. This closes all graphs with `|N_2(u)| ≥ 3`,
or `|N_2(u)| ≥ 2` when `|V_3|` is even.
-/
import Conjecture384b.Triangles
namespace Conjecture384b
namespace SGraph
/-- Graph `G` with all edges incident to `u` removed (`G - u`). -/
def deleteVertex {n : Nat} (G : SGraph n) (u : Fin n) : SGraph n where
  adj a b := if a = u || b = u then false else G.adj a b
  symm a b := by
    by_cases ha : a = u <;> by_cases hb : b = u <;> simp [ha, hb, G.symm]
  loopless a := by
    by_cases ha : a = u <;> simp [ha, G.loopless]
private theorem countP_congr_mem {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x, x ∈ l → p x = q x) → l.countP p = l.countP q := by
  intro l h
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    have ha : p a = q a := h a (List.mem_cons_self)
    have has : as.countP p = as.countP q := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [ha, has]
private theorem countP_mono_mem {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x, x ∈ l → p x = true → q x = true) → l.countP p ≤ l.countP q := by
  intro l h
  induction l with
  | nil => simp
  | cons a as ih =>
    simp only [List.countP_cons]
    have has : as.countP p ≤ as.countP q := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    cases hpa : p a <;> cases hqa : q a
    · simp; omega
    · simp; omega
    · exact absurd (h a List.mem_cons_self hpa) (by rw [hqa]; decide)
    · simp; omega
private theorem deg_deleteVertex_of_adj {n : Nat} (G : SGraph n) {u v : Fin n}
    (hvu : v ≠ u) (hadj : G.adj v u = true) :
    (G.deleteVertex u).deg v + 1 = G.deg v := by
  unfold deg deleteVertex countV
  have hmem : u ∈ List.finRange n := List.mem_finRange u
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ l : List (Fin n), l.Nodup →
      l.countP (fun x => if v = u || x = u then false else G.adj v x) + (if u ∈ l then 1 else 0) =
      l.countP (fun x => G.adj v x) by
    have h := this (List.finRange n) hnd
    simpa [hmem] using h
  intro l hlnd
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.nodup_cons] at hlnd
    have ih' := ih hlnd.2
    simp only [List.countP_cons, List.mem_cons]
    by_cases hyu : y = u
    · subst hyu
      have hnot : y ∉ ys := hlnd.1
      have heq : ys.countP (fun x => if v = y || x = y then false else G.adj v x) =
          ys.countP (fun x => G.adj v x) := by
        apply countP_congr_mem
        intro x hx
        have hxy : x ≠ y := fun h => hnot (h ▸ hx)
        simp [hvu, hxy]
      simp only [hnot, true_or, ↓reduceIte, Nat.add_zero] at ih' ⊢
      rw [heq]
      simp [hadj]
    · have huy : u ≠ y := Ne.symm hyu
      have hfalse1 : (decide (v = u) || decide (y = u)) = false := by simp [hvu, hyu]
      simp only [hfalse1, Bool.false_eq_true, ↓reduceIte]
      by_cases hmem_ys : u ∈ ys
      · simp [huy, hmem_ys] at ih' ⊢; omega
      · simp [huy, hmem_ys] at ih' ⊢; omega
private theorem deg_deleteVertex_of_not_adj {n : Nat} (G : SGraph n) {u v : Fin n}
    (hvu : v ≠ u) (hadj : G.adj v u = false) :
    (G.deleteVertex u).deg v = G.deg v := by
  unfold deg deleteVertex countV
  apply countP_congr_mem
  intro x _
  by_cases hxu : x = u
  · subst hxu; simp [hadj]
  · simp [hvu, hxu]
private theorem degIn_deleteVertex_add_one_le {n : Nat} (G : SGraph n) (u v : Fin n)
    (D : Fin n → Bool) (p : Fin n → Bool)
    (hvu : v ≠ u) (hadj : G.adj v u = true) (hDu : D u = true)
    (hp : ∀ x, x ≠ u → p x = true → D x = true) :
    (G.deleteVertex u).degIn v p + 1 ≤ G.degIn v D := by
  unfold degIn deleteVertex countV
  have hmem : u ∈ List.finRange n := List.mem_finRange u
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ l : List (Fin n), l.Nodup →
      l.countP (fun x => (if v = u || x = u then false else G.adj v x) && p x) + (if u ∈ l then 1 else 0) ≤
      l.countP (fun x => G.adj v x && D x) by
    have h := this (List.finRange n) hnd
    simpa [hmem] using h
  intro l hlnd
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.nodup_cons] at hlnd
    have ih' := ih hlnd.2
    simp only [List.countP_cons, List.mem_cons]
    by_cases hyu : y = u
    · subst hyu
      have hnot : y ∉ ys := hlnd.1
      have hle_ys : ys.countP (fun x => (if v = y || x = y then false else G.adj v x) && p x) ≤
          ys.countP (fun x => G.adj v x && D x) := by
        apply countP_mono_mem
        intro x hx hpx
        have hxy : x ≠ y := fun h => hnot (h ▸ hx)
        simp [hvu, hxy] at hpx
        simp [hpx.1, hp x hxy hpx.2]
      simp only [hnot, true_or, ↓reduceIte, Nat.add_zero] at ih' ⊢
      have hL : (if ((if (decide (v = y) || decide True) = true then false else G.adj v y) && p y) = true then 1 else 0) = 0 := by
        simp
      have hR : (if (G.adj v y && D y) = true then 1 else 0) = 1 := by
        simp [hadj, hDu]
      rw [hL, hR]
      omega
    · have huy : u ≠ y := Ne.symm hyu
      have hfalse1 : (decide (v = u) || decide (y = u)) = false := by simp [hvu, hyu]
      simp only [hfalse1, Bool.false_eq_true, ↓reduceIte]
      have hstep : (if (G.adj v y && p y) = true then 1 else 0) ≤
          (if (G.adj v y && D y) = true then 1 else 0) := by
        cases G.adj v y <;> cases hpy : p y <;> cases hDy : D y <;> simp
        exact absurd (hp y hyu hpy) (by rw [hDy]; decide)
      by_cases hmem_ys : u ∈ ys
      · simp only [huy, hmem_ys, false_or, ↓reduceIte] at ih' ⊢; omega
      · simp only [huy, hmem_ys, false_or, ↓reduceIte, Nat.add_zero] at ih' ⊢; omega
private theorem degIn_deleteVertex_le {n : Nat} (G : SGraph n) (u v : Fin n)
    (D : Fin n → Bool) (p : Fin n → Bool)
    (hvu : v ≠ u) (hp : ∀ x, x ≠ u → p x = true → D x = true) :
    (G.deleteVertex u).degIn v p ≤ G.degIn v D := by
  unfold degIn deleteVertex
  apply countV_mono
  intro x hx
  simp only [Bool.and_eq_true] at hx ⊢
  by_cases hxu : x = u
  · subst hxu; simp at hx
  · have hfalse1 : (decide (v = u) || decide (x = u)) = false := by simp [hvu, hxu]
    simp [hfalse1] at hx
    exact ⟨hx.1, hp x hxu hx.2⟩
/-- Degree-2 neighbors of `u`. -/
def deg2Neighbors {n : Nat} (G : SGraph n) (u : Fin n) (w : Fin n) : Bool :=
  G.adj u w && decide (G.deg w = 2)
private theorem countV_beq_self {n : Nat} (u : Fin n) :
    countV n (fun v => v == u) = 1 := by
  rw [← sumV_bool_eq_countV]
  unfold sumV
  have hmem : u ∈ List.finRange n := List.mem_finRange u
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ l : List (Fin n), l.Nodup → u ∈ l →
      (l.map (fun v => if v = u then 1 else 0)).sum = 1 by
    have heq : (fun v : Fin n => if (v == u) = true then 1 else 0) = (fun v => if v = u then 1 else 0) := by
      funext v; by_cases hv : v = u <;> simp [hv]
    rw [heq]
    exact this (List.finRange n) hnd hmem
  intro l hlnd hum
  induction l with
  | nil => cases hum
  | cons x xs ih =>
    simp only [List.nodup_cons] at hlnd
    simp only [List.mem_cons] at hum
    simp only [List.map_cons, List.sum_cons]
    by_cases hxu : x = u
    · subst hxu
      have hnot : x ∉ xs := hlnd.1
      have hzero : ∀ ys : List (Fin n), x ∉ ys → (ys.map (fun v => if v = x then 1 else 0)).sum = 0 := by
        intro ys hny
        induction ys with
        | nil => simp
        | cons y ys' ihy =>
          simp only [List.mem_cons, not_or] at hny
          have hyx : y ≠ x := Ne.symm hny.1
          simp only [List.map_cons, List.sum_cons, hyx, ↓reduceIte]
          rw [Nat.zero_add]; exact ihy hny.2
      rw [hzero xs hnot]
      simp
    · have huxs : u ∈ xs := hum.resolve_left (Ne.symm hxu)
      rw [ih hlnd.2 huxs]
      simp [hxu]
private theorem countV3_add_deg2Neighbors_le {n : Nat} (G : SGraph n) (u : Fin n) :
    G.countV3 + countV n (G.deg2Neighbors u) ≤ n := by
  have hdisj : ∀ v, (G.V3 v && G.deg2Neighbors u v) = false := by
    intro v
    cases hv3 : G.V3 v
    · rfl
    · cases hWv : G.deg2Neighbors u v
      · rfl
      · unfold V3 at hv3
        unfold deg2Neighbors at hWv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hv3 hWv
        omega
  have hor : countV n (fun v => G.V3 v || G.deg2Neighbors u v) =
      G.countV3 + countV n (G.deg2Neighbors u) := by
    rw [countV_split n (fun v => G.V3 v || G.deg2Neighbors u v) (V3 G)]
    have ha : (fun v => (G.V3 v || G.deg2Neighbors u v) && G.V3 v) = V3 G := by
      funext v; cases G.V3 v <;> cases G.deg2Neighbors u v <;> rfl
    have hb : (fun v => (G.V3 v || G.deg2Neighbors u v) && !G.V3 v) = G.deg2Neighbors u := by
      funext v
      have hd := hdisj v
      cases h1 : G.V3 v <;> cases h2 : G.deg2Neighbors u v <;> simp_all
    rw [ha, hb]; rfl
  have hle := countV_le n (fun v => G.V3 v || G.deg2Neighbors u v)
  omega
/-- Theorem 4: Vertex-Removal Max-Cut Improvement.
    For any `u` with `G.V3 u = true`,
    `∃ D, G.IsTwoDom D ∧ 2 * countV n D ≤ 2 * n - (G.countV3 - 1 + countV n (G.deg2Neighbors u))`. -/
theorem two_gamma2_le_vertex_removal {n : Nat} (G : SGraph n) (u : Fin n)
    (hu : G.V3 u = true) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧
      2 * countV n D ≤ 2 * n - (G.countV3 - 1 + countV n (G.deg2Neighbors u)) := by
  let W := G.deg2Neighbors u
  obtain ⟨S, hS⟩ := exists_localMaxCut (G.deleteVertex u)
  let A : Fin n → Bool := fun v => (v == u) || (!G.V3 v && !W v)
  let D1 : Fin n → Bool := fun v => A v || S v
  let D2 : Fin n → Bool := fun v => A v || !S v
  have hdom1 : G.IsTwoDom D1 := by
    intro v hv
    have hv_ne : v ≠ u := by
      intro h; subst h; simp [D1, A] at hv
    have hSv : S v = false := by
      cases h : S v <;> simp_all [D1]
    have hVW : G.V3 v = true ∨ W v = true := by
      cases h1 : G.V3 v <;> cases h2 : W v <;> simp_all [D1, A]
    have hDu : D1 u = true := by simp [D1, A]
    have hcut := localMaxCut_deg_le (G.deleteVertex u) S hS v
    rcases hVW with hv3 | hWv
    · have hdeg3 : 3 ≤ G.deg v := by
        unfold V3 at hv3; exact decide_eq_true_eq.mp hv3
      cases hadj : G.adj v u
      · have hdeg' := deg_deleteVertex_of_not_adj G hv_ne hadj
        have h2 : 2 ≤ (G.deleteVertex u).degIn v (fun x => S v != S x) := by omega
        have hle := degIn_deleteVertex_le G u v D1 (fun x => S v != S x) hv_ne (fun x _ hx => by
          have hSx : S x = true := by cases h : S x <;> simp_all
          simp [D1, hSx])
        omega
      · have hdeg' := deg_deleteVertex_of_adj G hv_ne hadj
        have h1 : 1 ≤ (G.deleteVertex u).degIn v (fun x => S v != S x) := by omega
        have hle := degIn_deleteVertex_add_one_le G u v D1 (fun x => S v != S x) hv_ne hadj hDu
          (fun x _ hx => by
            have hSx : S x = true := by cases h : S x <;> simp_all
            simp [D1, hSx])
        omega
    · have hadj : G.adj v u = true := by
        dsimp [W, deg2Neighbors] at hWv
        simp only [Bool.and_eq_true] at hWv
        rw [G.symm v u]; exact hWv.1
      have hdeg2 : G.deg v = 2 := by
        dsimp [W, deg2Neighbors] at hWv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hWv
        exact hWv.2
      have hdeg' := deg_deleteVertex_of_adj G hv_ne hadj
      have h1 : 1 ≤ (G.deleteVertex u).degIn v (fun x => S v != S x) := by omega
      have hle := degIn_deleteVertex_add_one_le G u v D1 (fun x => S v != S x) hv_ne hadj hDu
        (fun x _ hx => by
          have hSx : S x = true := by cases h : S x <;> simp_all
          simp [D1, hSx])
      omega
  have hdom2 : G.IsTwoDom D2 := by
    intro v hv
    have hv_ne : v ≠ u := by
      intro h; subst h; simp [D2, A] at hv
    have hSv : S v = true := by
      cases h : S v <;> simp_all [D2]
    have hVW : G.V3 v = true ∨ W v = true := by
      cases h1 : G.V3 v <;> cases h2 : W v <;> simp_all [D2, A]
    have hDu : D2 u = true := by simp [D2, A]
    have hcut := localMaxCut_deg_le (G.deleteVertex u) S hS v
    rcases hVW with hv3 | hWv
    · have hdeg3 : 3 ≤ G.deg v := by
        unfold V3 at hv3; exact decide_eq_true_eq.mp hv3
      cases hadj : G.adj v u
      · have hdeg' := deg_deleteVertex_of_not_adj G hv_ne hadj
        have h2 : 2 ≤ (G.deleteVertex u).degIn v (fun x => S v != S x) := by omega
        have hle := degIn_deleteVertex_le G u v D2 (fun x => S v != S x) hv_ne (fun x _ hx => by
          have hSx : S x = false := by cases h : S x <;> simp_all
          simp [D2, hSx])
        omega
      · have hdeg' := deg_deleteVertex_of_adj G hv_ne hadj
        have h1 : 1 ≤ (G.deleteVertex u).degIn v (fun x => S v != S x) := by omega
        have hle := degIn_deleteVertex_add_one_le G u v D2 (fun x => S v != S x) hv_ne hadj hDu
          (fun x _ hx => by
            have hSx : S x = false := by cases h : S x <;> simp_all
            simp [D2, hSx])
        omega
    · have hadj : G.adj v u = true := by
        dsimp [W, deg2Neighbors] at hWv
        simp only [Bool.and_eq_true] at hWv
        rw [G.symm v u]; exact hWv.1
      have hdeg2 : G.deg v = 2 := by
        dsimp [W, deg2Neighbors] at hWv
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hWv
        exact hWv.2
      have hdeg' := deg_deleteVertex_of_adj G hv_ne hadj
      have h1 : 1 ≤ (G.deleteVertex u).degIn v (fun x => S v != S x) := by omega
      have hle := degIn_deleteVertex_add_one_le G u v D2 (fun x => S v != S x) hv_ne hadj hDu
        (fun x _ hx => by
          have hSx : S x = false := by cases h : S x <;> simp_all
          simp [D2, hSx])
      omega
  have hsum : countV n D1 + countV n D2 = 2 * n - countV n (fun v => !A v) := by
    have h1 : countV n D1 = countV n A + countV n (fun v => !A v && S v) := by
      rw [countV_split n D1 A]
      have ha : (fun v => D1 v && A v) = A := by
        funext v; dsimp [D1]; cases A v <;> cases S v <;> rfl
      have hb : (fun v => D1 v && !A v) = (fun v => !A v && S v) := by
        funext v; dsimp [D1]; cases A v <;> cases S v <;> rfl
      rw [ha, hb]
    have h2 : countV n D2 = countV n A + countV n (fun v => !A v && !S v) := by
      rw [countV_split n D2 A]
      have ha : (fun v => D2 v && A v) = A := by
        funext v; dsimp [D2]; cases A v <;> cases S v <;> rfl
      have hb : (fun v => D2 v && !A v) = (fun v => !A v && !S v) := by
        funext v; dsimp [D2]; cases A v <;> cases S v <;> rfl
      rw [ha, hb]
    have hc := countV_add_compl n A
    have hs := countV_split n (fun v => !A v) S
    have hleA : countV n (fun v => !A v) ≤ n := countV_le n _
    omega
  have hnotA : countV n (fun v => !A v) + 1 = G.countV3 + countV n (G.deg2Neighbors u) := by
    have hdisj : ∀ v, (G.V3 v && W v) = false := by
      intro v
      cases hv3 : G.V3 v
      · rfl
      · cases hWv : W v
        · rfl
        · unfold V3 at hv3
          dsimp [W, deg2Neighbors] at hWv
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hv3 hWv
          omega
    have hor : countV n (fun v => G.V3 v || W v) = G.countV3 + countV n W := by
      rw [countV_split n (fun v => G.V3 v || W v) (V3 G)]
      have ha : (fun v => (G.V3 v || W v) && G.V3 v) = V3 G := by
        funext v; cases G.V3 v <;> cases W v <;> rfl
      have hb : (fun v => (G.V3 v || W v) && !G.V3 v) = W := by
        funext v
        have hd := hdisj v
        cases h1 : G.V3 v <;> cases h2 : W v <;> simp_all
      rw [ha, hb]
      rfl
    have heqA : (fun v => !A v) = (fun v => (G.V3 v || W v) && !(v == u)) := by
      funext v; dsimp [A]; cases (v == u) <;> cases G.V3 v <;> cases W v <;> rfl
    have hsp := countV_split n (fun v => G.V3 v || W v) (fun v => v == u)
    have hsingle : countV n (fun v => (G.V3 v || W v) && (v == u)) = 1 := by
      have heq1 : (fun v => (G.V3 v || W v) && (v == u)) = (fun v => v == u) := by
        funext v
        by_cases hvu : v = u
        · subst hvu; simp [hu]
        · have hf : (v == u) = false := beq_false_of_ne hvu
          simp [hf]
      rw [heq1]
      exact countV_beq_self u
    rw [heqA]
    change countV n (fun v => (G.V3 v || W v) && !(v == u)) + 1 = G.countV3 + countV n W
    omega
  have hle_notA : countV n (fun v => !A v) ≤ n := countV_le n _
  have hV3_pos : 0 < G.countV3 := countV_pos_of_exists ⟨u, hu⟩
  by_cases hcmp : countV n D1 ≤ countV n D2
  · exact ⟨D1, hdom1, by omega⟩
  · exact ⟨D2, hdom2, by omega⟩
/-- Corollary of Theorem 4: Any graph with `u ∈ V_3` having `≥ 3` degree-2 neighbors
    satisfies Conjecture 384b. -/
theorem conjecture_of_deg2Neighbors_ge_three {n : Nat} (G : SGraph n) (u : Fin n)
    (hu : G.V3 u = true) (h3 : 3 ≤ countV n (G.deg2Neighbors u)) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  obtain ⟨D, hdom, hle⟩ := two_gamma2_le_vertex_removal G u hu
  have htri := numDistinctTri_le_two_add_V3 G
  have hV3_pos : 0 < G.countV3 := countV_pos_of_exists ⟨u, hu⟩
  have hbound := countV3_add_deg2Neighbors_le G u
  exact ⟨D, hdom, by omega⟩
/-- Corollary of Theorem 4: Any graph with `|V_3|` even and `u ∈ V_3` having `≥ 2`
    degree-2 neighbors satisfies Conjecture 384b. -/
theorem conjecture_of_deg2Neighbors_ge_two_even {n : Nat} (G : SGraph n) (u : Fin n)
    (hu : G.V3 u = true) (heven : G.countV3 % 2 = 0)
    (h2 : 2 ≤ countV n (G.deg2Neighbors u)) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  obtain ⟨D, hdom, hle⟩ := two_gamma2_le_vertex_removal G u hu
  have htri := numDistinctTri_le_two_add_V3 G
  have hV3_pos : 0 < G.countV3 := countV_pos_of_exists ⟨u, hu⟩
  have hbound := countV3_add_deg2Neighbors_le G u
  exact ⟨D, hdom, by omega⟩
end SGraph
end Conjecture384b