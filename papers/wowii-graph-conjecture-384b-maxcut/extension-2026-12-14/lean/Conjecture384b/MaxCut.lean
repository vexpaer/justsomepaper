/-
Conjecture384b.MaxCut: Local-search Max Cut existence and Theorem 1
(Max-Cut 2-Domination Bound: `2 * |D| <= 2 * n - |V_3|`, and `<= 2 * n - |V_3| - 1`
when `|V_3|` is odd).
-/
import Conjecture384b.Basic
namespace Conjecture384b
namespace SGraph
/-- `V3 G v` is `true` iff `deg G v >= 3`. -/
def V3 {n : Nat} (G : SGraph n) (v : Fin n) : Bool :=
  decide (3 ≤ G.deg v)
/-- Number of vertices of degree >= 3. -/
def countV3 {n : Nat} (G : SGraph n) : Nat :=
  countV n (V3 G)
/-- Twice the number of cut edges of `S : Fin n -> Bool`. -/
def cutEdges2 {n : Nat} (G : SGraph n) (S : Fin n → Bool) : Nat :=
  sumV n (fun v => G.degIn v (fun u => S v != S u))
theorem cutEdges2_le {n : Nat} (G : SGraph n) (S : Fin n → Bool) :
    G.cutEdges2 S ≤ n * n := by
  unfold cutEdges2
  calc sumV n (fun v => G.degIn v (fun u => S v != S u))
      ≤ sumV n (fun _ => n) := by
        apply sumV_le_sumV
        intro v
        unfold degIn
        exact countV_le n _
    _ = n * n := by
        unfold sumV
        suffices ∀ l : List (Fin n), (l.map (fun _ => n)).sum = l.length * n by
          rw [this (List.finRange n), List.length_finRange]
        intro l
        induction l with
        | nil => simp
        | cons x xs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul]
          omega
/-- Flipping vertex `x` in `S`. -/
def flipV {n : Nat} (S : Fin n → Bool) (x : Fin n) : Fin n → Bool :=
  fun v => if v = x then !S x else S v
private theorem degIn_flipV_self {n : Nat} (G : SGraph n) (S : Fin n → Bool) (x : Fin n) :
    G.degIn x (fun u => flipV S x x != flipV S x u) =
    G.degIn x (fun u => S x == S u) := by
  unfold degIn
  congr 1
  funext u
  by_cases hux : u = x
  · subst hux
    simp [G.loopless]
  · simp [flipV, hux]
    cases G.adj x u <;> cases S x <;> cases S u <;> rfl
private theorem countP_flipV_eq {n : Nat} (G : SGraph n) (S : Fin n → Bool)
    {x v : Fin n} (hvx : v ≠ x) :
    ∀ ys : List (Fin n), x ∉ ys →
      ys.countP (fun u => G.adj v u && (flipV S x v != flipV S x u)) =
      ys.countP (fun u => G.adj v u && (S v != S u)) := by
  intro ys hnot
  induction ys with
  | nil => simp
  | cons z zs ih =>
    simp only [List.mem_cons, not_or] at hnot
    have hzx : z ≠ x := Ne.symm hnot.1
    have ih' := ih hnot.2
    simp only [List.countP_cons]
    have hfl : (G.adj v z && (flipV S x v != flipV S x z)) = (G.adj v z && (S v != S z)) := by
      simp [flipV, hvx, hzx]
    rw [hfl, ih']
private theorem degIn_flipV_other {n : Nat} (G : SGraph n) (S : Fin n → Bool) {x v : Fin n}
    (hvx : v ≠ x) :
    G.degIn v (fun u => flipV S x v != flipV S x u) +
      (if G.adj v x then (if S v != S x then 1 else 0) else 0) =
    G.degIn v (fun u => S v != S u) +
      (if G.adj v x then (if S v == S x then 1 else 0) else 0) := by
  unfold degIn countV
  have hmem : x ∈ List.finRange n := List.mem_finRange x
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ l : List (Fin n), l.Nodup →
      (l.countP (fun u => G.adj v u && (flipV S x v != flipV S x u)) +
        (if x ∈ l then (if G.adj v x then (if S v != S x then 1 else 0) else 0) else 0) =
       l.countP (fun u => G.adj v u && (S v != S u)) +
        (if x ∈ l then (if G.adj v x then (if S v == S x then 1 else 0) else 0) else 0)) by
    have h := this (List.finRange n) hnd
    simpa [hmem] using h
  intro l hlnd
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.nodup_cons] at hlnd
    have ih' := ih hlnd.2
    simp only [List.countP_cons, List.mem_cons]
    by_cases hyx : y = x
    · subst hyx
      have hnot : y ∉ ys := hlnd.1
      have heq := countP_flipV_eq G S hvx ys hnot
      simp only [hnot, true_or, ↓reduceIte, Nat.add_zero] at ih' ⊢
      rw [heq]
      have hfl : (G.adj v y && (flipV S y v != flipV S y y)) = (G.adj v y && (S v == S y)) := by
        simp [flipV, hvx]
        cases G.adj v y <;> cases S v <;> cases S y <;> rfl
      rw [hfl]
      have h1 :
          (if (G.adj v y && (S v == S y)) = true then 1 else 0) +
            (if G.adj v y = true then if (S v != S y) = true then 1 else 0 else 0) =
          (if (G.adj v y && (S v != S y)) = true then 1 else 0) +
            (if G.adj v y = true then if (S v == S y) = true then 1 else 0 else 0) := by
        cases h_a : G.adj v y <;> cases h_b : S v <;> cases h_c : S y <;> rfl
      rw [Nat.add_assoc, h1, ← Nat.add_assoc]
    · have hyx' : x ≠ y := Ne.symm hyx
      have hflip : (G.adj v y && (flipV S x v != flipV S x y)) = (G.adj v y && (S v != S y)) := by
        simp [flipV, hvx, hyx]
      rw [hflip]
      by_cases hmem_ys : x ∈ ys
      · simp [hyx', hmem_ys] at ih' ⊢
        omega
      · simp [hyx', hmem_ys] at ih' ⊢
        omega
private theorem sumV_add_split {n : Nat} (f g : Fin n → Nat) :
    sumV n (fun v => f v + g v) = sumV n f + sumV n g := by
  unfold sumV
  suffices ∀ l : List (Fin n),
      (l.map (fun v => f v + g v)).sum = (l.map f).sum + (l.map g).sum from
    this (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega
private theorem sumV_single {n : Nat} (x : Fin n) (f : Fin n → Nat) :
    sumV n (fun v => if v = x then f v else 0) = f x := by
  unfold sumV
  have hmem : x ∈ List.finRange n := List.mem_finRange x
  have hnd : (List.finRange n).Nodup := List.nodup_finRange n
  suffices ∀ l : List (Fin n), l.Nodup →
      (l.map (fun v => if v = x then f v else 0)).sum = if x ∈ l then f x else 0 by
    have h := this (List.finRange n) hnd
    simpa [hmem] using h
  intro l hlnd
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp only [List.nodup_cons] at hlnd
    simp only [List.map_cons, List.sum_cons, List.mem_cons]
    have ih' := ih hlnd.2
    by_cases hyx : y = x
    · subst hyx
      have hnot : y ∉ ys := hlnd.1
      simp [hnot] at ih' ⊢
      omega
    · have hxy : x ≠ y := Ne.symm hyx
      simp [hyx, hxy] at ih' ⊢
      omega
private theorem sumV_degIn_eq {n : Nat} (G : SGraph n) (x : Fin n) (p : Fin n → Bool) :
    sumV n (fun v => if G.adj v x then (if p v then 1 else 0) else 0) =
    G.degIn x p := by
  unfold degIn
  rw [← sumV_bool_eq_countV n (fun v => G.adj x v && p v)]
  congr 1
  funext v
  rw [G.symm x v]
  cases G.adj v x <;> cases p v <;> rfl
theorem cutEdges2_flipV_gt {n : Nat} (G : SGraph n) (S : Fin n → Bool) (x : Fin n)
    (h : G.degIn x (fun u => S x != S u) < G.degIn x (fun u => S x == S u)) :
    G.cutEdges2 S < G.cutEdges2 (flipV S x) := by
  let corrL : Fin n → Nat := fun v =>
    if v = x then 0 else if G.adj v x then (if S v != S x then 1 else 0) else 0
  let corrR : Fin n → Nat := fun v =>
    if v = x then 0 else if G.adj v x then (if S v == S x then 1 else 0) else 0
  have hpt : ∀ v,
      (G.degIn v (fun u => flipV S x v != flipV S x u) + corrL v) +
        (if v = x then G.degIn x (fun u => S x != S u) else 0) =
      (G.degIn v (fun u => S v != S u) + corrR v) +
        (if v = x then G.degIn x (fun u => S x == S u) else 0) := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      simp only [corrL, corrR, ↓reduceIte, Nat.add_zero]
      rw [degIn_flipV_self, Nat.add_comm]
    · simp only [corrL, corrR, hvx, ↓reduceIte, Nat.add_zero]
      exact degIn_flipV_other G S hvx
  have hsum :
      sumV n (fun v => (G.degIn v (fun u => flipV S x v != flipV S x u) + corrL v) +
        (if v = x then G.degIn x (fun u => S x != S u) else 0)) =
      sumV n (fun v => (G.degIn v (fun u => S v != S u) + corrR v) +
        (if v = x then G.degIn x (fun u => S x == S u) else 0)) := by
    congr 1; funext v; exact hpt v
  rw [sumV_add_split, sumV_add_split, sumV_add_split, sumV_add_split] at hsum
  have hs1 := sumV_single x (fun _ => G.degIn x (fun u => S x != S u))
  have hs2 := sumV_single x (fun _ => G.degIn x (fun u => S x == S u))
  have hcorrL : sumV n corrL = G.degIn x (fun u => S x != S u) := by
    have heq : corrL = fun v => if G.adj v x then (if S x != S v then 1 else 0) else 0 := by
      funext v; dsimp only [corrL]
      by_cases hvx : v = x
      · subst hvx; simp [G.loopless]
      · simp [hvx]; cases S v <;> cases S x <;> rfl
    rw [heq, sumV_degIn_eq]
  have hcorrR : sumV n corrR = G.degIn x (fun u => S x == S u) := by
    have heq : corrR = fun v => if G.adj v x then (if S x == S v then 1 else 0) else 0 := by
      funext v; dsimp only [corrR]
      by_cases hvx : v = x
      · subst hvx; simp [G.loopless]
      · simp [hvx, Bool.beq_comm]
    rw [heq, sumV_degIn_eq]
  rw [hs1, hs2, hcorrL, hcorrR] at hsum
  change (G.cutEdges2 (flipV S x) + G.degIn x (fun u => S x != S u)) + G.degIn x (fun u => S x != S u) =
      (G.cutEdges2 S + G.degIn x (fun u => S x == S u)) + G.degIn x (fun u => S x == S u) at hsum
  omega
/-- A cut `S` is locally optimal if no vertex flip increases `cutEdges2`. -/
def IsLocalMaxCut {n : Nat} (G : SGraph n) (S : Fin n → Bool) : Prop :=
  ∀ v : Fin n, G.degIn v (fun u => S v == S u) ≤ G.degIn v (fun u => S v != S u)
theorem exists_localMaxCut {n : Nat} (G : SGraph n) :
    ∃ S : Fin n → Bool, G.IsLocalMaxCut S := by
  have hwf : ∀ k (S : Fin n → Bool), n * n - G.cutEdges2 S ≤ k →
      ∃ S', G.IsLocalMaxCut S' := by
    intro k
    induction k with
    | zero =>
      intro S hk
      refine ⟨S, fun v => ?_⟩
      rcases Nat.lt_or_ge (G.degIn v (fun u => S v != S u)) (G.degIn v (fun u => S v == S u)) with hlt | hge
      · have hgt := cutEdges2_flipV_gt G S v hlt
        have hle := cutEdges2_le G (flipV S v)
        omega
      · exact hge
    | succ k ih =>
      intro S hk
      let bad : Fin n → Bool := fun v =>
        decide (G.degIn v (fun u => S v != S u) < G.degIn v (fun u => S v == S u))
      cases hfind : (List.finRange n).find? bad with
      | none =>
        refine ⟨S, fun v => ?_⟩
        have hnone := List.find?_eq_none.mp hfind v (List.mem_finRange v)
        have hfalse : bad v = false := by
          cases h : bad v <;> simp_all
        have hnotlt : ¬(G.degIn v (fun u => S v != S u) < G.degIn v (fun u => S v == S u)) := by
          intro hlt
          have htrue : bad v = true := decide_eq_true hlt
          rw [htrue] at hfalse
          cases hfalse
        omega
      | some v =>
        have hsome := List.find?_some hfind
        have hv : G.degIn v (fun u => S v != S u) < G.degIn v (fun u => S v == S u) :=
          decide_eq_true_eq.mp hsome
        have hgt := cutEdges2_flipV_gt G S v hv
        have hle := cutEdges2_le G (flipV S v)
        have hk' : n * n - G.cutEdges2 (flipV S v) ≤ k := by omega
        exact ih (flipV S v) hk'
  exact hwf (n * n) (fun _ => false) (Nat.sub_le _ _)
theorem localMaxCut_deg_le {n : Nat} (G : SGraph n) (S : Fin n → Bool)
    (hS : G.IsLocalMaxCut S) (v : Fin n) :
    G.deg v ≤ 2 * G.degIn v (fun u => S v != S u) := by
  have hsp := deg_split G v (fun u => S v != S u)
  have hcomp : (fun u => !(S v != S u)) = (fun u => S v == S u) := by
    funext u; cases S v <;> cases S u <;> rfl
  rw [hcomp] at hsp
  have hv := hS v
  omega
/-- Theorem 1: Max-Cut 2-Domination Bound:
    `∃ D, G.IsTwoDom D ∧ 2 * countV n D ≤ 2 * n - G.countV3`. -/
theorem two_gamma2_le_two_n_sub_V3 {n : Nat} (G : SGraph n) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D ≤ 2 * n - G.countV3 := by
  obtain ⟨S, hS⟩ := exists_localMaxCut G
  let D1 : Fin n → Bool := fun v => !G.V3 v || S v
  let D2 : Fin n → Bool := fun v => !G.V3 v || !S v
  have hdom1 : G.IsTwoDom D1 := by
    intro v hv
    have hv3 : G.V3 v = true := by
      cases h : G.V3 v <;> simp_all [D1]
    have hsv : S v = false := by
      cases h : S v <;> simp_all [D1]
    have hdeg3 : 3 ≤ G.deg v := by
      unfold V3 at hv3
      exact decide_eq_true_eq.mp hv3
    have hcut := localMaxCut_deg_le G S hS v
    have h2 : 2 ≤ G.degIn v (fun u => S v != S u) := by omega
    have hle : G.degIn v (fun u => S v != S u) ≤ G.degIn v D1 := by
      unfold degIn
      apply countV_mono
      intro u hu
      simp only [Bool.and_eq_true] at hu ⊢
      refine ⟨hu.1, ?_⟩
      have hsu : S u = true := by
        cases h : S u <;> simp_all
      simp [D1, hsu]
    omega
  have hdom2 : G.IsTwoDom D2 := by
    intro v hv
    have hv3 : G.V3 v = true := by
      cases h : G.V3 v <;> simp_all [D2]
    have hsv : S v = true := by
      cases h : S v <;> simp_all [D2]
    have hdeg3 : 3 ≤ G.deg v := by
      unfold V3 at hv3
      exact decide_eq_true_eq.mp hv3
    have hcut := localMaxCut_deg_le G S hS v
    have h2 : 2 ≤ G.degIn v (fun u => S v != S u) := by omega
    have hle : G.degIn v (fun u => S v != S u) ≤ G.degIn v D2 := by
      unfold degIn
      apply countV_mono
      intro u hu
      simp only [Bool.and_eq_true] at hu ⊢
      refine ⟨hu.1, ?_⟩
      have hsu : S u = false := by
        cases h : S u <;> simp_all
      simp [D2, hsu]
    omega
  have hsum : countV n D1 + countV n D2 = 2 * n - G.countV3 := by
    have h1 : countV n D1 = countV n (fun v => !G.V3 v) + countV n (fun v => G.V3 v && S v) := by
      rw [countV_split n D1 (fun v => !G.V3 v)]
      have ha : (fun v => D1 v && !G.V3 v) = (fun v => !G.V3 v) := by
        funext v; dsimp [D1]; cases G.V3 v <;> cases S v <;> rfl
      have hb : (fun v => D1 v && !(!G.V3 v)) = (fun v => G.V3 v && S v) := by
        funext v; dsimp [D1]; cases G.V3 v <;> cases S v <;> rfl
      rw [ha, hb]
    have h2 : countV n D2 = countV n (fun v => !G.V3 v) + countV n (fun v => G.V3 v && !S v) := by
      rw [countV_split n D2 (fun v => !G.V3 v)]
      have ha : (fun v => D2 v && !G.V3 v) = (fun v => !G.V3 v) := by
        funext v; dsimp [D2]; cases G.V3 v <;> cases S v <;> rfl
      have hb : (fun v => D2 v && !(!G.V3 v)) = (fun v => G.V3 v && !S v) := by
        funext v; dsimp [D2]; cases G.V3 v <;> cases S v <;> rfl
      rw [ha, hb]
    have hc := countV_add_compl n (V3 G)
    have hs := countV_split n (V3 G) S
    have hle3 : G.countV3 ≤ n := countV_le n (V3 G)
    change countV n D1 + countV n D2 = 2 * n - countV n (V3 G)
    omega
  have hle3 : G.countV3 ≤ n := countV_le n (V3 G)
  by_cases hcmp : countV n D1 ≤ countV n D2
  · exact ⟨D1, hdom1, by omega⟩
  · exact ⟨D2, hdom2, by omega⟩
/-- Odd strengthening of Theorem 1: when `|V_3|` is odd, `2 * |D| <= 2 * n - |V_3| - 1`. -/
theorem two_gamma2_le_two_n_sub_V3_odd {n : Nat} (G : SGraph n)
    (hodd : G.countV3 % 2 = 1) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D ≤ 2 * n - G.countV3 - 1 := by
  obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3 G
  exact ⟨D, hdom, by omega⟩
end SGraph
end Conjecture384b