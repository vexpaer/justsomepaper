/-
Conjecture384b.Triangles: Triangle-count bound for degree <= 2 vertices,
Theorem 2 (`numDistinctTri <= countLowTri + countV3 <= 2 + countV3`), and
Theorem 3 (closure when `countLowTri = 0` or `countLowTri <= 1` with odd `|V_3|`).
-/
import Conjecture384b.MaxCut
namespace Conjecture384b
namespace SGraph
private theorem countV_eq_zero_of_forall {n : Nat} {p : Fin n → Bool} (h : ∀ v, p v = false) :
    countV n p = 0 := by
  unfold countV
  rw [List.countP_eq_zero]
  intro v _ hv
  rw [h v] at hv
  cases hv
private theorem countP_ge_one_of_mem {α : Type} (p : α → Bool) :
    ∀ (l : List α) (a : α), a ∈ l → p a = true → 1 ≤ l.countP p := by
  intro l a ha hpa
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha
    simp only [List.countP_cons]
    rcases ha with rfl | hmem
    · simp [hpa]
    · have h1 := ih hmem
      have hle : xs.countP p ≤ (if p x = true then xs.countP p + 1 else xs.countP p) := by cases p x <;> simp
      omega
private theorem countP_ge_two_of_two_mem {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α) (a b : α), a ≠ b → a ∈ l → b ∈ l → p a = true → p b = true →
      2 ≤ l.countP p := by
  intro l a b hab ha hb hpa hpb
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb
    simp only [List.countP_cons]
    by_cases hxa : x = a
    · subst hxa
      have hb' : b ∈ xs := hb.resolve_left (Ne.symm hab)
      have h1 := countP_ge_one_of_mem p xs b hb' hpb
      simp only [hpa, ↓reduceIte]; omega
    · by_cases hxb : x = b
      · subst hxb
        have ha' : a ∈ xs := ha.resolve_left hab
        have h1 := countP_ge_one_of_mem p xs a ha' hpa
        simp only [hpb, ↓reduceIte]; omega
      · have ha' : a ∈ xs := ha.resolve_left (fun h => hxa h.symm)
        have hb' : b ∈ xs := hb.resolve_left (fun h => hxb h.symm)
        have h2 := ih ha' hb'
        have hle : xs.countP p ≤ (if p x = true then xs.countP p + 1 else xs.countP p) := by cases p x <;> simp
        omega
private theorem countP_ge_three_of_three_mem {α : Type} [DecidableEq α] (p : α → Bool) :
    ∀ (l : List α) (a b c : α),
      a ≠ b → a ≠ c → b ≠ c →
      a ∈ l → b ∈ l → c ∈ l →
      p a = true → p b = true → p c = true →
      3 ≤ l.countP p := by
  intro l a b c hab hac hbc ha hb hc hpa hpb hpc
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.mem_cons] at ha hb hc
    simp only [List.countP_cons]
    by_cases hxa : x = a
    · subst hxa
      have hb' : b ∈ xs := hb.resolve_left (Ne.symm hab)
      have hc' : c ∈ xs := hc.resolve_left (Ne.symm hac)
      have h2 := countP_ge_two_of_two_mem p xs b c hbc hb' hc' hpb hpc
      simp only [hpa, ↓reduceIte]; omega
    · by_cases hxb : x = b
      · subst hxb
        have ha' : a ∈ xs := ha.resolve_left hab
        have hc' : c ∈ xs := hc.resolve_left (Ne.symm hbc)
        have h2 := countP_ge_two_of_two_mem p xs a c hac ha' hc' hpa hpc
        simp only [hpb, ↓reduceIte]; omega
      · by_cases hxc : x = c
        · subst hxc
          have ha' : a ∈ xs := ha.resolve_left hac
          have hb' : b ∈ xs := hb.resolve_left hbc
          have h2 := countP_ge_two_of_two_mem p xs a b hab ha' hb' hpa hpb
          simp only [hpc, ↓reduceIte]; omega
        · have ha' : a ∈ xs := ha.resolve_left (fun h => hxa h.symm)
          have hb' : b ∈ xs := hb.resolve_left (fun h => hxb h.symm)
          have hc' : c ∈ xs := hc.resolve_left (fun h => hxc h.symm)
          have h3 := ih ha' hb' hc'
          have hle : xs.countP p ≤ (if p x = true then xs.countP p + 1 else xs.countP p) := by cases p x <;> simp
          omega
/-- Every vertex of degree `<= 2` lies in at most `1` triangle. -/
theorem triCount_le_one_of_deg_le_two {n : Nat} (G : SGraph n) (v : Fin n)
    (hdeg : G.deg v ≤ 2) : G.triCount v ≤ 1 := by
  have huniq : ∀ u1 w1 u2 w2 : Fin n,
      (decide (u1.val < w1.val) && G.adj v u1 && G.adj v w1 && G.adj u1 w1) = true →
      (decide (u2.val < w2.val) && G.adj v u2 && G.adj v w2 && G.adj u2 w2) = true →
      u1 = u2 ∧ w1 = w2 := by
    intro u1 w1 u2 w2 h1 h2
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    rcases h1 with ⟨⟨⟨huw1, hvu1⟩, hvw1⟩, _⟩
    rcases h2 with ⟨⟨⟨huw2, hvu2⟩, hvw2⟩, _⟩
    have hmem3 : ∀ x : Fin n, G.adj v x = true → x = u1 ∨ x = w1 := by
      intro x hvx
      by_cases hxu1 : x = u1
      · exact Or.inl hxu1
      · by_cases hxw1 : x = w1
        · exact Or.inr hxw1
        · have hu1w1 : u1 ≠ w1 := fun h => by subst h; omega
          have h3 : 3 ≤ G.deg v := by
            unfold deg countV
            exact countP_ge_three_of_three_mem (fun u => G.adj v u) (List.finRange n)
              u1 w1 x hu1w1 (Ne.symm hxu1) (Ne.symm hxw1)
              (List.mem_finRange u1) (List.mem_finRange w1) (List.mem_finRange x)
              hvu1 hvw1 hvx
          omega
    rcases hmem3 u2 hvu2 with rfl | rfl
    · rcases hmem3 w2 hvw2 with h | rfl
      · exfalso; omega
      · exact ⟨rfl, rfl⟩
    · rcases hmem3 w2 hvw2 with h | h
      · exfalso; omega
      · exfalso; omega
  unfold triCount
  let P : Fin n → Fin n → Bool := fun u w =>
    decide (u.val < w.val) && G.adj v u && G.adj v w && G.adj u w
  have hrow : ∀ u, countV n (P u) ≤ 1 := by
    intro u
    apply countV_le_one_of_unique
    intro w1 w2 hw1 hw2
    exact (huniq u w1 u w2 hw1 hw2).2
  have hcol : ∀ u1 u2, 0 < countV n (P u1) → 0 < countV n (P u2) → u1 = u2 := by
    intro u1 u2 h1 h2
    obtain ⟨w1, hw1⟩ := exists_of_countV_pos h1
    obtain ⟨w2, hw2⟩ := exists_of_countV_pos h2
    exact (huniq u1 w1 u2 w2 hw1 hw2).1
  calc sumV n (fun u => countV n (P u))
      ≤ sumV n (fun u => if decide (0 < countV n (P u)) then 1 else 0) := by
        apply sumV_le_sumV
        intro u
        have hr := hrow u
        cases hpos : decide (0 < countV n (P u))
        · have h0 : ¬(0 < countV n (P u)) := by
            intro hlt; have : decide (0 < countV n (P u)) = true := decide_eq_true hlt; rw [this] at hpos; cases hpos
          simp; omega
        · simp; omega
    _ = countV n (fun u => decide (0 < countV n (P u))) := sumV_bool_eq_countV n _
    _ ≤ 1 := by
        apply countV_le_one_of_unique
        intro u1 u2 h1 h2
        exact hcol u1 u2 (decide_eq_true_eq.mp h1) (decide_eq_true_eq.mp h2)
theorem triCount_lt_sq {n : Nat} (G : SGraph n) (hn : 0 < n) (v : Fin n) :
    G.triCount v < n * n := by
  unfold triCount
  have hv0 : countV n (fun w => decide (v.val < w.val) && G.adj v v && G.adj v w && G.adj v w) = 0 := by
    apply countV_eq_zero_of_forall
    intro w
    simp [G.loopless]
  have hle : ∀ u, countV n (fun w => decide (u.val < w.val) && G.adj v u && G.adj v w && G.adj u w) ≤
      (if u = v then 0 else n) := by
    intro u
    by_cases huv : u = v
    · subst huv
      have h0 : countV n (fun w => decide (u.val < w.val) && G.adj u u && G.adj u w && G.adj u w) = 0 := by
        apply countV_eq_zero_of_forall
        intro w
        simp [G.loopless]
      simp; apply countV_eq_zero_of_forall; intro w; simp [G.loopless]
    · simp [huv, countV_le]
  calc sumV n (fun u => countV n (fun w => decide (u.val < w.val) && G.adj v u && G.adj v w && G.adj u w))
      ≤ sumV n (fun u => if u = v then 0 else n) := sumV_le_sumV hle
    _ < n * n := by
        unfold sumV
        have hmem : v ∈ List.finRange n := List.mem_finRange v
        have hlt : ∀ l : List (Fin n), v ∈ l →
            (l.map (fun u => if u = v then 0 else n)).sum < l.length * n := by
          intro l hvl
          induction l with
          | nil => cases hvl
          | cons x xs ih =>
            simp only [List.mem_cons] at hvl
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
            by_cases hxv : x = v
            · subst hxv
              have hle_xs : (xs.map (fun u => if u = x then 0 else n)).sum ≤ xs.length * n := by
                clear ih hvl
                induction xs with
                | nil => simp
                | cons y ys ihy =>
                  simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
                  by_cases hyx : y = x <;> simp [hyx] <;> omega
              simp; omega
            · have hvxs : v ∈ xs := hvl.resolve_left (Ne.symm hxv)
              have := ih hvxs
              simp [hxv]; omega
        have hres := hlt (List.finRange n) hmem
        rw [List.length_finRange] at hres
        exact hres
/-- Number of low triangle counts (`0` or `1`) achieved by some vertex of `G`. -/
def countLowTri {n : Nat} (G : SGraph n) : Nat :=
  (if (List.finRange n).any (fun v => decide (G.triCount v = 0)) then 1 else 0) +
  (if (List.finRange n).any (fun v => decide (G.triCount v = 1)) then 1 else 0)
theorem countLowTri_le_two {n : Nat} (G : SGraph n) : G.countLowTri ≤ 2 := by
  unfold countLowTri
  cases (List.finRange n).any (fun v => decide (G.triCount v = 0)) <;>
    cases (List.finRange n).any (fun v => decide (G.triCount v = 1)) <;> simp
private theorem length_filter_eq_countP_aux {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.countP p := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.filter_cons, List.countP_cons]
    cases p x <;> simp [ih] <;> omega
private theorem countP_any_le_length {α β : Type} [DecidableEq α]
    (l : List α) (hl : l.Nodup) (vs : List β) (f : β → α) :
    l.countP (fun a => vs.any (fun b => decide (f b = a))) ≤ vs.length := by
  induction vs with
  | nil => simp
  | cons b bs ih =>
    simp only [List.any_cons, List.length_cons]
    have hsplit : l.countP (fun a => decide (f b = a) || bs.any (fun b' => decide (f b' = a))) ≤
        l.countP (fun a => decide (f b = a)) + l.countP (fun a => bs.any (fun b' => decide (f b' = a))) := by
      clear ih hl
      induction l with
      | nil => simp
      | cons x xs ihl =>
        simp only [List.countP_cons]
        cases decide (f b = x) <;> cases bs.any (fun b' => decide (f b' = x)) <;> simp <;> omega
    have h1 : l.countP (fun a => decide (f b = a)) ≤ 1 := by
      clear ih hsplit
      induction l with
      | nil => simp
      | cons x xs ihl =>
        simp only [List.nodup_cons] at hl
        simp only [List.countP_cons]
        by_cases hfx : f b = x
        · have hzero : xs.countP (fun a => decide (f b = a)) = 0 := by
            rw [List.countP_eq_zero]
            intro y hym hy
            have hy' : f b = y := decide_eq_true_eq.mp hy
            rw [hfx] at hy'
            subst hy'
            exact hl.1 hym
          have htrue : decide (f b = x) = true := decide_eq_true hfx
          simp [htrue, hzero]
        · have hfalse : decide (f b = x) = false := decide_eq_false hfx
          simp [hfalse]
          exact ihl hl.2
    omega
/-- Theorem 2: Triangle-Count Partition Bound:
    `G.numDistinctTri ≤ G.countLowTri + G.countV3`. -/
theorem numDistinctTri_le_low_add_V3 {n : Nat} (G : SGraph n) :
    G.numDistinctTri ≤ G.countLowTri + G.countV3 := by
  unfold numDistinctTri
  let hit : Fin (n * n) → Bool := fun k => (List.finRange n).any (fun v => decide (G.triCount v = k.val))
  have hsp := countV_split (n * n) hit (fun k => decide (k.val ≤ 1))
  have hlow : countV (n * n) (fun k => hit k && decide (k.val ≤ 1)) ≤ G.countLowTri := by
    have hsp2 := countV_split (n * n) (fun k => hit k && decide (k.val ≤ 1)) (fun k => decide (k.val = 0))
    have ha : countV (n * n) (fun k => hit k && decide (k.val ≤ 1) && decide (k.val = 0)) ≤
        (if (List.finRange n).any (fun v => decide (G.triCount v = 0)) then 1 else 0) := by
      cases hany : (List.finRange n).any (fun v => decide (G.triCount v = 0))
      · have h0 : countV (n * n) (fun k => hit k && decide (k.val ≤ 1) && decide (k.val = 0)) = 0 := by
          apply countV_eq_zero_of_forall
          intro k
          cases hle : decide (k.val ≤ 1) <;> cases hk0 : decide (k.val = 0) <;> simp
          have hk0' : k.val = 0 := decide_eq_true_eq.mp hk0
          dsimp [hit]
          rw [hk0', hany]
        simp [h0]
      · simp only [↓reduceIte]
        apply countV_le_one_of_unique
        intro k1 k2 hk1 hk2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hk1 hk2
        ext; omega
    have hb : countV (n * n) (fun k => hit k && decide (k.val ≤ 1) && !decide (k.val = 0)) ≤
        (if (List.finRange n).any (fun v => decide (G.triCount v = 1)) then 1 else 0) := by
      cases hany : (List.finRange n).any (fun v => decide (G.triCount v = 1))
      · have h0 : countV (n * n) (fun k => hit k && decide (k.val ≤ 1) && !decide (k.val = 0)) = 0 := by
          apply countV_eq_zero_of_forall
          intro k
          by_cases hk1 : k.val = 1
          · dsimp [hit]; rw [hk1, hany]; simp
          · cases hle : decide (k.val ≤ 1)
            · simp
            · have hk1' : k.val ≤ 1 := decide_eq_true_eq.mp hle
              have hk0 : k.val = 0 := by omega
              simp [hk0]
        simp [h0]
      · simp only [↓reduceIte]
        apply countV_le_one_of_unique
        intro k1 k2 hk1 hk2
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at hk1 hk2
        ext; omega
    unfold countLowTri
    omega
  have hhigh : countV (n * n) (fun k => hit k && !decide (k.val ≤ 1)) ≤ G.countV3 := by
    let vs3 := (List.finRange n).filter (V3 G)
    have hlen : vs3.length = G.countV3 := by
      unfold vs3 countV3 countV
      exact length_filter_eq_countP_aux _ _
    have hmono : countV (n * n) (fun k => hit k && !decide (k.val ≤ 1)) ≤
        countV (n * n) (fun k => vs3.any (fun v => decide (G.triCount v = k.val))) := by
      apply countV_mono
      intro k hk
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hk
      obtain ⟨h_hit, hk2⟩ := hk
      dsimp [hit] at h_hit
      rw [List.any_eq_true] at h_hit ⊢
      obtain ⟨v, _, hv⟩ := h_hit
      have htv : 2 ≤ G.triCount v := by
        have hv' := decide_eq_true_eq.mp hv
        omega
      have hv3 : G.V3 v = true := by
        unfold V3
        rw [decide_eq_true_eq]
        rcases Nat.lt_or_ge (G.deg v) 3 with hlt | hge
        · have hle1 := triCount_le_one_of_deg_le_two G v (by omega)
          omega
        · exact hge
      exact ⟨v, List.mem_filter.mpr ⟨List.mem_finRange v, hv3⟩, hv⟩
    have hnat : ((List.finRange (n * n)).map Fin.val).Nodup := by
      exact List.Pairwise.map Fin.val (fun {a b} h heq => h (Fin.ext heq)) (List.nodup_finRange (n * n))
    have hcnt2 := countP_any_le_length ((List.finRange (n * n)).map Fin.val) hnat vs3 (fun v => G.triCount v)
    rw [List.countP_map] at hcnt2
    change countV (n * n) (fun k => vs3.any (fun v => decide (G.triCount v = k.val))) ≤ vs3.length at hcnt2
    omega
  change countV (n * n) hit ≤ G.countLowTri + G.countV3
  omega
/-- Corollary of Theorem 2: `G.numDistinctTri ≤ 2 + G.countV3`. -/
theorem numDistinctTri_le_two_add_V3 {n : Nat} (G : SGraph n) :
    G.numDistinctTri ≤ 2 + G.countV3 := by
  have h1 := numDistinctTri_le_low_add_V3 G
  have h2 := countLowTri_le_two G
  omega
/-- Theorem 3a: Zero low-triangle-count closure (`0, 1 ∉ T`). -/
theorem conjecture_of_countLowTri_zero {n : Nat} (G : SGraph n)
    (h0 : G.countLowTri = 0) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3 G
  have htri := numDistinctTri_le_low_add_V3 G
  have h3 : G.countV3 ≤ n := countV_le n (V3 G)
  exact ⟨D, hdom, by omega⟩
/-- Theorem 3b: Single low-triangle-count closure when `|V_3|` is odd. -/
theorem conjecture_of_countLowTri_le_one_odd {n : Nat} (G : SGraph n)
    (h1 : G.countLowTri ≤ 1) (hodd : G.countV3 % 2 = 1) :
    ∃ D : Fin n → Bool, G.IsTwoDom D ∧ 2 * countV n D + G.numDistinctTri ≤ 2 * n := by
  obtain ⟨D, hdom, hle⟩ := two_gamma2_le_two_n_sub_V3_odd G hodd
  have htri := numDistinctTri_le_low_add_V3 G
  have h3 : G.countV3 ≤ n := countV_le n (V3 G)
  exact ⟨D, hdom, by omega⟩
end SGraph
end Conjecture384b