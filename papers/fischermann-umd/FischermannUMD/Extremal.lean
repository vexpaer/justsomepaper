import FischermannUMD.Graph
import FischermannUMD.MainTheorem

namespace FischermannUMD

/-!
# Extremal Construction for the Fischermann–Rautenbach–Volkmann (2003) Conjecture

For every `γ ≥ 2` and `n ≥ 3 * γ`, we construct an explicit simple graph
`extremalGraph n γ` on `n` vertices without isolated vertices whose unique
minimum dominating set has cardinality `γ` and whose edge count equals
  `(n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)`.
-/

section Extremal

/-- Adjacency predicate for the Fischermann–Rautenbach–Volkmann extremal graph on `n` vertices.
Partition of `Fin n`:
- `D = [0, γ)`: clique `K_γ`
- `P₁ = [γ, 2γ)`: clique `K_γ`, matched to `D` via `i ~ γ + i`
- `P₂ = [2γ, 3γ)`: independent set of pendant leaves, matched to `D` via `i ~ 2γ + i`
- `R = [3γ, n)`: clique `K_{n-3γ}`, complete to `D ∪ P₁` -/
def extAdj (n γ : Nat) (u v : Fin n) : Bool :=
  (u != v) && (
    (decide (u.val < γ) && decide (v.val < γ)) ||
    (decide (γ ≤ u.val) && decide (u.val < 2 * γ) && decide (γ ≤ v.val) && decide (v.val < 2 * γ)) ||
    (decide (u.val < γ) && (v.val == γ + u.val)) ||
    (decide (v.val < γ) && (u.val == γ + v.val)) ||
    (decide (u.val < γ) && (v.val == 2 * γ + u.val)) ||
    (decide (v.val < γ) && (u.val == 2 * γ + v.val)) ||
    (decide (3 * γ ≤ u.val) && (decide (v.val < 2 * γ) || decide (3 * γ ≤ v.val))) ||
    (decide (3 * γ ≤ v.val) && (decide (u.val < 2 * γ) || decide (3 * γ ≤ u.val)))
  )

def extremalGraph (n γ : Nat) : SimpleGraph n where
  adj := extAdj n γ
  symm u v := by
    unfold extAdj
    have hne : (u != v) = (v != u) := by
      by_cases h : u = v
      · subst h; simp
      · simp [bne_iff_ne.mpr h, bne_iff_ne.mpr (Ne.symm h)]
    rw [hne]
    congr 1
    cases decide (u.val < γ) <;> cases decide (v.val < γ) <;>
    cases decide (γ ≤ u.val) <;> cases decide (u.val < 2 * γ) <;>
    cases decide (γ ≤ v.val) <;> cases decide (v.val < 2 * γ) <;>
    cases (v.val == γ + u.val) <;> cases (u.val == γ + v.val) <;>
    cases (v.val == 2 * γ + u.val) <;> cases (u.val == 2 * γ + v.val) <;>
    cases decide (3 * γ ≤ u.val) <;> cases decide (3 * γ ≤ v.val) <;> rfl
  loopless u := by simp [extAdj]

def extD (n γ : Nat) (v : Fin n) : Bool := decide (v.val < γ)

/-- Helper: count of vertices in `Fin n` satisfying `a ≤ v.val ∧ v.val < b` (for `a ≤ b ≤ n`). -/
theorem cardBool_range (n a b : Nat) (hab : a ≤ b) (hbn : b ≤ n) :
    cardBool (fun v : Fin n => decide (a ≤ v.val) && decide (v.val < b)) = b - a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    unfold cardBool
    have h0 : ∀ v : Fin n, boolNat (decide (0 ≤ v.val) && decide (v.val < 0)) = 0 := by
      intro v; simp [boolNat]
    rw [sumFin_congr _ (fun _ => 0) h0, sumFin_const, Nat.mul_zero]
  | succ k ih =>
    by_cases h : a ≤ k
    · have hk : k < n := by omega
      let fk : Fin n := ⟨k, hk⟩
      have hins := cardBool_insert (fun v : Fin n => decide (a ≤ v.val) && decide (v.val < k)) fk (by simp [fk])
      have heq : (fun v : Fin n => (decide (a ≤ v.val) && decide (v.val < k)) || (v == fk)) =
          (fun v : Fin n => decide (a ≤ v.val) && decide (v.val < k + 1)) := by
        funext v
        by_cases hvk : v.val = k
        · have hvfk : v = fk := Fin.ext hvk
          subst hvfk
          simp [fk, h]
        · have hne : (v == fk) = false := beq_false_of_ne (fun heq => hvk (congrArg Fin.val heq))
          rw [hne, Bool.or_false]
          by_cases hlt : v.val < k
          · have hlt1 : v.val < k + 1 := by omega
            simp [hlt, hlt1]
          · have hlt1 : ¬(v.val < k + 1) := by omega
            simp [hlt, hlt1]
      rw [heq] at hins
      have ih' := ih h (by omega)
      omega
    · have ha : a = k + 1 := by omega
      subst ha
      unfold cardBool
      have h0 : ∀ v : Fin n, boolNat (decide (k + 1 ≤ v.val) && decide (v.val < k + 1)) = 0 := by
        intro v
        by_cases hlt : v.val < k + 1
        · have hge : ¬(k + 1 ≤ v.val) := by omega
          simp [boolNat, hlt, hge]
        · simp [boolNat, hlt]
      rw [sumFin_congr _ (fun _ => 0) h0, sumFin_const, Nat.mul_zero]; omega

theorem cardBool_extD (n γ : Nat) (h : γ ≤ n) : cardBool (extD n γ) = γ := by
  have heq : extD n γ = (fun v : Fin n => decide (0 ≤ v.val) && decide (v.val < γ)) := by
    funext v; simp [extD]
  rw [heq, cardBool_range n 0 γ (Nat.zero_le _) h]; omega

theorem extremalGraph_noIsolated (n γ : Nat) (hγ : γ ≥ 2) (hn : n ≥ 3 * γ) :
    (extremalGraph n γ).noIsolated := by
  intro u
  by_cases h1 : u.val < γ
  · refine ⟨⟨2 * γ + u.val, by omega⟩, ?_⟩
    have hne : u ≠ ⟨2 * γ + u.val, by omega⟩ := fun heq => by
      have := congrArg Fin.val heq; dsimp at this; omega
    simp [extremalGraph, extAdj, Ne.symm hne, h1]
  · by_cases h2 : u.val < 2 * γ
    · refine ⟨⟨u.val - γ, by omega⟩, ?_⟩
      have hne : u ≠ ⟨u.val - γ, by omega⟩ := fun heq => by
        have := congrArg Fin.val heq; dsimp at this; omega
      have hlt : u.val - γ < γ := by omega
      have hbeq : (u.val == γ + (u.val - γ)) = true := beq_iff_eq.mpr (by omega)
      simp [extremalGraph, extAdj, Ne.symm hne, hlt, hbeq]
    · by_cases h3 : u.val < 3 * γ
      · refine ⟨⟨u.val - 2 * γ, by omega⟩, ?_⟩
        have hne : u ≠ ⟨u.val - 2 * γ, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        have hlt : u.val - 2 * γ < γ := by omega
        have hbeq : (u.val == 2 * γ + (u.val - 2 * γ)) = true := beq_iff_eq.mpr (by omega)
        simp [extremalGraph, extAdj, Ne.symm hne, hlt, hbeq]
      · refine ⟨⟨0, by omega⟩, ?_⟩
        have hne : u ≠ ⟨0, by omega⟩ := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        have h3' : 3 * γ ≤ u.val := by omega
        have h0 : 0 < 2 * γ := by omega
        simp [extremalGraph, extAdj, Ne.symm hne, h3', h0]

theorem extremalGraph_isUniqueMinDomSet (n γ : Nat) (hγ : γ ≥ 2) (hn : n ≥ 3 * γ) :
    (extremalGraph n γ).isUniqueMinDomSet (extD n γ) := by
  constructor
  · -- extD is dominating
    intro v
    by_cases h1 : v.val < γ
    · exact Or.inl (by simp [extD, h1])
    · right
      by_cases h2 : v.val < 2 * γ
      · refine ⟨⟨v.val - γ, by omega⟩, by simp [extD]; omega, ?_⟩
        have hne : (⟨v.val - γ, by omega⟩ : Fin n) ≠ v := fun heq => by
          have := congrArg Fin.val heq; dsimp at this; omega
        have hlt : v.val - γ < γ := by omega
        have hbeq : (v.val == γ + (v.val - γ)) = true := beq_iff_eq.mpr (by omega)
        simp [extremalGraph, extAdj, hne, hlt, hbeq]
      · by_cases h3 : v.val < 3 * γ
        · refine ⟨⟨v.val - 2 * γ, by omega⟩, by simp [extD]; omega, ?_⟩
          have hne : (⟨v.val - 2 * γ, by omega⟩ : Fin n) ≠ v := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          have hlt : v.val - 2 * γ < γ := by omega
          have hbeq : (v.val == 2 * γ + (v.val - 2 * γ)) = true := beq_iff_eq.mpr (by omega)
          simp [extremalGraph, extAdj, hne, hlt, hbeq]
        · refine ⟨⟨0, by omega⟩, by simp [extD]; omega, ?_⟩
          have hne : (⟨0, by omega⟩ : Fin n) ≠ v := fun heq => by
            have := congrArg Fin.val heq; dsimp at this; omega
          have h3' : 3 * γ ≤ v.val := by omega
          have h0 : 0 < 2 * γ := by omega
          simp [extremalGraph, extAdj, bne_iff_ne.mpr hne, h3', h0]
  · -- Any dominating set S has |S| ≥ γ, and if |S| = γ then S = extD
    intro S hSdom
    have hcardD := cardBool_extD n γ (by omega)
    -- For each i < γ, S must contain i or 2*γ + i!
    have hpair_hit : ∀ i : Nat, (hi : i < γ) →
        S ⟨i, by omega⟩ = true ∨ S ⟨2 * γ + i, by omega⟩ = true := by
      intro i hi
      let p2 : Fin n := ⟨2 * γ + i, by omega⟩
      rcases hSdom p2 with hmem | ⟨y, hyS, hadj⟩
      · exact Or.inr hmem
      · -- The only neighbor of p2 = 2*γ + i is i!
        have hy_eq : y = ⟨i, by omega⟩ := by
          apply Fin.ext
          simp only [extremalGraph, extAdj, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hadj
          dsimp only [p2] at hadj ⊢
          omega
        rw [hy_eq] at hyS
        exact Or.inl hyS
    -- Count hits in D ∪ P₂: cardBool S ≥ cardBool (S ∩ (D ∪ P₂)) ≥ γ!
    have hS_ge_γ : cardBool S ≥ γ := by
      -- Actually easier: compare sum over i ∈ [0, γ) of (S(i) + S(2γ+i)) ≤ cardBool S!
      have h1 : sumFin (fun v : Fin n => if v.val < γ then boolNat (S v) else 0) +
          sumFin (fun v : Fin n => if 2 * γ ≤ v.val && v.val < 3 * γ then boolNat (S v) else 0) ≤ cardBool S := by
        unfold cardBool
        rw [← sumFin_add]
        apply sumFin_le; intro v
        by_cases h1 : v.val < γ
        · have h2 : ¬(2 * γ ≤ v.val) := by omega
          simp [h1, h2]
        · by_cases h2 : 2 * γ ≤ v.val ∧ v.val < 3 * γ
          · simp [h1, h2.1, h2.2]
          · have h2' : (decide (2 * γ ≤ v.val) && decide (v.val < 3 * γ)) = false := by
              by_cases ha : 2 * γ ≤ v.val <;> by_cases hb : v.val < 3 * γ
              · exact absurd ⟨ha, hb⟩ h2
              · simp [ha, hb]
              · simp [ha]
              · simp [ha]
            simp [h1, h2']
      -- Re-index the second sum via shift by 2*γ:
      have hshift : ∀ k : Nat, (hk : k ≤ γ) →
          sumFin (fun v : Fin n => if v.val < k then boolNat (S v) else 0) +
          sumFin (fun v : Fin n => if 2 * γ ≤ v.val && v.val < 2 * γ + k then boolNat (S v) else 0) ≥ k := by
        intro k
        induction k with
        | zero => intro _; omega
        | succ m ihm =>
          intro hm
          have ih := ihm (by omega)
          let vm : Fin n := ⟨m, by omega⟩
          let wm : Fin n := ⟨2 * γ + m, by omega⟩
          have hs1 : sumFin (fun v : Fin n => if v.val < m + 1 then boolNat (S v) else 0) =
              sumFin (fun v : Fin n => if v.val < m then boolNat (S v) else 0) + boolNat (S vm) := by
            rw [← sumFin_single vm (boolNat (S vm)), ← sumFin_add]
            apply sumFin_congr; intro v
            by_cases hvm : v = vm
            · subst hvm; simp [vm]
            · have hne : v.val ≠ m := fun heq => hvm (Fin.ext heq)
              simp only [beq_false_of_ne hvm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              by_cases hlt : v.val < m
              · have hlt1 : v.val < m + 1 := by omega
                simp [hlt, hlt1]
              · have hlt1 : ¬(v.val < m + 1) := by omega
                simp [hlt, hlt1]
          have hs2 : sumFin (fun v : Fin n => if 2 * γ ≤ v.val && v.val < 2 * γ + (m + 1) then boolNat (S v) else 0) =
              sumFin (fun v : Fin n => if 2 * γ ≤ v.val && v.val < 2 * γ + m then boolNat (S v) else 0) + boolNat (S wm) := by
            rw [← sumFin_single wm (boolNat (S wm)), ← sumFin_add]
            apply sumFin_congr; intro v
            by_cases hwm : v = wm
            · subst hwm
              have hle : 2 * γ ≤ wm.val := by dsimp [wm]; omega
              have hlt1 : wm.val < 2 * γ + (m + 1) := by dsimp [wm]; omega
              have hlt0 : ¬(wm.val < 2 * γ + m) := by dsimp [wm]; omega
              simp [hle, hlt1, hlt0]
            · have hne : v.val ≠ 2 * γ + m := fun heq => hwm (Fin.ext heq)
              simp only [beq_false_of_ne hwm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
              by_cases hle : 2 * γ ≤ v.val
              · by_cases hlt : v.val < 2 * γ + m
                · have hlt1 : v.val < 2 * γ + (m + 1) := by omega
                  simp [hle, hlt, hlt1]
                · have hlt1 : ¬(v.val < 2 * γ + (m + 1)) := by omega
                  simp [hle, hlt, hlt1]
              · simp [hle]
          have hhit : boolNat (S vm) + boolNat (S wm) ≥ 1 := by
            rcases hpair_hit m (by omega) with h | h <;> simp [boolNat, vm, wm, h]
          omega
      have hge := hshift γ (Nat.le_refl _)
      have h3γ : 2 * γ + γ = 3 * γ := by omega
      rw [h3γ] at hge
      omega
    refine ⟨by omega, ?_⟩
    intro hcardS
    -- Since cardBool S = γ, S has NO vertices outside D ∪ P₂, and hits each pair {i, 2γ+i} ONCE!
    have hS_no_P1R : ∀ v : Fin n, (γ ≤ v.val ∧ v.val < 2 * γ) ∨ 3 * γ ≤ v.val → S v = false := by
      intro v hv
      cases hSv : S v with
      | false => rfl
      | true =>
        exfalso
        -- Then cardBool S ≥ (sum over D) + (sum over P₂) + 1 ≥ γ + 1!
        have h1 : sumFin (fun u : Fin n => if u.val < γ then boolNat (S u) else 0) +
            sumFin (fun u : Fin n => if 2 * γ ≤ u.val && u.val < 3 * γ then boolNat (S u) else 0) +
            1 ≤ cardBool S := by
          unfold cardBool
          rw [← sumFin_single v 1, ← sumFin_add, ← sumFin_add]
          apply sumFin_le; intro u
          by_cases huv : u = v
          · subst huv
            have hnot1 : ¬(u.val < γ) := by omega
            have hnot2 : (decide (2 * γ ≤ u.val) && decide (u.val < 3 * γ)) = false := by
              cases ha : decide (2 * γ ≤ u.val) <;> cases hb : decide (u.val < 3 * γ) <;> simp_all <;> omega
            simp [hnot1, hnot2, boolNat, hSv]
          · simp only [beq_false_of_ne huv, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            by_cases h1 : u.val < γ
            · have h2 : ¬(2 * γ ≤ u.val) := by omega
              simp [h1, h2]
            · by_cases h2 : 2 * γ ≤ u.val ∧ u.val < 3 * γ
              · simp [h1, h2.1, h2.2]
              · have h2' : (decide (2 * γ ≤ u.val) && decide (u.val < 3 * γ)) = false := by
                  by_cases ha : 2 * γ ≤ u.val <;> by_cases hb : u.val < 3 * γ
                  · exact absurd ⟨ha, hb⟩ h2
                  · simp [ha, hb]
                  · simp [ha]
                  · simp [ha]
                simp [h1, h2']
        -- Reuse the shift lower bound ≥ γ!
        have hshift : ∀ k : Nat, (hk : k ≤ γ) →
            sumFin (fun u : Fin n => if u.val < k then boolNat (S u) else 0) +
            sumFin (fun u : Fin n => if 2 * γ ≤ u.val && u.val < 2 * γ + k then boolNat (S u) else 0) ≥ k := by
          intro k
          induction k with
          | zero => intro _; omega
          | succ m ihm =>
            intro hm
            have ih := ihm (by omega)
            let vm : Fin n := ⟨m, by omega⟩
            let wm : Fin n := ⟨2 * γ + m, by omega⟩
            have hs1 : sumFin (fun u : Fin n => if u.val < m + 1 then boolNat (S u) else 0) =
                sumFin (fun u : Fin n => if u.val < m then boolNat (S u) else 0) + boolNat (S vm) := by
              rw [← sumFin_single vm (boolNat (S vm)), ← sumFin_add]
              apply sumFin_congr; intro u
              by_cases hvm : u = vm
              · subst hvm; simp [vm]
              · have hne : u.val ≠ m := fun heq => hvm (Fin.ext heq)
                simp only [beq_false_of_ne hvm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                by_cases hlt : u.val < m
                · have hlt1 : u.val < m + 1 := by omega
                  simp [hlt, hlt1]
                · have hlt1 : ¬(u.val < m + 1) := by omega
                  simp [hlt, hlt1]
            have hs2 : sumFin (fun u : Fin n => if 2 * γ ≤ u.val && u.val < 2 * γ + (m + 1) then boolNat (S u) else 0) =
                sumFin (fun u : Fin n => if 2 * γ ≤ u.val && u.val < 2 * γ + m then boolNat (S u) else 0) + boolNat (S wm) := by
              rw [← sumFin_single wm (boolNat (S wm)), ← sumFin_add]
              apply sumFin_congr; intro u
              by_cases hwm : u = wm
              · subst hwm
                have hle : 2 * γ ≤ wm.val := by dsimp [wm]; omega
                have hlt1 : wm.val < 2 * γ + (m + 1) := by dsimp [wm]; omega
                have hlt0 : ¬(wm.val < 2 * γ + m) := by dsimp [wm]; omega
                simp [hle, hlt1, hlt0]
              · have hne : u.val ≠ 2 * γ + m := fun heq => hwm (Fin.ext heq)
                simp only [beq_false_of_ne hwm, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
                by_cases hle : 2 * γ ≤ u.val
                · by_cases hlt : u.val < 2 * γ + m
                  · have hlt1 : u.val < 2 * γ + (m + 1) := by omega
                    simp [hle, hlt, hlt1]
                  · have hlt1 : ¬(u.val < 2 * γ + (m + 1)) := by omega
                    simp [hle, hlt, hlt1]
                · simp [hle]
            have hhit : boolNat (S vm) + boolNat (S wm) ≥ 1 := by
              rcases hpair_hit m (by omega) with h | h <;> simp [boolNat, vm, wm, h]
            omega
        have hge := hshift γ (Nat.le_refl _)
        have h3γ : 2 * γ + γ = 3 * γ := by omega
        rw [h3γ] at hge
        omega
    -- Now every i < γ MUST be in S (else γ + i ∈ P₁ is undominated by S ⊆ D ∪ P₂)!
    have hD_sub_S : ∀ u : Fin n, extD n γ u = true → S u = true := by
      intro u hu
      have hu_lt : u.val < γ := by simpa [extD] using hu
      let p1 : Fin n := ⟨γ + u.val, by omega⟩
      rcases hSdom p1 with hp1S | ⟨y, hyS, hadj⟩
      · have := hS_no_P1R p1 (Or.inl ⟨by dsimp [p1]; omega, by dsimp [p1]; omega⟩)
        rw [this] at hp1S; cases hp1S
      · -- y ∈ S implies y ∈ D ∪ P₂; only neighbor of p1 in D ∪ P₂ is u!
        have hy_eq : y = u := by
          apply Fin.ext
          have hnot_P1R : ¬((γ ≤ y.val ∧ y.val < 2 * γ) ∨ 3 * γ ≤ y.val) := fun h => by
            have := hS_no_P1R y h; rw [this] at hyS; cases hyS
          simp only [extremalGraph, extAdj, Bool.and_eq_true, Bool.or_eq_true,
            decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hadj
          dsimp [p1] at hadj
          omega
        rw [hy_eq] at hyS
        exact hyS
    -- Since extD ⊆ S and cardBool S = cardBool extD, S = extD!
    funext u
    cases hDu : extD n γ u with
    | true => exact hD_sub_S u hDu
    | false =>
      cases hSu : S u with
      | false => rfl
      | true =>
        exfalso
        have hgt : cardBool (extD n γ) < cardBool S := by
          unfold cardBool
          apply sumFin_gt_of_exists _ _ _ u
          · simp [boolNat, hDu, hSu]
          · intro v
            cases hDv : extD n γ v with
            | false => simp [boolNat]
            | true => simp [boolNat, hD_sub_S v hDv]
        omega

/-- Exact edge count of `extremalGraph n γ` in doubled form:
`2 * edgeCount + 2 * γ * (γ - 2) = (n - γ) * (n - γ - 1)`. -/
theorem extremalGraph_twoEdgeCount (n γ : Nat) (hγ : γ ≥ 2) (hn : n ≥ 3 * γ) :
    2 * (extremalGraph n γ).edgeCount + 2 * γ * (γ - 2) = (n - γ) * (n - γ - 1) := by
  let G := extremalGraph n γ
  let D := extD n γ
  have hpart := G.twoEdgeCount_partition D
  have htwo := G.twoEdgeCount_eq_two_mul_edgeCount
  have hcompl := G.twoEdgesIn_add_twoNonEdgesIn (fun v => !D v)
  have hcardD : cardBool D = γ := cardBool_extD n γ (by omega)
  have hcardU : cardBool (fun v => !D v) = n - γ := by
    have := cardBool_compl D; omega
  rw [hcardU] at hcompl
  -- 1. twoEdgesIn D = γ * (γ - 1) (D is a clique!)
  have hD_clique : G.twoEdgesIn D = γ * (γ - 1) := by
    have h0 : G.twoNonEdgesIn D = 0 := by
      unfold SimpleGraph.twoNonEdgesIn
      have hz : ∀ u, sumFin (fun v => if D u && D v && !(u == v) && !G.adj u v then 1 else 0) = 0 := by
        intro u
        have hz2 : ∀ v, (if D u && D v && !(u == v) && !G.adj u v then 1 else 0) = 0 := by
          intro v
          cases hu : D u with
          | false => simp
          | true =>
            cases hv : D v with
            | false => simp
            | true =>
              by_cases huv : u = v
              · subst huv; simp
              · have hu' : u.val < γ := by simpa [D, extD] using hu
                have hv' : v.val < γ := by simpa [D, extD] using hv
                have hadj : G.adj u v = true := by
                  simp [G, extremalGraph, extAdj, bne_iff_ne.mpr huv, hu', hv']
                simp [hadj]
        rw [sumFin_congr _ (fun _ => 0) hz2, sumFin_const, Nat.mul_zero]
      rw [sumFin_congr _ (fun _ => 0) hz, sumFin_const, Nat.mul_zero]
    have htot := G.twoEdgesIn_add_twoNonEdgesIn D
    rw [hcardD] at htot; omega
  -- 2. crossEdges D (!D) = γ + γ + γ * (n - 3 * γ)
  have hcross : G.crossEdges D (fun v => !D v) = 2 * γ + γ * (n - 3 * γ) := by
    unfold SimpleGraph.crossEdges
    -- Each u ∈ D has degree in !D equal to 2 + (n - 3*γ)!
    have hdeg : ∀ u : Fin n,
        sumFin (fun v => if D u && !D v && G.adj u v then 1 else 0) =
        if D u then (2 + (n - 3 * γ)) else 0 := by
      intro u
      cases hu : D u with
      | false =>
        simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        rw [sumFin_const, Nat.mul_zero]
      | true =>
        simp only [Bool.true_and, ↓reduceIte]
        have hu_lt : u.val < γ := by simpa [D, extD] using hu
        let p1 : Fin n := ⟨γ + u.val, by omega⟩
        let p2 : Fin n := ⟨2 * γ + u.val, by omega⟩
        have hpt : ∀ v : Fin n,
            (if !D v && G.adj u v then 1 else 0) =
            (if v == p1 then 1 else 0) + (if v == p2 then 1 else 0) +
            boolNat (decide (3 * γ ≤ v.val) && decide (v.val < n)) := by
          intro v
          by_cases hv1 : v = p1
          · subst hv1
            have hne : u ≠ p1 := fun heq => by have := congrArg Fin.val heq; dsimp [p1] at this; omega
            have hne12 : p1 ≠ p2 := fun heq => by have := congrArg Fin.val heq; dsimp [p1, p2] at this; omega
            have hnotD : D p1 = false := by simp [D, extD, p1]
            have hadj : G.adj u p1 = true := by simp [G, extremalGraph, extAdj, bne_iff_ne.mpr hne, hu_lt, p1]
            have hnotR : ¬(3 * γ ≤ p1.val) := by dsimp [p1]; omega
            simp [hnotD, hadj, beq_false_of_ne hne12, boolNat, hnotR]
          · by_cases hv2 : v = p2
            · subst hv2
              have hne : u ≠ p2 := fun heq => by have := congrArg Fin.val heq; dsimp [p2] at this; omega
              have hnotD : D p2 = false := by simp [D, extD, p2]; omega
              have hadj : G.adj u p2 = true := by simp [G, extremalGraph, extAdj, bne_iff_ne.mpr hne, hu_lt, p2]
              have hnotR : ¬(3 * γ ≤ p2.val) := by dsimp [p2]; omega
              simp [hnotD, hadj, beq_false_of_ne hv1, boolNat, hnotR]
            · by_cases hvR : 3 * γ ≤ v.val
              · have hne : u ≠ v := fun heq => by subst heq; omega
                have hnotD : D v = false := by simp [D, extD]; omega
                have hadj : G.adj u v = true := by
                  have hu2 : u.val < 2 * γ := by omega
                  simp [G, extremalGraph, extAdj, bne_iff_ne.mpr hne, hvR, hu2]
                simp [hnotD, hadj, beq_false_of_ne hv1, beq_false_of_ne hv2, boolNat, hvR, v.isLt]
              · have hnotadj : (!D v && G.adj u v) = false := by
                  cases hDv : D v with
                  | true => simp
                  | false =>
                    simp only [Bool.not_false, Bool.true_and]
                    cases ha : G.adj u v with
                    | false => rfl
                    | true =>
                      exfalso
                      have hv_ge : γ ≤ v.val := by
                        by_cases hlt : v.val < γ
                        · simp [D, extD, hlt] at hDv
                        · omega
                      simp only [G, extremalGraph, extAdj, Bool.and_eq_true, Bool.or_eq_true,
                        decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ha
                      have hne1 : v.val ≠ γ + u.val := fun heq => hv1 (Fin.ext heq)
                      have hne2 : v.val ≠ 2 * γ + u.val := fun heq => hv2 (Fin.ext heq)
                      omega
                simp [hnotadj, beq_false_of_ne hv1, beq_false_of_ne hv2, boolNat, hvR]
        rw [sumFin_congr _ _ hpt, sumFin_add, sumFin_add, sumFin_single p1 1, sumFin_single p2 1]
        have hR : sumFin (fun v : Fin n => boolNat (decide (3 * γ ≤ v.val) && decide (v.val < n))) = n - 3 * γ :=
          cardBool_range n (3 * γ) n (by omega) (Nat.le_refl _)
        omega
    rw [sumFin_congr _ _ hdeg]
    have hmul : sumFin (fun u => if D u then 2 + (n - 3 * γ) else 0) = (2 + (n - 3 * γ)) * cardBool D := by
      unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro u; cases D u <;> simp [boolNat]
    rw [hmul, hcardD, Nat.add_mul, Nat.mul_comm (n - 3 * γ) γ]
  -- 3. twoNonEdgesIn (!D) = γ * (γ - 1) + 2 * γ * (n - 2 * γ)
  -- Non-edges in !D are exactly pairs (u, v) with u ≠ v, u, v ∈ !D, and (u ∈ P₂ ∨ v ∈ P₂)!
  have hnonU : G.twoNonEdgesIn (fun v => !D v) = γ * (γ - 1) + 2 * γ * (n - 2 * γ) := by
    let P2 : Fin n → Bool := fun v => decide (2 * γ ≤ v.val) && decide (v.val < 3 * γ)
    let Uother : Fin n → Bool := fun v => !D v && !P2 v
    have hU_eq : (fun v => !D v) = (fun v => P2 v || Uother v) := by
      funext v; unfold Uother P2 D extD
      by_cases h1 : v.val < γ
      · have h2 : ¬(2 * γ ≤ v.val) := by omega
        simp [h1, h2]
      · cases decide (2 * γ ≤ v.val) <;> cases decide (v.val < 3 * γ) <;> simp [h1]
    have hdisj : ∀ v, P2 v = true → Uother v = false := by
      intro v hv; simp [Uother, hv]
    have hpartU := G.twoNonEdgesIn_partition P2 Uother hdisj
    rw [← hU_eq] at hpartU
    have hcardP2 : cardBool P2 = γ := by
      have := cardBool_range n (2 * γ) (3 * γ) (by omega) (by omega)
      change cardBool P2 = 3 * γ - 2 * γ at this; omega
    have hcardUother : cardBool Uother = n - 2 * γ := by
      have h1 := cardBool_disjoint_or P2 Uother hdisj
      rw [← hU_eq, hcardU] at h1; omega
    -- P2 is an independent set => twoNonEdgesIn P2 = γ * (γ - 1)
    have hP2_indep : G.twoNonEdgesIn P2 = γ * (γ - 1) := by
      have h0 : G.twoEdgesIn P2 = 0 := by
        unfold SimpleGraph.twoEdgesIn
        have hz : ∀ u, sumFin (fun v => if P2 u && P2 v && G.adj u v then 1 else 0) = 0 := by
          intro u
          have hz2 : ∀ v, (if P2 u && P2 v && G.adj u v then 1 else 0) = 0 := by
            intro v
            cases hu : P2 u with
            | false => simp
            | true =>
              cases hv : P2 v with
              | false => simp
              | true =>
                simp only [P2, Bool.and_eq_true, decide_eq_true_eq] at hu hv
                have hnotadj : G.adj u v = false := by
                  cases ha : G.adj u v with
                  | false => rfl
                  | true =>
                    simp only [G, extremalGraph, extAdj, Bool.and_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ha
                    omega
                simp [hnotadj]
          rw [sumFin_congr _ (fun _ => 0) hz2, sumFin_const, Nat.mul_zero]
        rw [sumFin_congr _ (fun _ => 0) hz, sumFin_const, Nat.mul_zero]
      have htot := G.twoEdgesIn_add_twoNonEdgesIn P2
      rw [hcardP2] at htot; omega
    -- Uother = P₁ ∪ R is a clique => twoNonEdgesIn Uother = 0
    have hUother_clique : G.twoNonEdgesIn Uother = 0 := by
      unfold SimpleGraph.twoNonEdgesIn
      have hz : ∀ u, sumFin (fun v => if Uother u && Uother v && !(u == v) && !G.adj u v then 1 else 0) = 0 := by
        intro u
        have hz2 : ∀ v, (if Uother u && Uother v && !(u == v) && !G.adj u v then 1 else 0) = 0 := by
          intro v
          cases hu : Uother u with
          | false => simp
          | true =>
            cases hv : Uother v with
            | false => simp
            | true =>
              by_cases huv : u = v
              · subst huv; simp
              · have hu' : (γ ≤ u.val ∧ u.val < 2 * γ) ∨ 3 * γ ≤ u.val := by
                  simp only [Uother, D, extD, P2, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not, Bool.and_eq_false_iff] at hu
                  rcases hu with ⟨h1, h2 | h2⟩ <;> simp at h2 <;> omega
                have hv' : (γ ≤ v.val ∧ v.val < 2 * γ) ∨ 3 * γ ≤ v.val := by
                  simp only [Uother, D, extD, P2, Bool.and_eq_true, Bool.not_eq_true',
                    decide_eq_false_iff_not, Bool.and_eq_false_iff] at hv
                  rcases hv with ⟨h1, h2 | h2⟩ <;> simp at h2 <;> omega
                have hadj : G.adj u v = true := by
                  rcases hu' with ⟨hu1, hu2⟩ | hu3 <;> rcases hv' with ⟨hv1, hv2⟩ | hv3
                  · simp [G, extremalGraph, extAdj, bne_iff_ne.mpr huv, hu1, hu2, hv1, hv2]
                  · simp [G, extremalGraph, extAdj, bne_iff_ne.mpr huv, hv3, hu2]
                  · simp [G, extremalGraph, extAdj, bne_iff_ne.mpr huv, hu3, hv2]
                  · simp [G, extremalGraph, extAdj, bne_iff_ne.mpr huv, hu3, hv3]
                simp [hadj]
        rw [sumFin_congr _ (fun _ => 0) hz2, sumFin_const, Nat.mul_zero]
      rw [sumFin_congr _ (fun _ => 0) hz, sumFin_const, Nat.mul_zero]
    -- No edges between P2 and Uother => crossNonEdges P2 Uother = γ * (n - 2 * γ)
    have hP2_Uother : G.crossNonEdges P2 Uother = γ * (n - 2 * γ) := by
      unfold SimpleGraph.crossNonEdges
      have h1 : ∀ u, sumFin (fun v => if P2 u && Uother v && !(u == v) && !G.adj u v then 1 else 0) =
          if P2 u then cardBool Uother else 0 := by
        intro u
        cases hu : P2 u with
        | false =>
          simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          rw [sumFin_const, Nat.mul_zero]
        | true =>
          simp only [Bool.true_and, ↓reduceIte]
          unfold cardBool
          apply sumFin_congr; intro v
          cases hv : Uother v with
          | false => simp [boolNat]
          | true =>
            have hne : u ≠ v := fun heq => by
              subst heq; have := hdisj u hu; rw [this] at hv; cases hv
            have hu' : 2 * γ ≤ u.val ∧ u.val < 3 * γ := by
              simpa [P2, Bool.and_eq_true, decide_eq_true_eq] using hu
            have hv' : γ ≤ v.val := by
              simp only [Uother, D, extD, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
              omega
            have hnotadj : G.adj u v = false := by
              cases ha : G.adj u v with
              | false => rfl
              | true =>
                simp only [G, extremalGraph, extAdj, Bool.and_eq_true, Bool.or_eq_true,
                  decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at ha
                omega
            simp [boolNat, beq_false_of_ne hne, hnotadj]
      rw [sumFin_congr _ _ h1]
      have hmul : sumFin (fun u => if P2 u then cardBool Uother else 0) = cardBool Uother * cardBool P2 := by
        unfold cardBool; rw [← sumFin_mul_left]; apply sumFin_congr; intro u; cases P2 u <;> simp [boolNat]
      rw [hmul, hcardP2, hcardUother, Nat.mul_comm]
    rw [hpartU, hP2_indep, hUother_clique, hP2_Uother, Nat.mul_assoc]
    omega
  -- Combine all three exact counts!
  -- Need: 2 * (2γ + γ(n - 3γ)) + 2γ(γ - 2) = 2γ(n - 2γ)!
  have halg : 2 * (2 * γ + γ * (n - 3 * γ)) + 2 * γ * (γ - 2) = 2 * γ * (n - 2 * γ) := by
    have h1 : n - 2 * γ = (n - 3 * γ) + γ := by omega
    rw [h1, Nat.mul_add, Nat.mul_add]
    have h2 : 2 * γ * (γ - 2) + 4 * γ = 2 * γ * γ := by
      have hγeq : (γ - 2) + 2 = γ := by omega
      calc 2 * γ * (γ - 2) + 4 * γ
          = 2 * γ * (γ - 2) + 2 * γ * 2 := by omega
        _ = 2 * γ * ((γ - 2) + 2) := (Nat.mul_add (2 * γ) (γ - 2) 2).symm
        _ = 2 * γ * γ := by rw [hγeq]
    have h3 : 2 * (γ * (n - 3 * γ)) = 2 * γ * (n - 3 * γ) := (Nat.mul_assoc 2 γ _).symm
    omega
  change 2 * G.edgeCount + 2 * γ * (γ - 2) = (n - γ) * (n - γ - 1)
  omega

/-- Exact edge count of `extremalGraph n γ`:
`edgeCount = (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2)`. -/
theorem extremalGraph_edgeCount (n γ : Nat) (hγ : γ ≥ 2) (hn : n ≥ 3 * γ) :
    (extremalGraph n γ).edgeCount = (n - γ) * (n - γ - 1) / 2 - γ * (γ - 2) := by
  have h2 := extremalGraph_twoEdgeCount n γ hγ hn
  have heven : ∀ m : Nat, m * (m - 1) % 2 = 0 := by
    intro m
    cases m with
    | zero => simp
    | succ k =>
      have hk : k = 2 * (k / 2) + k % 2 := (Nat.div_add_mod k 2).symm
      cases hmod : k % 2 with
      | zero =>
        have hk0 : k = 2 * (k / 2) := by omega
        have : (k + 1) * k = 2 * ((k + 1) * (k / 2)) := by
          calc (k + 1) * k = (k + 1) * (2 * (k / 2)) := by rw [← hk0]
            _ = 2 * ((k + 1) * (k / 2)) := by rw [Nat.mul_left_comm]
        simp only [Nat.add_sub_cancel]; omega
      | succ r =>
        have hk1 : k = 2 * (k / 2) + 1 := by omega
        have : (k + 1) * k = 2 * ((k / 2 + 1) * k) := by
          rw [show k + 1 = 2 * (k / 2 + 1) by omega, Nat.mul_assoc]
        simp only [Nat.add_sub_cancel]; omega
  have hm := heven (n - γ)
  have h2eq : 2 * γ * (γ - 2) = 2 * (γ * (γ - 2)) := Nat.mul_assoc 2 _ _
  omega

end Extremal

end FischermannUMD
