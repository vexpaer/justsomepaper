/-
TK4VAE/EvenCase.lean
Pure Init-only Lean 4.36.0 proof that `(2*m) K_4` admits an `(a, 1)`-VAE labeling
with `a = 14*m + 2` for every `m ≥ 1` (i.e., all even `t ≥ 2`).
-/

import TK4VAE.Defs

namespace TK4VAE

/-- Closed-form edge labeling of `(2*m) K_4` for `m ≥ 1`. -/
def evenEdgeLabel (m i k : Nat) : Nat :=
  if i < m then
    match k with
    | 0 => i + 1
    | 1 => m + 1 + i
    | 2 => 10 * m + 1 + i
    | 3 => 8 * m + 1 + i
    | 4 => 10 * m - i
    | _ => 7 * m - i
  else
    let j := i - m
    match k with
    | 0 => 2 * m + 1 + j
    | 1 => 5 * m + 1 + j
    | 2 => 4 * m + 1 + j
    | 3 => 3 * m + 1 + j
    | 4 => 8 * m - j
    | _ => 12 * m - j

/-- Block index `0..11` for `evenEdgeLabel`. -/
private def evenEdgeBlock (m i k : Nat) : Nat :=
  if i < m then
    match k with
    | 0 => 0 | 1 => 1 | 2 => 10 | 3 => 8 | 4 => 9 | _ => 6
  else
    match k with
    | 0 => 2 | 1 => 5 | 2 => 4 | 3 => 3 | 4 => 7 | _ => 11

private theorem evenEdgeLabel_in_block (m i k : Nat) (hi : i < 2 * m) (hk : k < 6) :
    evenEdgeBlock m i k * m + 1 ≤ evenEdgeLabel m i k ∧
    evenEdgeLabel m i k ≤ (evenEdgeBlock m i k + 1) * m := by
  by_cases him : i < m
  · simp only [evenEdgeLabel, evenEdgeBlock, him, ↓reduceIte]
    rcases k with _ | _ | _ | _ | _ | _ <;> simp <;> omega
  · simp only [evenEdgeLabel, evenEdgeBlock, him, ↓reduceIte]
    rcases k with _ | _ | _ | _ | _ | _ <;> simp <;> omega

private theorem evenEdgeBlock_inj (m i₁ k₁ i₂ k₂ : Nat)
    (hk₁ : k₁ < 6) (hk₂ : k₂ < 6)
    (heq : evenEdgeBlock m i₁ k₁ = evenEdgeBlock m i₂ k₂) :
    (i₁ < m ↔ i₂ < m) ∧ k₁ = k₂ := by
  by_cases h₁ : i₁ < m <;> by_cases h₂ : i₂ < m <;>
    simp only [evenEdgeBlock, h₁, h₂, ↓reduceIte] at heq <;>
    (rcases k₁ with _ | _ | _ | _ | _ | _ <;>
     rcases k₂ with _ | _ | _ | _ | _ | _ <;>
     simp_all <;> omega)

/-- Closed-form vertex weights for `evenEdgeLabel`. -/
theorem evenEdgeLabel_weight (m i : Nat) (r : Fin 4) (hi : i < 2 * m) :
    vertexWeight (evenEdgeLabel m) i r =
    if i < m then
      match r with
      | ⟨0, _⟩ => 20 * m + 2 + i
      | ⟨1, _⟩ => 15 * m + 2 + i
      | ⟨2, _⟩ => 18 * m + 2 + i
      | ⟨3, _⟩ => 19 * m + 2 + i
    else
      let j := i - m
      match r with
      | ⟨0, _⟩ => 14 * m + 2 + j
      | ⟨1, _⟩ => 17 * m + 2 + j
      | ⟨2, _⟩ => 21 * m + 2 + j
      | ⟨3, _⟩ => 16 * m + 2 + j := by
  rcases r with ⟨r, hr⟩
  by_cases him : i < m
  · rcases r with _ | _ | _ | r'
    · simp [vertexWeight, evenEdgeLabel, him]; omega
    · simp [vertexWeight, evenEdgeLabel, him]; omega
    · simp [vertexWeight, evenEdgeLabel, him]; omega
    · have : r' = 0 := by omega
      subst this
      simp [vertexWeight, evenEdgeLabel, him]; omega
  · rcases r with _ | _ | _ | r'
    · simp [vertexWeight, evenEdgeLabel, him]; omega
    · simp [vertexWeight, evenEdgeLabel, him]; omega
    · simp [vertexWeight, evenEdgeLabel, him]; omega
    · have : r' = 0 := by omega
      subst this
      simp [vertexWeight, evenEdgeLabel, him]; omega

private def evenWeightBlock (m i : Nat) (r : Fin 4) : Nat :=
  if i < m then
    match r with | ⟨0, _⟩ => 6 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 5
  else
    match r with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 7 | ⟨3, _⟩ => 2

private theorem evenWeight_in_block (m i : Nat) (r : Fin 4) (hi : i < 2 * m) :
    14 * m + 2 + evenWeightBlock m i r * m ≤ vertexWeight (evenEdgeLabel m) i r ∧
    vertexWeight (evenEdgeLabel m) i r ≤ 14 * m + 1 + (evenWeightBlock m i r + 1) * m := by
  rw [evenEdgeLabel_weight m i r hi]
  rcases r with ⟨r, hr⟩
  by_cases him : i < m
  · rcases r with _ | _ | _ | r'
    · simp [evenWeightBlock, him]; omega
    · simp [evenWeightBlock, him]; omega
    · simp [evenWeightBlock, him]; omega
    · have : r' = 0 := by omega
      subst this
      simp [evenWeightBlock, him]; omega
  · rcases r with _ | _ | _ | r'
    · simp [evenWeightBlock, him]; omega
    · simp [evenWeightBlock, him]; omega
    · simp [evenWeightBlock, him]; omega
    · have : r' = 0 := by omega
      subst this
      simp [evenWeightBlock, him]; omega

private theorem evenWeightBlock_inj (m i₁ : Nat) (r₁ : Fin 4) (i₂ : Nat) (r₂ : Fin 4)
    (heq : evenWeightBlock m i₁ r₁ = evenWeightBlock m i₂ r₂) :
    (i₁ < m ↔ i₂ < m) ∧ r₁ = r₂ := by
  rcases r₁ with ⟨a₁, ha₁⟩; rcases r₂ with ⟨a₂, ha₂⟩
  have h1 : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by omega
  have h2 : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 ∨ a₂ = 3 := by omega
  by_cases him₁ : i₁ < m <;> by_cases him₂ : i₂ < m <;>
    rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
    simp [evenWeightBlock, him₁, him₂] at heq ⊢

/-- Main theorem for all even `t = 2 * m` (`m ≥ 1`). -/
theorem exists_a1vae_even (m : Nat) (hm : 1 ≤ m) :
    IsA1VAELabeling (2 * m) (7 * (2 * m) + 2) (evenEdgeLabel m) where
  edge_range := fun i k hi hk => by
    have ⟨hlo, hhi⟩ := evenEdgeLabel_in_block m i k hi hk
    have hb : evenEdgeBlock m i k ≤ 11 := by
      by_cases him : i < m <;> rcases k with _ | _ | _ | _ | _ | _ <;>
        simp [evenEdgeBlock, him] <;> omega
    have hmul : (evenEdgeBlock m i k + 1) * m ≤ 12 * m := Nat.mul_le_mul_right m (by omega)
    omega
  edge_inj := fun i₁ k₁ i₂ k₂ hi₁ hk₁ hi₂ hk₂ heq => by
    have ⟨hlo₁, hhi₁⟩ := evenEdgeLabel_in_block m i₁ k₁ hi₁ hk₁
    have ⟨hlo₂, hhi₂⟩ := evenEdgeLabel_in_block m i₂ k₂ hi₂ hk₂
    have hbeq : evenEdgeBlock m i₁ k₁ = evenEdgeBlock m i₂ k₂ := by
      rcases Nat.lt_trichotomy (evenEdgeBlock m i₁ k₁) (evenEdgeBlock m i₂ k₂) with hlt | heqb | hgt
      · have hle : (evenEdgeBlock m i₁ k₁ + 1) * m ≤ evenEdgeBlock m i₂ k₂ * m :=
          Nat.mul_le_mul_right m hlt
        omega
      · exact heqb
      · have hle : (evenEdgeBlock m i₂ k₂ + 1) * m ≤ evenEdgeBlock m i₁ k₁ * m :=
          Nat.mul_le_mul_right m hgt
        omega
    have ⟨hside, hk⟩ := evenEdgeBlock_inj m i₁ k₁ i₂ k₂ hk₁ hk₂ hbeq
    subst hk
    by_cases h₁ : i₁ < m
    · have h₂ : i₂ < m := hside.mp h₁
      simp only [evenEdgeLabel, h₁, h₂, ↓reduceIte] at heq
      rcases k₁ with _ | _ | _ | _ | _ | _ <;> simp at heq <;> exact ⟨by omega, rfl⟩
    · have h₂ : ¬ i₂ < m := fun h => h₁ (hside.mpr h)
      simp only [evenEdgeLabel, h₁, h₂, ↓reduceIte] at heq
      rcases k₁ with _ | _ | _ | _ | _ | _ <;> simp at heq <;> exact ⟨by omega, rfl⟩
  weight_range := fun i r hi => by
    have ⟨hlo, hhi⟩ := evenWeight_in_block m i r hi
    have hb : evenWeightBlock m i r ≤ 7 := by
      rcases r with ⟨a, ha⟩
      have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
      by_cases him : i < m <;> rcases ha4 with rfl | rfl | rfl | rfl <;>
        simp [evenWeightBlock, him]
    have hmul : (evenWeightBlock m i r + 1) * m ≤ 8 * m := Nat.mul_le_mul_right m (by omega)
    omega
  weight_inj := fun i₁ r₁ i₂ r₂ hi₁ hi₂ heq => by
    have ⟨hlo₁, hhi₁⟩ := evenWeight_in_block m i₁ r₁ hi₁
    have ⟨hlo₂, hhi₂⟩ := evenWeight_in_block m i₂ r₂ hi₂
    have hbeq : evenWeightBlock m i₁ r₁ = evenWeightBlock m i₂ r₂ := by
      rcases Nat.lt_trichotomy (evenWeightBlock m i₁ r₁) (evenWeightBlock m i₂ r₂) with hlt | heqb | hgt
      · have hle : (evenWeightBlock m i₁ r₁ + 1) * m ≤ evenWeightBlock m i₂ r₂ * m :=
          Nat.mul_le_mul_right m hlt
        omega
      · exact heqb
      · have hle : (evenWeightBlock m i₂ r₂ + 1) * m ≤ evenWeightBlock m i₁ r₁ * m :=
          Nat.mul_le_mul_right m hgt
        omega
    have ⟨hside, hr⟩ := evenWeightBlock_inj m i₁ r₁ i₂ r₂ hbeq
    subst hr
    rw [evenEdgeLabel_weight m i₁ r₁ hi₁, evenEdgeLabel_weight m i₂ r₁ hi₂] at heq
    rcases r₁ with ⟨a, ha⟩
    have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    by_cases h₁ : i₁ < m
    · have h₂ : i₂ < m := hside.mp h₁
      rcases ha4 with rfl | rfl | rfl | rfl <;> simp [h₁, h₂] at heq <;> exact ⟨by omega, rfl⟩
    · have h₂ : ¬ i₂ < m := fun h => h₁ (hside.mpr h)
      rcases ha4 with rfl | rfl | rfl | rfl <;> simp [h₁, h₂] at heq <;> exact ⟨by omega, rfl⟩

end TK4VAE
