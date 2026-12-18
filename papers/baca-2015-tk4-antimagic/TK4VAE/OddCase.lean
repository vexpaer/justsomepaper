/-
TK4VAE/OddCase.lean
Pure Init-only Lean 4.36.0 proof that `3 K_4` admits a `(23, 1)`-VAE labeling
and `(2*m + 3) K_4` admits a `(14*m + 23, 1)`-VAE labeling for every `m ≥ 1`
(i.e., all odd `t ≥ 3`).
-/

import TK4VAE.Defs

namespace TK4VAE

/-! ### Part 1: Explicit witness for `t = 3` (`a = 23`) -/

def threeEdgeLabel (i k : Nat) : Nat :=
  match i with
  | 0 => match k with | 0 => 12 | 1 => 18 | 2 => 10 | 3 => 13 | 4 => 3 | _ => 1
  | 1 => match k with | 0 => 2  | 1 => 7  | 2 => 6  | 3 => 9  | 4 => 16 | _ => 17
  | _ => match k with | 0 => 4  | 1 => 11 | 2 => 5  | 3 => 8  | 4 => 14 | _ => 15

theorem exists_a1vae_three : IsA1VAELabeling 3 23 threeEdgeLabel where
  edge_range := fun i k hi hk => by
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
    rcases hi3 with rfl | rfl | rfl <;>
      rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [threeEdgeLabel]
  edge_inj := fun i₁ k₁ i₂ k₂ hi₁ hk₁ hi₂ hk₂ heq => by
    have hi1 : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 := by omega
    have hi2 : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 := by omega
    have hk1 : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 3 ∨ k₁ = 4 ∨ k₁ = 5 := by omega
    have hk2 : k₂ = 0 ∨ k₂ = 1 ∨ k₂ = 2 ∨ k₂ = 3 ∨ k₂ = 4 ∨ k₂ = 5 := by omega
    rcases hi1 with rfl | rfl | rfl <;> rcases hi2 with rfl | rfl | rfl <;>
      rcases hk1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hk2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [threeEdgeLabel] at heq ⊢
  weight_range := fun i r hi => by
    have hi3 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases r with ⟨a, ha⟩
    have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases hi3 with rfl | rfl | rfl <;> rcases ha4 with rfl | rfl | rfl | rfl <;>
      simp [vertexWeight, threeEdgeLabel]
  weight_inj := fun i₁ r₁ i₂ r₂ hi₁ hi₂ heq => by
    have hi1 : i₁ = 0 ∨ i₁ = 1 ∨ i₁ = 2 := by omega
    have hi2 : i₂ = 0 ∨ i₂ = 1 ∨ i₂ = 2 := by omega
    rcases r₁ with ⟨a₁, ha₁⟩; rcases r₂ with ⟨a₂, ha₂⟩
    have h1 : a₁ = 0 ∨ a₁ = 1 ∨ a₁ = 2 ∨ a₁ = 3 := by omega
    have h2 : a₂ = 0 ∨ a₂ = 1 ∨ a₂ = 2 ∨ a₂ = 3 := by omega
    rcases hi1 with rfl | rfl | rfl <;> rcases hi2 with rfl | rfl | rfl <;>
      rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
      simp [vertexWeight, threeEdgeLabel] at heq ⊢

/-! ### Part 2: Closed-form family for all odd `t = 2*m + 3` (`m ≥ 1`, `a = 14*m + 23`) -/

def branchIdx (m i : Nat) : Nat :=
  if i < m then 0
  else if i < 2 * m then 1
  else if i = 2 * m then 2
  else if i = 2 * m + 1 then 3
  else 4

private theorem branchIdx_lt_5 (m i : Nat) : branchIdx m i < 5 := by
  unfold branchIdx
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split <;> omega

private theorem branchIdx_eq_0 {m i : Nat} (h : branchIdx m i = 0) : i < m := by
  unfold branchIdx at h
  split at h <;> try exact ‹i < m›
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> contradiction

private theorem branchIdx_eq_1 {m i : Nat} (h : branchIdx m i = 1) : ¬ i < m ∧ i < 2 * m := by
  unfold branchIdx at h
  split at h
  · contradiction
  · split at h
    · exact ⟨‹¬ i < m›, ‹i < 2 * m›⟩
    · split at h <;> try contradiction
      split at h <;> contradiction

private theorem branchIdx_eq_2 {m i : Nat} (h : branchIdx m i = 2) : i = 2 * m := by
  unfold branchIdx at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · exact ‹i = 2 * m›
      · split at h <;> contradiction

private theorem branchIdx_eq_3 {m i : Nat} (h : branchIdx m i = 3) : i = 2 * m + 1 := by
  unfold branchIdx at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · exact ‹i = 2 * m + 1›
        · contradiction

def oddGe5EdgeLabel (m i k : Nat) : Nat :=
  match branchIdx m i with
  | 0 =>
    match k with
    | 0 => 2 + i
    | 1 => m + 2 + i
    | 2 => 9 * m + 14 + i
    | 3 => 11 * m + 18 + i
    | 4 => 9 * m + 13 - i
    | _ => 5 * m + 7 - i
  | 1 =>
    let j := i - m
    match k with
    | 0 => 7 * m + 12 + j
    | 1 => 5 * m + 8 + j
    | 2 => 6 * m + 12 + j
    | 3 => 10 * m + 18 + j
    | 4 => 4 * m + 3 - j
    | _ => 3 * m + 3 - j
  | 2 =>
    match k with
    | 0 => 1
    | 1 => 4 * m + 7
    | 2 => 4 * m + 4
    | 3 => 6 * m + 8
    | 4 => 12 * m + 18
    | _ => 10 * m + 17
  | 3 =>
    match k with
    | 0 => 4 * m + 5
    | 1 => 2 * m + 2
    | 2 => 6 * m + 11
    | 3 => 8 * m + 13
    | 4 => 10 * m + 16
    | _ => 8 * m + 12
  | _ =>
    match k with
    | 0 => 10 * m + 15
    | 1 => 10 * m + 14
    | 2 => 6 * m + 10
    | 3 => 4 * m + 6
    | 4 => 6 * m + 9
    | _ => 2 * m + 3

private def oddEdgePiece (m i k : Nat) : Nat :=
  match branchIdx m i with
  | 0 => match k with | 0 => 1 | 1 => 2 | 2 => 22 | 3 => 28 | 4 => 21 | _ => 11
  | 1 => match k with | 0 => 18 | 1 => 12 | 2 => 17 | 3 => 27 | 4 => 6 | _ => 5
  | 2 => match k with | 0 => 0 | 1 => 10 | 2 => 7 | 3 => 13 | 4 => 29 | _ => 26
  | 3 => match k with | 0 => 8 | 1 => 3 | 2 => 16 | 3 => 20 | 4 => 25 | _ => 19
  | _ => match k with | 0 => 24 | 1 => 23 | 2 => 15 | 3 => 9 | 4 => 14 | _ => 4

private def edgePieceInv (p : Nat) : Nat × Nat :=
  match p with
  | 0  => (2, 0) | 1  => (0, 0) | 2  => (0, 1) | 3  => (3, 1) | 4  => (4, 5)
  | 5  => (1, 5) | 6  => (1, 4) | 7  => (2, 2) | 8  => (3, 0) | 9  => (4, 3)
  | 10 => (2, 1) | 11 => (0, 5) | 12 => (1, 1) | 13 => (2, 3) | 14 => (4, 4)
  | 15 => (4, 2) | 16 => (3, 2) | 17 => (1, 2) | 18 => (1, 0) | 19 => (3, 5)
  | 20 => (3, 3) | 21 => (0, 4) | 22 => (0, 2) | 23 => (4, 1) | 24 => (4, 0)
  | 25 => (3, 4) | 26 => (2, 5) | 27 => (1, 3) | 28 => (0, 3) | _  => (2, 4)

private def edgePieceLo (m p : Nat) : Nat :=
  match p with
  | 0 => 1
  | 1 => 2
  | 2 => m + 2
  | 3 => 2 * m + 2
  | 4 => 2 * m + 3
  | 5 => 2 * m + 4
  | 6 => 3 * m + 4
  | 7 => 4 * m + 4
  | 8 => 4 * m + 5
  | 9 => 4 * m + 6
  | 10 => 4 * m + 7
  | 11 => 4 * m + 8
  | 12 => 5 * m + 8
  | 13 => 6 * m + 8
  | 14 => 6 * m + 9
  | 15 => 6 * m + 10
  | 16 => 6 * m + 11
  | 17 => 6 * m + 12
  | 18 => 7 * m + 12
  | 19 => 8 * m + 12
  | 20 => 8 * m + 13
  | 21 => 8 * m + 14
  | 22 => 9 * m + 14
  | 23 => 10 * m + 14
  | 24 => 10 * m + 15
  | 25 => 10 * m + 16
  | 26 => 10 * m + 17
  | 27 => 10 * m + 18
  | 28 => 11 * m + 18
  | _ => 12 * m + 18

private def edgePieceHi (m p : Nat) : Nat :=
  match p with
  | 0 => 1
  | 1 => m + 1
  | 2 => 2 * m + 1
  | 3 => 2 * m + 2
  | 4 => 2 * m + 3
  | 5 => 3 * m + 3
  | 6 => 4 * m + 3
  | 7 => 4 * m + 4
  | 8 => 4 * m + 5
  | 9 => 4 * m + 6
  | 10 => 4 * m + 7
  | 11 => 5 * m + 7
  | 12 => 6 * m + 7
  | 13 => 6 * m + 8
  | 14 => 6 * m + 9
  | 15 => 6 * m + 10
  | 16 => 6 * m + 11
  | 17 => 7 * m + 11
  | 18 => 8 * m + 11
  | 19 => 8 * m + 12
  | 20 => 8 * m + 13
  | 21 => 9 * m + 13
  | 22 => 10 * m + 13
  | 23 => 10 * m + 14
  | 24 => 10 * m + 15
  | 25 => 10 * m + 16
  | 26 => 10 * m + 17
  | 27 => 11 * m + 17
  | 28 => 12 * m + 17
  | _ => 12 * m + 18

private theorem edgePiece_le (m p : Nat) (hm : 1 ≤ m) :
    edgePieceLo m p ≤ edgePieceHi m p := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [edgePieceLo, edgePieceHi] <;> omega

private theorem edgePiece_step (m p : Nat) (hp : p < 29) :
    edgePieceHi m p + 1 = edgePieceLo m (p + 1) := by
  have hp29 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
              p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨
              p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 := by omega
  rcases hp29 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [edgePieceHi, edgePieceLo]; try omega)

private theorem edgePiece_strict_mono (m p q : Nat) (hm : 1 ≤ m) (hpq : p < q) (hq : q < 30) :
    edgePieceHi m p < edgePieceLo m q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hpq) with hlt | heq
    · have h1 := ih hlt (by omega)
      have h2 := edgePiece_le m q hm
      have h3 := edgePiece_step m q (by omega)
      omega
    · subst heq
      have h3 := edgePiece_step m p (by omega)
      omega

private theorem edgePiece_bounds (m p : Nat) (hm : 1 ≤ m) (hp : p < 30) :
    1 ≤ edgePieceLo m p ∧ edgePieceHi m p ≤ 12 * m + 18 := by
  have hp30 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
              p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 ∨
              p = 20 ∨ p = 21 ∨ p = 22 ∨ p = 23 ∨ p = 24 ∨ p = 25 ∨ p = 26 ∨ p = 27 ∨ p = 28 ∨ p = 29 := by omega
  rcases hp30 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [edgePieceLo, edgePieceHi]; try omega)

private theorem oddEdgeLabel_in_piece (m i k : Nat) (hk : k < 6) :
    edgePieceLo m (oddEdgePiece m i k) ≤ oddGe5EdgeLabel m i k ∧
    oddGe5EdgeLabel m i k ≤ edgePieceHi m (oddEdgePiece m i k) := by
  have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have hb : branchIdx m i = 0 ∨ branchIdx m i = 1 ∨ branchIdx m i = 2 ∨ branchIdx m i = 3 ∨ branchIdx m i = 4 := by
    have := branchIdx_lt_5 m i; omega
  rcases hb with h | h | h | h | h
  · have hi := branchIdx_eq_0 h
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [oddGe5EdgeLabel, oddEdgePiece, h, edgePieceLo, edgePieceHi]; try omega)
  · have hi := branchIdx_eq_1 h
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [oddGe5EdgeLabel, oddEdgePiece, h, edgePieceLo, edgePieceHi]; try omega)
  · rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [oddGe5EdgeLabel, oddEdgePiece, h, edgePieceLo, edgePieceHi]; try omega)
  · rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [oddGe5EdgeLabel, oddEdgePiece, h, edgePieceLo, edgePieceHi]; try omega)
  · rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp [oddGe5EdgeLabel, oddEdgePiece, h, edgePieceLo, edgePieceHi]; try omega)

private theorem oddEdgePiece_lt_30 (m i k : Nat) (hk : k < 6) :
    oddEdgePiece m i k < 30 := by
  have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have hb : branchIdx m i = 0 ∨ branchIdx m i = 1 ∨ branchIdx m i = 2 ∨ branchIdx m i = 3 ∨ branchIdx m i = 4 := by
    have := branchIdx_lt_5 m i; omega
  rcases hb with h | h | h | h | h <;>
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [oddEdgePiece, h]

private theorem oddEdgePiece_left_inv (m i k : Nat) (hk : k < 6) :
    edgePieceInv (oddEdgePiece m i k) = (branchIdx m i, k) := by
  have hk6 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  have hb : branchIdx m i = 0 ∨ branchIdx m i = 1 ∨ branchIdx m i = 2 ∨ branchIdx m i = 3 ∨ branchIdx m i = 4 := by
    have := branchIdx_lt_5 m i; omega
  rcases hb with h | h | h | h | h <;>
    rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [oddEdgePiece, h, edgePieceInv]

private theorem oddEdgePiece_inj (m i₁ k₁ i₂ k₂ : Nat)
    (hk₁ : k₁ < 6) (hk₂ : k₂ < 6)
    (heq : oddEdgePiece m i₁ k₁ = oddEdgePiece m i₂ k₂) :
    branchIdx m i₁ = branchIdx m i₂ ∧ k₁ = k₂ := by
  have hinv := congrArg edgePieceInv heq
  rw [oddEdgePiece_left_inv m i₁ k₁ hk₁, oddEdgePiece_left_inv m i₂ k₂ hk₂] at hinv
  exact ⟨congrArg Prod.fst hinv, congrArg Prod.snd hinv⟩

private def oddBranchWeight (m i : Nat) (r : Fin 4) : Nat :=
  match branchIdx m i with
  | 0 =>
    match r with
    | ⟨0, _⟩ => 18 * m + 29 + i
    | ⟨1, _⟩ => 16 * m + 27 + i
    | ⟨2, _⟩ => 15 * m + 23 + i
    | ⟨3, _⟩ => 21 * m + 33 + i
  | 1 =>
    let j := i - m
    match r with
    | ⟨0, _⟩ => 17 * m + 27 + j
    | ⟨1, _⟩ => 20 * m + 33 + j
    | ⟨2, _⟩ => 14 * m + 23 + j
    | ⟨3, _⟩ => 19 * m + 29 + j
  | 2 =>
    match r with
    | ⟨0, _⟩ => 16 * m + 23
    | ⟨1, _⟩ => 16 * m + 26
    | ⟨2, _⟩ => 18 * m + 28
    | ⟨3, _⟩ => 22 * m + 33
  | 3 =>
    match r with
    | ⟨0, _⟩ => 20 * m + 32
    | ⟨1, _⟩ => 20 * m + 30
    | ⟨2, _⟩ => 16 * m + 25
    | ⟨3, _⟩ => 20 * m + 31
  | _ =>
    match r with
    | ⟨0, _⟩ => 22 * m + 34
    | ⟨1, _⟩ => 16 * m + 24
    | ⟨2, _⟩ => 18 * m + 27
    | ⟨3, _⟩ => 20 * m + 29

/-- Closed-form vertex weights for `oddGe5EdgeLabel`. -/
theorem oddGe5EdgeLabel_weight (m i : Nat) (r : Fin 4) :
    vertexWeight (oddGe5EdgeLabel m) i r = oddBranchWeight m i r := by
  rcases r with ⟨r, hr⟩
  have hr4 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  have hb : branchIdx m i = 0 ∨ branchIdx m i = 1 ∨ branchIdx m i = 2 ∨ branchIdx m i = 3 ∨ branchIdx m i = 4 := by
    have := branchIdx_lt_5 m i; omega
  rcases hb with h | h | h | h | h
  · have hi := branchIdx_eq_0 h
    rcases hr4 with rfl | rfl | rfl | rfl <;>
      (simp [vertexWeight, oddGe5EdgeLabel, oddBranchWeight, h]; try omega)
  · have hi := branchIdx_eq_1 h
    rcases hr4 with rfl | rfl | rfl | rfl <;>
      (simp [vertexWeight, oddGe5EdgeLabel, oddBranchWeight, h]; try omega)
  · rcases hr4 with rfl | rfl | rfl | rfl <;>
      (simp [vertexWeight, oddGe5EdgeLabel, oddBranchWeight, h]; try omega)
  · rcases hr4 with rfl | rfl | rfl | rfl <;>
      (simp [vertexWeight, oddGe5EdgeLabel, oddBranchWeight, h]; try omega)
  · rcases hr4 with rfl | rfl | rfl | rfl <;>
      (simp [vertexWeight, oddGe5EdgeLabel, oddBranchWeight, h]; try omega)

private def oddWeightPiece (m i : Nat) (r : Fin 4) : Nat :=
  match branchIdx m i with
  | 0 => match r with | ⟨0, _⟩ => 10 | ⟨1, _⟩ => 6 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 17
  | 1 => match r with | ⟨0, _⟩ => 7 | ⟨1, _⟩ => 16 | ⟨2, _⟩ => 0 | ⟨3, _⟩ => 11
  | 2 => match r with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 5 | ⟨2, _⟩ => 9 | ⟨3, _⟩ => 18
  | 3 => match r with | ⟨0, _⟩ => 15 | ⟨1, _⟩ => 13 | ⟨2, _⟩ => 4 | ⟨3, _⟩ => 14
  | _ => match r with | ⟨0, _⟩ => 19 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 8 | ⟨3, _⟩ => 12

private def weightPieceInv (p : Nat) : Nat × Nat :=
  match p with
  | 0  => (1, 2) | 1  => (0, 2) | 2  => (2, 0) | 3  => (4, 1) | 4  => (3, 2)
  | 5  => (2, 1) | 6  => (0, 1) | 7  => (1, 0) | 8  => (4, 2) | 9  => (2, 2)
  | 10 => (0, 0) | 11 => (1, 3) | 12 => (4, 3) | 13 => (3, 1) | 14 => (3, 3)
  | 15 => (3, 0) | 16 => (1, 1) | 17 => (0, 3) | 18 => (2, 3) | _  => (4, 0)

private def weightPieceLo (m p : Nat) : Nat :=
  match p with
  | 0 => 14 * m + 23
  | 1 => 15 * m + 23
  | 2 => 16 * m + 23
  | 3 => 16 * m + 24
  | 4 => 16 * m + 25
  | 5 => 16 * m + 26
  | 6 => 16 * m + 27
  | 7 => 17 * m + 27
  | 8 => 18 * m + 27
  | 9 => 18 * m + 28
  | 10 => 18 * m + 29
  | 11 => 19 * m + 29
  | 12 => 20 * m + 29
  | 13 => 20 * m + 30
  | 14 => 20 * m + 31
  | 15 => 20 * m + 32
  | 16 => 20 * m + 33
  | 17 => 21 * m + 33
  | 18 => 22 * m + 33
  | _ => 22 * m + 34

private def weightPieceHi (m p : Nat) : Nat :=
  match p with
  | 0 => 15 * m + 22
  | 1 => 16 * m + 22
  | 2 => 16 * m + 23
  | 3 => 16 * m + 24
  | 4 => 16 * m + 25
  | 5 => 16 * m + 26
  | 6 => 17 * m + 26
  | 7 => 18 * m + 26
  | 8 => 18 * m + 27
  | 9 => 18 * m + 28
  | 10 => 19 * m + 28
  | 11 => 20 * m + 28
  | 12 => 20 * m + 29
  | 13 => 20 * m + 30
  | 14 => 20 * m + 31
  | 15 => 20 * m + 32
  | 16 => 21 * m + 32
  | 17 => 22 * m + 32
  | 18 => 22 * m + 33
  | _ => 22 * m + 34

private theorem weightPiece_le (m p : Nat) (hm : 1 ≤ m) :
    weightPieceLo m p ≤ weightPieceHi m p := by
  rcases p with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ |
                _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;>
    simp [weightPieceLo, weightPieceHi] <;> omega

private theorem weightPiece_step (m p : Nat) (hp : p < 19) :
    weightPieceHi m p + 1 = weightPieceLo m (p + 1) := by
  have hp19 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
              p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 := by omega
  rcases hp19 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [weightPieceHi, weightPieceLo]; try omega)

private theorem weightPiece_strict_mono (m p q : Nat) (hm : 1 ≤ m) (hpq : p < q) (hq : q < 20) :
    weightPieceHi m p < weightPieceLo m q := by
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hpq) with hlt | heq
    · have h1 := ih hlt (by omega)
      have h2 := weightPiece_le m q hm
      have h3 := weightPiece_step m q (by omega)
      omega
    · subst heq
      have h3 := weightPiece_step m p (by omega)
      omega

private theorem weightPiece_bounds (m p : Nat) (hm : 1 ≤ m) (hp : p < 20) :
    14 * m + 23 ≤ weightPieceLo m p ∧ weightPieceHi m p ≤ 22 * m + 34 := by
  have hp20 : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨
              p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ p = 18 ∨ p = 19 := by omega
  rcases hp20 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp [weightPieceLo, weightPieceHi]; omega)

private theorem oddWeight_in_piece (m i : Nat) (r : Fin 4) :
    weightPieceLo m (oddWeightPiece m i r) ≤ vertexWeight (oddGe5EdgeLabel m) i r ∧
    vertexWeight (oddGe5EdgeLabel m) i r ≤ weightPieceHi m (oddWeightPiece m i r) := by
  rw [oddGe5EdgeLabel_weight m i r]
  rcases r with ⟨a, ha⟩
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : branchIdx m i = 0 ∨ branchIdx m i = 1 ∨ branchIdx m i = 2 ∨ branchIdx m i = 3 ∨ branchIdx m i = 4 := by
    have := branchIdx_lt_5 m i; omega
  rcases hb with h | h | h | h | h
  · have hi := branchIdx_eq_0 h
    rcases ha4 with rfl | rfl | rfl | rfl <;>
      (simp [oddWeightPiece, oddBranchWeight, h, weightPieceLo, weightPieceHi]; try omega)
  · have hi := branchIdx_eq_1 h
    rcases ha4 with rfl | rfl | rfl | rfl <;>
      (simp [oddWeightPiece, oddBranchWeight, h, weightPieceLo, weightPieceHi]; try omega)
  · rcases ha4 with rfl | rfl | rfl | rfl <;>
      (simp [oddWeightPiece, oddBranchWeight, h, weightPieceLo, weightPieceHi]; try omega)
  · rcases ha4 with rfl | rfl | rfl | rfl <;>
      (simp [oddWeightPiece, oddBranchWeight, h, weightPieceLo, weightPieceHi]; try omega)
  · rcases ha4 with rfl | rfl | rfl | rfl <;>
      (simp [oddWeightPiece, oddBranchWeight, h, weightPieceLo, weightPieceHi]; try omega)

private theorem oddWeightPiece_lt_20 (m i : Nat) (r : Fin 4) :
    oddWeightPiece m i r < 20 := by
  rcases r with ⟨a, ha⟩
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : branchIdx m i = 0 ∨ branchIdx m i = 1 ∨ branchIdx m i = 2 ∨ branchIdx m i = 3 ∨ branchIdx m i = 4 := by
    have := branchIdx_lt_5 m i; omega
  rcases hb with h | h | h | h | h <;>
    rcases ha4 with rfl | rfl | rfl | rfl <;>
    simp [oddWeightPiece, h]

private theorem oddWeightPiece_left_inv (m i : Nat) (r : Fin 4) :
    weightPieceInv (oddWeightPiece m i r) = (branchIdx m i, r.val) := by
  rcases r with ⟨a, ha⟩
  have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hb : branchIdx m i = 0 ∨ branchIdx m i = 1 ∨ branchIdx m i = 2 ∨ branchIdx m i = 3 ∨ branchIdx m i = 4 := by
    have := branchIdx_lt_5 m i; omega
  rcases hb with h | h | h | h | h <;>
    rcases ha4 with rfl | rfl | rfl | rfl <;>
    simp [oddWeightPiece, h, weightPieceInv]

private theorem oddWeightPiece_inj (m i₁ : Nat) (r₁ : Fin 4) (i₂ : Nat) (r₂ : Fin 4)
    (heq : oddWeightPiece m i₁ r₁ = oddWeightPiece m i₂ r₂) :
    branchIdx m i₁ = branchIdx m i₂ ∧ r₁ = r₂ := by
  have hinv := congrArg weightPieceInv heq
  rw [oddWeightPiece_left_inv m i₁ r₁, oddWeightPiece_left_inv m i₂ r₂] at hinv
  have hb : branchIdx m i₁ = branchIdx m i₂ := congrArg Prod.fst hinv
  have hv : r₁.val = r₂.val := congrArg Prod.snd hinv
  exact ⟨hb, Fin.ext hv⟩

private theorem branchIdx_eq_4 {m i : Nat} (hi : i < 2 * m + 3) (h : branchIdx m i = 4) :
    i = 2 * m + 2 := by
  unfold branchIdx at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · split at h
        · contradiction
        · omega

/-- Main theorem for all odd `t = 2 * m + 3` (`m ≥ 1`, i.e. `t ≥ 5`). -/
theorem exists_a1vae_odd_ge5 (m : Nat) (hm : 1 ≤ m) :
    IsA1VAELabeling (2 * m + 3) (7 * (2 * m + 3) + 2) (oddGe5EdgeLabel m) where
  edge_range := fun i k _hi hk => by
    have ⟨hlo, hhi⟩ := oddEdgeLabel_in_piece m i k hk
    have hp := oddEdgePiece_lt_30 m i k hk
    have ⟨hb1, hb2⟩ := edgePiece_bounds m (oddEdgePiece m i k) hm hp
    omega
  edge_inj := fun i₁ k₁ i₂ k₂ hi₁ hk₁ hi₂ hk₂ heq => by
    have ⟨hlo₁, hhi₁⟩ := oddEdgeLabel_in_piece m i₁ k₁ hk₁
    have ⟨hlo₂, hhi₂⟩ := oddEdgeLabel_in_piece m i₂ k₂ hk₂
    have hp₁ := oddEdgePiece_lt_30 m i₁ k₁ hk₁
    have hp₂ := oddEdgePiece_lt_30 m i₂ k₂ hk₂
    have hpeq : oddEdgePiece m i₁ k₁ = oddEdgePiece m i₂ k₂ := by
      rcases Nat.lt_trichotomy (oddEdgePiece m i₁ k₁) (oddEdgePiece m i₂ k₂) with hlt | h | hgt
      · have := edgePiece_strict_mono m _ _ hm hlt hp₂; omega
      · exact h
      · have := edgePiece_strict_mono m _ _ hm hgt hp₁; omega
    have ⟨hb, hk⟩ := oddEdgePiece_inj m i₁ k₁ i₂ k₂ hk₁ hk₂ hpeq
    subst hk
    have hk6 : k₁ = 0 ∨ k₁ = 1 ∨ k₁ = 2 ∨ k₁ = 3 ∨ k₁ = 4 ∨ k₁ = 5 := by omega
    have hb1 : branchIdx m i₁ = 0 ∨ branchIdx m i₁ = 1 ∨ branchIdx m i₁ = 2 ∨
               branchIdx m i₁ = 3 ∨ branchIdx m i₁ = 4 := by
      have := branchIdx_lt_5 m i₁; omega
    rcases hb1 with h₁ | h₁ | h₁ | h₁ | h₁
    · have h₂ := h₁.symm.trans hb |>.symm
      rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [oddGe5EdgeLabel, h₁, h₂] at heq <;> exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have hi₁' := branchIdx_eq_1 h₁
      have hi₂' := branchIdx_eq_1 h₂
      rcases hk6 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [oddGe5EdgeLabel, h₁, h₂] at heq <;> exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have := branchIdx_eq_2 h₁; have := branchIdx_eq_2 h₂; exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have := branchIdx_eq_3 h₁; have := branchIdx_eq_3 h₂; exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have := branchIdx_eq_4 hi₁ h₁; have := branchIdx_eq_4 hi₂ h₂; exact ⟨by omega, rfl⟩
  weight_range := fun i r _hi => by
    have ⟨hlo, hhi⟩ := oddWeight_in_piece m i r
    have hp := oddWeightPiece_lt_20 m i r
    have ⟨hb1, hb2⟩ := weightPiece_bounds m (oddWeightPiece m i r) hm hp
    omega
  weight_inj := fun i₁ r₁ i₂ r₂ hi₁ hi₂ heq => by
    have ⟨hlo₁, hhi₁⟩ := oddWeight_in_piece m i₁ r₁
    have ⟨hlo₂, hhi₂⟩ := oddWeight_in_piece m i₂ r₂
    have hp₁ := oddWeightPiece_lt_20 m i₁ r₁
    have hp₂ := oddWeightPiece_lt_20 m i₂ r₂
    have hpeq : oddWeightPiece m i₁ r₁ = oddWeightPiece m i₂ r₂ := by
      rcases Nat.lt_trichotomy (oddWeightPiece m i₁ r₁) (oddWeightPiece m i₂ r₂) with hlt | h | hgt
      · have := weightPiece_strict_mono m _ _ hm hlt hp₂; omega
      · exact h
      · have := weightPiece_strict_mono m _ _ hm hgt hp₁; omega
    have ⟨hb, hr⟩ := oddWeightPiece_inj m i₁ r₁ i₂ r₂ hpeq
    subst hr
    rcases r₁ with ⟨a, ha⟩
    have ha4 : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rw [oddGe5EdgeLabel_weight m i₁ ⟨a, ha⟩, oddGe5EdgeLabel_weight m i₂ ⟨a, ha⟩] at heq
    have hb1 : branchIdx m i₁ = 0 ∨ branchIdx m i₁ = 1 ∨ branchIdx m i₁ = 2 ∨
               branchIdx m i₁ = 3 ∨ branchIdx m i₁ = 4 := by
      have := branchIdx_lt_5 m i₁; omega
    rcases hb1 with h₁ | h₁ | h₁ | h₁ | h₁
    · have h₂ := h₁.symm.trans hb |>.symm
      rcases ha4 with rfl | rfl | rfl | rfl <;>
        simp [oddBranchWeight, h₁, h₂] at heq <;> exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have hi₁' := branchIdx_eq_1 h₁
      have hi₂' := branchIdx_eq_1 h₂
      rcases ha4 with rfl | rfl | rfl | rfl <;>
        simp [oddBranchWeight, h₁, h₂] at heq <;> exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have := branchIdx_eq_2 h₁; have := branchIdx_eq_2 h₂; exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have := branchIdx_eq_3 h₁; have := branchIdx_eq_3 h₂; exact ⟨by omega, rfl⟩
    · have h₂ := h₁.symm.trans hb |>.symm
      have := branchIdx_eq_4 hi₁ h₁; have := branchIdx_eq_4 hi₂ h₂; exact ⟨by omega, rfl⟩

end TK4VAE
