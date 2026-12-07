/-
  DihedralMagic/Necessity.lean
  Necessary conditions for the existence of a dihedral semi-magic square SMS_{D_l}(n):
  if 1 ≤ n, 2 * l = n * n, and SMS_{D_l}(n) exists, then n is even and n ≥ 4.
-/
import DihedralMagic.Group

namespace DihedralMagic

private theorem dihedral2_mul_comm_aux :
    ∀ (bx by_ : Bool) (ex ey : Fin 2),
      ({ isRefl := bx, exp := ex } : Dihedral 2) * { isRefl := by_, exp := ey } =
      { isRefl := by_, exp := ey } * { isRefl := bx, exp := ex } := by
  decide

/-- In `D_2` (isomorphic to `Z_2 × Z_2`), multiplication is commutative. -/
theorem dihedral2_mul_comm (x y : Dihedral 2) : x * y = y * x := by
  cases x; cases y; exact dihedral2_mul_comm_aux _ _ _ _

private theorem dihedral2_mul_cancel_left_aux :
    ∀ (ba bb bc : Bool) (ea eb ec : Fin 2),
      ({ isRefl := ba, exp := ea } : Dihedral 2) * { isRefl := bb, exp := eb } =
      { isRefl := ba, exp := ea } * { isRefl := bc, exp := ec } →
      ({ isRefl := bb, exp := eb } : Dihedral 2) = { isRefl := bc, exp := ec } := by
  decide

theorem dihedral2_mul_cancel_left (a b c : Dihedral 2) (h : a * b = a * c) : b = c := by
  cases a; cases b; cases c; exact dihedral2_mul_cancel_left_aux _ _ _ _ _ _ h

/-- Any permutation of `Fin 2` is either the identity or the transposition. -/
private theorem perm_fin2_cases (π : Fin 2 → Fin 2) (hπ : IsPerm π) :
    (π ⟨0, by omega⟩ = ⟨0, by omega⟩ ∧ π ⟨1, by omega⟩ = ⟨1, by omega⟩) ∨
    (π ⟨0, by omega⟩ = ⟨1, by omega⟩ ∧ π ⟨1, by omega⟩ = ⟨0, by omega⟩) := by
  have hne : (π ⟨0, by omega⟩).val ≠ (π ⟨1, by omega⟩).val := by
    intro h
    have h01 := hπ.1 ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ext h)
    have hval := congrArg Fin.val h01
    simp at hval
  have h0 := (π ⟨0, by omega⟩).isLt
  have h1 := (π ⟨1, by omega⟩).isLt
  by_cases hz : (π ⟨0, by omega⟩).val = 0
  · left
    exact ⟨Fin.ext hz, Fin.ext (show (π ⟨1, by omega⟩).val = 1 by omega)⟩
  · right
    exact ⟨Fin.ext (show (π ⟨0, by omega⟩).val = 1 by omega), Fin.ext (show (π ⟨1, by omega⟩).val = 0 by omega)⟩

/-- No `D_2`-semi-magic square of side 2 exists. -/
theorem no_sms_two (A : Fin 2 → Fin 2 → Dihedral 2) (μ : Dihedral 2) :
    ¬ IsSMS 2 2 (by omega) A μ := by
  intro ⟨hBij, hRows, hCols⟩
  obtain ⟨π, hπ, hRow0⟩ := hRows ⟨0, by omega⟩
  obtain ⟨τ, hτ, hCol0⟩ := hCols ⟨0, by omega⟩
  have hR : A ⟨0, by omega⟩ ⟨0, by omega⟩ * A ⟨0, by omega⟩ ⟨1, by omega⟩ = μ := by
    have hL : (List.finRange 2).map (fun t => A ⟨0, by omega⟩ (π t)) =
        [A ⟨0, by omega⟩ (π ⟨0, by omega⟩), A ⟨0, by omega⟩ (π ⟨1, by omega⟩)] := rfl
    rw [hL, Dihedral.listProd_two] at hRow0
    rcases perm_fin2_cases π hπ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hRow0; exact hRow0
    · rw [h0, h1, dihedral2_mul_comm] at hRow0; exact hRow0
  have hC : A ⟨0, by omega⟩ ⟨0, by omega⟩ * A ⟨1, by omega⟩ ⟨0, by omega⟩ = μ := by
    have hL : (List.finRange 2).map (fun t => A (τ t) ⟨0, by omega⟩) =
        [A (τ ⟨0, by omega⟩) ⟨0, by omega⟩, A (τ ⟨1, by omega⟩) ⟨0, by omega⟩] := rfl
    rw [hL, Dihedral.listProd_two] at hCol0
    rcases perm_fin2_cases τ hτ with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1] at hCol0; exact hCol0
    · rw [h0, h1, dihedral2_mul_comm] at hCol0; exact hCol0
  have heq : A ⟨0, by omega⟩ ⟨1, by omega⟩ = A ⟨1, by omega⟩ ⟨0, by omega⟩ :=
    dihedral2_mul_cancel_left _ _ _ (hR.trans hC.symm)
  have hidx := hBij.1 ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ heq
  have hval := congrArg Fin.val hidx.1
  simp at hval

/-- Necessity theorem: if `1 ≤ n`, `2 * l = n * n`, and an `SMS_{D_l}(n)` exists,
    then `n` is even and `n ≥ 4`. -/
theorem sms_necessity {n l : Nat} (hn : 1 ≤ n) (hl_eq : 2 * l = n * n) (hl : 0 < l)
    (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l) (h : IsSMS n l hl A μ) :
    n % 2 = 0 ∧ 4 ≤ n := by
  have heven : n % 2 = 0 := by
    have hmul : (n * n) % 2 = 0 := by omega
    rw [Nat.mul_mod] at hmul
    have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h0 | h1
    · exact h0
    · rw [h1] at hmul; simp at hmul
  refine ⟨heven, ?_⟩
  by_cases h4 : 4 ≤ n
  · exact h4
  · have hn2 : n = 2 := by omega
    subst hn2
    have hl2 : l = 2 := by omega
    subst hl2
    exact False.elim (no_sms_two A μ h)

end DihedralMagic
