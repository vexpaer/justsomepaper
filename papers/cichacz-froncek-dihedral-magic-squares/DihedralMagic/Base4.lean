/-
  DihedralMagic/Base4.lean
  Explicit linearly D_8-magic square LMS_{D_8}(4) with magic constant r^0.
  Upgrades Cichacz (Utilitas Mathematica 129, 2026, Theorem 2.9), which gave
  only a non-linear MS_{D_8}(4), to a full linearly magic square LMS_{D_8}(4).
-/
import DihedralMagic.Group

namespace DihedralMagic

private def base4Entry (i j : Nat) : Bool × Nat :=
  match i, j with
  | 0, 0 => (false, 0) | 0, 1 => (true,  0) | 0, 2 => (false, 1) | 0, 3 => (true,  7)
  | 1, 0 => (true,  5) | 1, 1 => (false, 3) | 1, 2 => (true,  4) | 1, 3 => (false, 2)
  | 2, 0 => (false, 4) | 2, 1 => (true,  6) | 2, 2 => (false, 7) | 2, 3 => (true,  3)
  | 3, 0 => (true,  1) | 3, 1 => (false, 5) | 3, 2 => (true,  2) | 3, 3 => (false, 6)
  | _, _ => (false, 0)

/-- The explicit 4 × 4 array over `D_8`. -/
def base4 (i j : Fin 4) : Dihedral 8 :=
  let p := base4Entry i.val j.val
  ⟨p.1, ⟨p.2 % 8, Nat.mod_lt _ (by omega)⟩⟩

private theorem base4_inj :
    ∀ (i1 j1 i2 j2 : Fin 4), base4 i1 j1 = base4 i2 j2 → i1 = i2 ∧ j1 = j2 := by
  decide

private theorem base4_surj :
    ∀ (b : Bool) (e : Fin 8), ∃ (i j : Fin 4), base4 i j = ⟨b, e⟩ := by
  decide

private theorem base4_rows :
    ∀ (i : Fin 4), Dihedral.listProd (by omega) (rowList base4 i) = Dihedral.one (by omega) := by
  decide

private theorem base4_cols :
    ∀ (j : Fin 4), Dihedral.listProd (by omega) (colListBT base4 j) = Dihedral.one (by omega) := by
  decide

private theorem base4_mainDiag :
    Dihedral.listProd (by omega) (mainDiagList base4) = Dihedral.one (by omega) := by
  decide

private theorem base4_antiDiag :
    Dihedral.listProd (by omega) (antiDiagList base4) = Dihedral.one (by omega) := by
  decide

/-- Complete certificate for `LMS_{D_8}(4)` with magic constant `r^0`. -/
theorem isLMS_base4 : IsLMS 4 8 (by omega) base4 (Dihedral.one (by omega)) := by
  refine ⟨⟨⟨base4_inj, fun g => base4_surj g.isRefl g.exp⟩, base4_rows, base4_cols⟩,
    base4_mainDiag, base4_antiDiag⟩

end DihedralMagic
