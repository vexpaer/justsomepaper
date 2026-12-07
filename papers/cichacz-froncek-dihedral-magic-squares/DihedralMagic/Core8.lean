/-
  DihedralMagic/Core8.lean
  Universal 8x8 LMS core over D_{2*half} for all half >= 16.
-/
import DihedralMagic.Group
import DihedralMagic.Blocks

namespace DihedralMagic
open Dihedral

private theorem rot_eq_one_of_mul_8 {half : Nat} (hh : 16 ≤ half) {e : Int} (k : Int)
    (h : e = k * ((2 * half : Nat) : Int)) :
    rot (by omega : 0 < 2 * half) e = one (by omega) := by
  rw [h, ← rot_zero, rot_eq_iff]
  simp [Int.mul_emod_left]

private def lookup_8 {α : Type} (e : Nat) : List (Nat × α) → α → α
  | [], d => d
  | (k, v) :: rest, d => if e = k then v else lookup_8 e rest d

private theorem lookup_8_hit {α : Type} {e k : Nat} {v d : α} {rest : List (Nat × α)}
    (h : e = k) : lookup_8 e ((k, v) :: rest) d = v := by simp [lookup_8, h]

private theorem lookup_8_miss {α : Type} {e k : Nat} {v d : α} {rest : List (Nat × α)}
    (h : e ≠ k) : lookup_8 e ((k, v) :: rest) d = lookup_8 e rest d := by simp [lookup_8, h]

/-- Universal 8x8 core over `D_{2*half}` for all `half ≥ 16`. -/
def core8 (half : Nat) (hh : 16 ≤ half) (i j : Fin 8) : Dihedral (2 * half) :=
  match i.val, j.val with
  | 0, 0 => rot (by omega : 0 < 2 * half) (-5 : Int)
  | 0, 1 => rot (by omega : 0 < 2 * half) (-14 : Int)
  | 0, 2 => rot (by omega : 0 < 2 * half) (10 : Int)
  | 0, 3 => rot (by omega : 0 < 2 * half) (5 : Int)
  | 0, 4 => refl (by omega : 0 < 2 * half) (10 : Int)
  | 0, 5 => refl (by omega : 0 < 2 * half) ((half : Int) + 6)
  | 0, 6 => refl (by omega : 0 < 2 * half) ((half : Int) + 2)
  | 0, 7 => refl (by omega : 0 < 2 * half) (2 : Int)
  | 1, 0 => rot (by omega : 0 < 2 * half) (8 : Int)
  | 1, 1 => rot (by omega : 0 < 2 * half) (-6 : Int)
  | 1, 2 => rot (by omega : 0 < 2 * half) (0 : Int)
  | 1, 3 => rot (by omega : 0 < 2 * half) (-8 : Int)
  | 1, 4 => refl (by omega : 0 < 2 * half) ((half : Int) + 1)
  | 1, 5 => refl (by omega : 0 < 2 * half) ((half : Int) - 1)
  | 1, 6 => refl (by omega : 0 < 2 * half) (9 : Int)
  | 1, 7 => refl (by omega : 0 < 2 * half) (5 : Int)
  | 2, 0 => refl (by omega : 0 < 2 * half) ((half : Int) + 7)
  | 2, 1 => refl (by omega : 0 < 2 * half) (half : Int)
  | 2, 2 => rot (by omega : 0 < 2 * half) (4 : Int)
  | 2, 3 => rot (by omega : 0 < 2 * half) (1 : Int)
  | 2, 4 => rot (by omega : 0 < 2 * half) (6 : Int)
  | 2, 5 => rot (by omega : 0 < 2 * half) (-1 : Int)
  | 2, 6 => refl (by omega : 0 < 2 * half) ((half : Int) - 4)
  | 2, 7 => refl (by omega : 0 < 2 * half) ((half : Int) + 13)
  | 3, 0 => refl (by omega : 0 < 2 * half) ((half : Int) + 9)
  | 3, 1 => refl (by omega : 0 < 2 * half) ((half : Int) + 12)
  | 3, 2 => rot (by omega : 0 < 2 * half) (-11 : Int)
  | 3, 3 => rot (by omega : 0 < 2 * half) (15 : Int)
  | 3, 4 => rot (by omega : 0 < 2 * half) (-4 : Int)
  | 3, 5 => rot (by omega : 0 < 2 * half) (half : Int)
  | 3, 6 => refl (by omega : 0 < 2 * half) (7 : Int)
  | 3, 7 => refl (by omega : 0 < 2 * half) ((half : Int) + 4)
  | 4, 0 => refl (by omega : 0 < 2 * half) ((half : Int) + 3)
  | 4, 1 => refl (by omega : 0 < 2 * half) (4 : Int)
  | 4, 2 => refl (by omega : 0 < 2 * half) (11 : Int)
  | 4, 3 => refl (by omega : 0 < 2 * half) ((half : Int) + 11)
  | 4, 4 => rot (by omega : 0 < 2 * half) (14 : Int)
  | 4, 5 => rot (by omega : 0 < 2 * half) (12 : Int)
  | 4, 6 => rot (by omega : 0 < 2 * half) (-13 : Int)
  | 4, 7 => rot (by omega : 0 < 2 * half) (-12 : Int)
  | 5, 0 => refl (by omega : 0 < 2 * half) ((half : Int) - 2)
  | 5, 1 => refl (by omega : 0 < 2 * half) (1 : Int)
  | 5, 2 => refl (by omega : 0 < 2 * half) ((half : Int) + 14)
  | 5, 3 => refl (by omega : 0 < 2 * half) (6 : Int)
  | 5, 4 => rot (by omega : 0 < 2 * half) (-10 : Int)
  | 5, 5 => rot (by omega : 0 < 2 * half) (-15 : Int)
  | 5, 6 => rot (by omega : 0 < 2 * half) (11 : Int)
  | 5, 7 => rot (by omega : 0 < 2 * half) (9 : Int)
  | 6, 0 => rot (by omega : 0 < 2 * half) (3 : Int)
  | 6, 1 => rot (by omega : 0 < 2 * half) (-2 : Int)
  | 6, 2 => refl (by omega : 0 < 2 * half) (3 : Int)
  | 6, 3 => refl (by omega : 0 < 2 * half) ((half : Int) + 8)
  | 6, 4 => refl (by omega : 0 < 2 * half) ((half : Int) + 5)
  | 6, 5 => refl (by omega : 0 < 2 * half) (-1 : Int)
  | 6, 6 => rot (by omega : 0 < 2 * half) (-9 : Int)
  | 6, 7 => rot (by omega : 0 < 2 * half) (7 : Int)
  | 7, 0 => rot (by omega : 0 < 2 * half) (-3 : Int)
  | 7, 1 => rot (by omega : 0 < 2 * half) (13 : Int)
  | 7, 2 => refl (by omega : 0 < 2 * half) ((half : Int) - 3)
  | 7, 3 => refl (by omega : 0 < 2 * half) (0 : Int)
  | 7, 4 => refl (by omega : 0 < 2 * half) (8 : Int)
  | 7, 5 => refl (by omega : 0 < 2 * half) ((half : Int) + 10)
  | 7, 6 => rot (by omega : 0 < 2 * half) (-7 : Int)
  | 7, 7 => rot (by omega : 0 < 2 * half) (2 : Int)
  | _, _ => one (by omega)

theorem core8_rows (half : Nat) (hh : 16 ≤ half) (i : Fin 8) :
    listProd (by omega : 0 < 2 * half) (rowList (core8 half hh) i) = one (by omega) := by
  rcases i with ⟨iv, hiv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨0, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨1, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨2, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨3, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨4, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨5, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (1 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨6, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)

theorem core8_cols (half : Nat) (hh : 16 ≤ half) (j : Fin 8) :
    listProd (by omega : 0 < 2 * half) (colListBT (core8 half hh) j) = one (by omega) := by
  rcases j with ⟨jv, hjv⟩
  rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨0, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨1, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨2, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (1 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨3, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (-1 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨4, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (1 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨6, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (-1 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨7, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨7, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨7, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨7, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨7, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨7, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨7, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨7, by omega⟩] = one hl
    simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)

theorem core8_mainDiag (half : Nat) (hh : 16 ≤ half) :
    listProd (by omega : 0 < 2 * half) (mainDiagList (core8 half hh)) = one (by omega) := by
  have hl : 0 < 2 * half := by omega
  change listProd hl [core8 half hh ⟨0, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨7, by omega⟩ ⟨7, by omega⟩] = one hl
  simp only [core8, listProd_cons, listProd_nil, mul_one, rot_mul_rot]
  exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)

theorem core8_antiDiag (half : Nat) (hh : 16 ≤ half) :
    listProd (by omega : 0 < 2 * half) (antiDiagList (core8 half hh)) = one (by omega) := by
  have hl : 0 < 2 * half := by omega
  change listProd hl [core8 half hh ⟨7, by omega⟩ ⟨0, by omega⟩, core8 half hh ⟨6, by omega⟩ ⟨1, by omega⟩, core8 half hh ⟨5, by omega⟩ ⟨2, by omega⟩, core8 half hh ⟨4, by omega⟩ ⟨3, by omega⟩, core8 half hh ⟨3, by omega⟩ ⟨4, by omega⟩, core8 half hh ⟨2, by omega⟩ ⟨5, by omega⟩, core8 half hh ⟨1, by omega⟩ ⟨6, by omega⟩, core8 half hh ⟨0, by omega⟩ ⟨7, by omega⟩] = one hl
  simp only [core8, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
  exact rot_eq_one_of_mul_8 hh (0 : Int) (by omega)

/-- Membership predicate for the 64 elements covered by `core8`. -/
def inCore8 (half : Nat) (g : Dihedral (2 * half)) : Prop :=
  match g.isRefl with
  | false => g.exp.val ≤ 15 ∨ g.exp.val = half ∨ 2 * half - 15 ≤ g.exp.val
  | true  => g.exp.val ≤ 11 ∨ g.exp.val = 2 * half - 1 ∨
             (half - 4 ≤ g.exp.val ∧ g.exp.val ≤ half + 14)

private def invCore8RotTable (half : Nat) : List (Nat × (Fin 8 × Fin 8)) := [
  (2 * half - 5, (⟨0, by omega⟩, ⟨0, by omega⟩)),
  (2 * half - 14, (⟨0, by omega⟩, ⟨1, by omega⟩)),
  (10, (⟨0, by omega⟩, ⟨2, by omega⟩)),
  (5, (⟨0, by omega⟩, ⟨3, by omega⟩)),
  (8, (⟨1, by omega⟩, ⟨0, by omega⟩)),
  (2 * half - 6, (⟨1, by omega⟩, ⟨1, by omega⟩)),
  (0, (⟨1, by omega⟩, ⟨2, by omega⟩)),
  (2 * half - 8, (⟨1, by omega⟩, ⟨3, by omega⟩)),
  (4, (⟨2, by omega⟩, ⟨2, by omega⟩)),
  (1, (⟨2, by omega⟩, ⟨3, by omega⟩)),
  (6, (⟨2, by omega⟩, ⟨4, by omega⟩)),
  (2 * half - 1, (⟨2, by omega⟩, ⟨5, by omega⟩)),
  (2 * half - 11, (⟨3, by omega⟩, ⟨2, by omega⟩)),
  (15, (⟨3, by omega⟩, ⟨3, by omega⟩)),
  (2 * half - 4, (⟨3, by omega⟩, ⟨4, by omega⟩)),
  (half, (⟨3, by omega⟩, ⟨5, by omega⟩)),
  (14, (⟨4, by omega⟩, ⟨4, by omega⟩)),
  (12, (⟨4, by omega⟩, ⟨5, by omega⟩)),
  (2 * half - 13, (⟨4, by omega⟩, ⟨6, by omega⟩)),
  (2 * half - 12, (⟨4, by omega⟩, ⟨7, by omega⟩)),
  (2 * half - 10, (⟨5, by omega⟩, ⟨4, by omega⟩)),
  (2 * half - 15, (⟨5, by omega⟩, ⟨5, by omega⟩)),
  (11, (⟨5, by omega⟩, ⟨6, by omega⟩)),
  (9, (⟨5, by omega⟩, ⟨7, by omega⟩)),
  (3, (⟨6, by omega⟩, ⟨0, by omega⟩)),
  (2 * half - 2, (⟨6, by omega⟩, ⟨1, by omega⟩)),
  (2 * half - 9, (⟨6, by omega⟩, ⟨6, by omega⟩)),
  (7, (⟨6, by omega⟩, ⟨7, by omega⟩)),
  (2 * half - 3, (⟨7, by omega⟩, ⟨0, by omega⟩)),
  (13, (⟨7, by omega⟩, ⟨1, by omega⟩)),
  (2 * half - 7, (⟨7, by omega⟩, ⟨6, by omega⟩)),
  (2, (⟨7, by omega⟩, ⟨7, by omega⟩)),
]

private def invCore8ReflTable (half : Nat) : List (Nat × (Fin 8 × Fin 8)) := [
  (10, (⟨0, by omega⟩, ⟨4, by omega⟩)),
  (half + 6, (⟨0, by omega⟩, ⟨5, by omega⟩)),
  (half + 2, (⟨0, by omega⟩, ⟨6, by omega⟩)),
  (2, (⟨0, by omega⟩, ⟨7, by omega⟩)),
  (half + 1, (⟨1, by omega⟩, ⟨4, by omega⟩)),
  (half - 1, (⟨1, by omega⟩, ⟨5, by omega⟩)),
  (9, (⟨1, by omega⟩, ⟨6, by omega⟩)),
  (5, (⟨1, by omega⟩, ⟨7, by omega⟩)),
  (half + 7, (⟨2, by omega⟩, ⟨0, by omega⟩)),
  (half, (⟨2, by omega⟩, ⟨1, by omega⟩)),
  (half - 4, (⟨2, by omega⟩, ⟨6, by omega⟩)),
  (half + 13, (⟨2, by omega⟩, ⟨7, by omega⟩)),
  (half + 9, (⟨3, by omega⟩, ⟨0, by omega⟩)),
  (half + 12, (⟨3, by omega⟩, ⟨1, by omega⟩)),
  (7, (⟨3, by omega⟩, ⟨6, by omega⟩)),
  (half + 4, (⟨3, by omega⟩, ⟨7, by omega⟩)),
  (half + 3, (⟨4, by omega⟩, ⟨0, by omega⟩)),
  (4, (⟨4, by omega⟩, ⟨1, by omega⟩)),
  (11, (⟨4, by omega⟩, ⟨2, by omega⟩)),
  (half + 11, (⟨4, by omega⟩, ⟨3, by omega⟩)),
  (half - 2, (⟨5, by omega⟩, ⟨0, by omega⟩)),
  (1, (⟨5, by omega⟩, ⟨1, by omega⟩)),
  (half + 14, (⟨5, by omega⟩, ⟨2, by omega⟩)),
  (6, (⟨5, by omega⟩, ⟨3, by omega⟩)),
  (3, (⟨6, by omega⟩, ⟨2, by omega⟩)),
  (half + 8, (⟨6, by omega⟩, ⟨3, by omega⟩)),
  (half + 5, (⟨6, by omega⟩, ⟨4, by omega⟩)),
  (2 * half - 1, (⟨6, by omega⟩, ⟨5, by omega⟩)),
  (half - 3, (⟨7, by omega⟩, ⟨2, by omega⟩)),
  (0, (⟨7, by omega⟩, ⟨3, by omega⟩)),
  (8, (⟨7, by omega⟩, ⟨4, by omega⟩)),
  (half + 10, (⟨7, by omega⟩, ⟨5, by omega⟩)),
]

/-- Explicit inverse lookup for `core8`. -/
def invCore8 (half : Nat) (g : Dihedral (2 * half)) : Fin 8 × Fin 8 :=
  match g.isRefl with
  | false => lookup_8 g.exp.val (invCore8RotTable half) (⟨0, by omega⟩, ⟨0, by omega⟩)
  | true  => lookup_8 g.exp.val (invCore8ReflTable half) (⟨0, by omega⟩, ⟨0, by omega⟩)

private theorem emod_pos_8 {half : Nat} (v : Nat) (hv : v < 2 * half) :
    ((v : Int) % ((2 * half : Nat) : Int)).toNat = v := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem emod_neg_8 {half : Nat} (v : Nat) (hv0 : 0 < v) (hv : v < 2 * half) :
    ((-(v : Int)) % ((2 * half : Nat) : Int)).toNat = 2 * half - v := by
  have h1 : (-(v : Int)) = ((2 * half - v : Nat) : Int) + ((2 * half : Nat) : Int) * (-1) := by omega
  rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem emod_half_add_8 {half : Nat} (v : Nat) (hv : v < half) :
    ((((half : Int) + (v : Int)) % ((2 * half : Nat) : Int))).toNat = half + v := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem emod_half_sub_8 {half : Nat} (v : Nat) (hv : v < half) :
    ((((half : Int) - (v : Int)) % ((2 * half : Nat) : Int))).toNat = half - v := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem core8_mem (half : Nat) (hh : 16 ≤ half) (i j : Fin 8) :
    inCore8 half (core8 half hh i j) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - 5 := emod_neg_8 5 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 14 := emod_neg_8 14 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨2, by omega⟩).exp.val = 10 := emod_pos_8 10 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨3, by omega⟩).exp.val = 5 := emod_pos_8 5 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨4, by omega⟩).exp.val = 10 := emod_pos_8 10 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨5, by omega⟩).exp.val = half + 6 := emod_half_add_8 6 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨6, by omega⟩).exp.val = half + 2 := emod_half_add_8 2 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨7, by omega⟩).exp.val = 2 := emod_pos_8 2 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = 8 := emod_pos_8 8 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 6 := emod_neg_8 6 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨2, by omega⟩).exp.val = 0 := emod_pos_8 0 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨3, by omega⟩).exp.val = 2 * half - 8 := emod_neg_8 8 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨4, by omega⟩).exp.val = half + 1 := emod_half_add_8 1 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨5, by omega⟩).exp.val = half - 1 := emod_half_sub_8 1 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨6, by omega⟩).exp.val = 9 := emod_pos_8 9 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨7, by omega⟩).exp.val = 5 := emod_pos_8 5 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨0, by omega⟩).exp.val = half + 7 := emod_half_add_8 7 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨1, by omega⟩).exp.val = half := emod_pos_8 half (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨2, by omega⟩).exp.val = 4 := emod_pos_8 4 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨3, by omega⟩).exp.val = 1 := emod_pos_8 1 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨4, by omega⟩).exp.val = 6 := emod_pos_8 6 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨5, by omega⟩).exp.val = 2 * half - 1 := emod_neg_8 1 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨6, by omega⟩).exp.val = half - 4 := emod_half_sub_8 4 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨7, by omega⟩).exp.val = half + 13 := emod_half_add_8 13 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨0, by omega⟩).exp.val = half + 9 := emod_half_add_8 9 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨1, by omega⟩).exp.val = half + 12 := emod_half_add_8 12 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 11 := emod_neg_8 11 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨3, by omega⟩).exp.val = 15 := emod_pos_8 15 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨4, by omega⟩).exp.val = 2 * half - 4 := emod_neg_8 4 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨5, by omega⟩).exp.val = half := emod_pos_8 half (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨6, by omega⟩).exp.val = 7 := emod_pos_8 7 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨7, by omega⟩).exp.val = half + 4 := emod_half_add_8 4 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨0, by omega⟩).exp.val = half + 3 := emod_half_add_8 3 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨1, by omega⟩).exp.val = 4 := emod_pos_8 4 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨2, by omega⟩).exp.val = 11 := emod_pos_8 11 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨3, by omega⟩).exp.val = half + 11 := emod_half_add_8 11 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨4, by omega⟩).exp.val = 14 := emod_pos_8 14 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨5, by omega⟩).exp.val = 12 := emod_pos_8 12 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨6, by omega⟩).exp.val = 2 * half - 13 := emod_neg_8 13 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨7, by omega⟩).exp.val = 2 * half - 12 := emod_neg_8 12 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨0, by omega⟩).exp.val = half - 2 := emod_half_sub_8 2 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨1, by omega⟩).exp.val = 1 := emod_pos_8 1 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨2, by omega⟩).exp.val = half + 14 := emod_half_add_8 14 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨3, by omega⟩).exp.val = 6 := emod_pos_8 6 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨4, by omega⟩).exp.val = 2 * half - 10 := emod_neg_8 10 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨5, by omega⟩).exp.val = 2 * half - 15 := emod_neg_8 15 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨6, by omega⟩).exp.val = 11 := emod_pos_8 11 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨7, by omega⟩).exp.val = 9 := emod_pos_8 9 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨0, by omega⟩).exp.val = 3 := emod_pos_8 3 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 2 := emod_neg_8 2 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨2, by omega⟩).exp.val = 3 := emod_pos_8 3 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨3, by omega⟩).exp.val = half + 8 := emod_half_add_8 8 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨4, by omega⟩).exp.val = half + 5 := emod_half_add_8 5 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨5, by omega⟩).exp.val = 2 * half - 1 := emod_neg_8 1 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨6, by omega⟩).exp.val = 2 * half - 9 := emod_neg_8 9 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨7, by omega⟩).exp.val = 7 := emod_pos_8 7 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - 3 := emod_neg_8 3 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨1, by omega⟩).exp.val = 13 := emod_pos_8 13 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨2, by omega⟩).exp.val = half - 3 := emod_half_sub_8 3 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨3, by omega⟩).exp.val = 0 := emod_pos_8 0 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨4, by omega⟩).exp.val = 8 := emod_pos_8 8 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨5, by omega⟩).exp.val = half + 10 := emod_half_add_8 10 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨6, by omega⟩).exp.val = 2 * half - 7 := emod_neg_8 7 (by omega) (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨7, by omega⟩).exp.val = 2 := emod_pos_8 2 (by omega)
    show (core8 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega

theorem core8_left_inv (half : Nat) (hh : 16 ≤ half) (i j : Fin 8) :
    invCore8 half (core8 half hh i j) = (i, j) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5 ∨ iv = 6 ∨ iv = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5 ∨ jv = 6 ∨ jv = 7) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - 5 := emod_neg_8 5 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_hit rfl]
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 14 := emod_neg_8 14 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨2, by omega⟩).exp.val = 10 := emod_pos_8 10 (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨3, by omega⟩).exp.val = 5 := emod_pos_8 5 (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨4, by omega⟩).exp.val = 10 := emod_pos_8 10 (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_hit rfl]
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨5, by omega⟩).exp.val = half + 6 := emod_half_add_8 6 (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨6, by omega⟩).exp.val = half + 2 := emod_half_add_8 2 (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨0, by omega⟩ ⟨7, by omega⟩).exp.val = 2 := emod_pos_8 2 (by omega)
    change lookup_8 (core8 half hh ⟨0, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = 8 := emod_pos_8 8 (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 6 := emod_neg_8 6 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨2, by omega⟩).exp.val = 0 := emod_pos_8 0 (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨3, by omega⟩).exp.val = 2 * half - 8 := emod_neg_8 8 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨4, by omega⟩).exp.val = half + 1 := emod_half_add_8 1 (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨5, by omega⟩).exp.val = half - 1 := emod_half_sub_8 1 (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨6, by omega⟩).exp.val = 9 := emod_pos_8 9 (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨1, by omega⟩ ⟨7, by omega⟩).exp.val = 5 := emod_pos_8 5 (by omega)
    change lookup_8 (core8 half hh ⟨1, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨0, by omega⟩).exp.val = half + 7 := emod_half_add_8 7 (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨1, by omega⟩).exp.val = half := emod_pos_8 half (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨2, by omega⟩).exp.val = 4 := emod_pos_8 4 (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨3, by omega⟩).exp.val = 1 := emod_pos_8 1 (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨4, by omega⟩).exp.val = 6 := emod_pos_8 6 (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨5, by omega⟩).exp.val = 2 * half - 1 := emod_neg_8 1 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨6, by omega⟩).exp.val = half - 4 := emod_half_sub_8 4 (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨2, by omega⟩ ⟨7, by omega⟩).exp.val = half + 13 := emod_half_add_8 13 (by omega)
    change lookup_8 (core8 half hh ⟨2, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨0, by omega⟩).exp.val = half + 9 := emod_half_add_8 9 (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨1, by omega⟩).exp.val = half + 12 := emod_half_add_8 12 (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 11 := emod_neg_8 11 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨3, by omega⟩).exp.val = 15 := emod_pos_8 15 (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨4, by omega⟩).exp.val = 2 * half - 4 := emod_neg_8 4 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨5, by omega⟩).exp.val = half := emod_pos_8 half (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨6, by omega⟩).exp.val = 7 := emod_pos_8 7 (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨3, by omega⟩ ⟨7, by omega⟩).exp.val = half + 4 := emod_half_add_8 4 (by omega)
    change lookup_8 (core8 half hh ⟨3, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨0, by omega⟩).exp.val = half + 3 := emod_half_add_8 3 (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨1, by omega⟩).exp.val = 4 := emod_pos_8 4 (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨2, by omega⟩).exp.val = 11 := emod_pos_8 11 (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨3, by omega⟩).exp.val = half + 11 := emod_half_add_8 11 (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨4, by omega⟩).exp.val = 14 := emod_pos_8 14 (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨5, by omega⟩).exp.val = 12 := emod_pos_8 12 (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨6, by omega⟩).exp.val = 2 * half - 13 := emod_neg_8 13 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨4, by omega⟩ ⟨7, by omega⟩).exp.val = 2 * half - 12 := emod_neg_8 12 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨4, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨0, by omega⟩).exp.val = half - 2 := emod_half_sub_8 2 (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨1, by omega⟩).exp.val = 1 := emod_pos_8 1 (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨2, by omega⟩).exp.val = half + 14 := emod_half_add_8 14 (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨3, by omega⟩).exp.val = 6 := emod_pos_8 6 (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨4, by omega⟩).exp.val = 2 * half - 10 := emod_neg_8 10 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨5, by omega⟩).exp.val = 2 * half - 15 := emod_neg_8 15 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨6, by omega⟩).exp.val = 11 := emod_pos_8 11 (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨5, by omega⟩ ⟨7, by omega⟩).exp.val = 9 := emod_pos_8 9 (by omega)
    change lookup_8 (core8 half hh ⟨5, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨0, by omega⟩).exp.val = 3 := emod_pos_8 3 (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 2 := emod_neg_8 2 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨2, by omega⟩).exp.val = 3 := emod_pos_8 3 (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨3, by omega⟩).exp.val = half + 8 := emod_half_add_8 8 (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨4, by omega⟩).exp.val = half + 5 := emod_half_add_8 5 (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨5, by omega⟩).exp.val = 2 * half - 1 := emod_neg_8 1 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨6, by omega⟩).exp.val = 2 * half - 9 := emod_neg_8 9 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨6, by omega⟩ ⟨7, by omega⟩).exp.val = 7 := emod_pos_8 7 (by omega)
    change lookup_8 (core8 half hh ⟨6, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - 3 := emod_neg_8 3 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨0, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨1, by omega⟩).exp.val = 13 := emod_pos_8 13 (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨1, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨2, by omega⟩).exp.val = half - 3 := emod_half_sub_8 3 (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨2, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨3, by omega⟩).exp.val = 0 := emod_pos_8 0 (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨3, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨4, by omega⟩).exp.val = 8 := emod_pos_8 8 (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨4, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨5, by omega⟩).exp.val = half + 10 := emod_half_add_8 10 (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨5, by omega⟩).exp.val (invCore8ReflTable half) _ = _
    rw [he]; unfold invCore8ReflTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨6, by omega⟩).exp.val = 2 * half - 7 := emod_neg_8 7 (by omega) (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨6, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]
  · have he : (core8 half hh ⟨7, by omega⟩ ⟨7, by omega⟩).exp.val = 2 := emod_pos_8 2 (by omega)
    change lookup_8 (core8 half hh ⟨7, by omega⟩ ⟨7, by omega⟩).exp.val (invCore8RotTable half) _ = _
    rw [he]; unfold invCore8RotTable
    rw [lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_miss (by omega), lookup_8_hit rfl]

theorem core8_inj (half : Nat) (hh : 16 ≤ half) (i1 j1 i2 j2 : Fin 8)
    (heq : core8 half hh i1 j1 = core8 half hh i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have h := congrArg (invCore8 half) heq
  rw [core8_left_inv, core8_left_inv] at h
  exact Prod.mk.inj h

theorem core8_surj (half : Nat) (hh : 16 ≤ half) (g : Dihedral (2 * half))
    (hg : inCore8 half g) : ∃ i j, core8 half hh i j = g := by
  cases g with | mk bg eg =>
  rcases eg with ⟨ev, hev⟩
  simp only [inCore8] at hg
  cases bg
  · have hcases : ev = 2 * half - 5 ∨ ev = 2 * half - 14 ∨ ev = 10 ∨ ev = 5 ∨ ev = 8 ∨ ev = 2 * half - 6 ∨ ev = 0 ∨ ev = 2 * half - 8 ∨ ev = 4 ∨ ev = 1 ∨ ev = 6 ∨ ev = 2 * half - 1 ∨ ev = 2 * half - 11 ∨ ev = 15 ∨ ev = 2 * half - 4 ∨ ev = half ∨ ev = 14 ∨ ev = 12 ∨ ev = 2 * half - 13 ∨ ev = 2 * half - 12 ∨ ev = 2 * half - 10 ∨ ev = 2 * half - 15 ∨ ev = 11 ∨ ev = 9 ∨ ev = 3 ∨ ev = 2 * half - 2 ∨ ev = 2 * half - 9 ∨ ev = 7 ∨ ev = 2 * half - 3 ∨ ev = 13 ∨ ev = 2 * half - 7 ∨ ev = 2 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31
    · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 5 (by omega) (by omega)).trans h0.symm
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 14 (by omega) (by omega)).trans h1.symm
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 10 (by omega)).trans h2.symm
    · refine ⟨⟨0, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 5 (by omega)).trans h3.symm
    · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 8 (by omega)).trans h4.symm
    · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 6 (by omega) (by omega)).trans h5.symm
    · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 0 (by omega)).trans h6.symm
    · refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 8 (by omega) (by omega)).trans h7.symm
    · refine ⟨⟨2, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 4 (by omega)).trans h8.symm
    · refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 1 (by omega)).trans h9.symm
    · refine ⟨⟨2, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 6 (by omega)).trans h10.symm
    · refine ⟨⟨2, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 1 (by omega) (by omega)).trans h11.symm
    · refine ⟨⟨3, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 11 (by omega) (by omega)).trans h12.symm
    · refine ⟨⟨3, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 15 (by omega)).trans h13.symm
    · refine ⟨⟨3, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 4 (by omega) (by omega)).trans h14.symm
    · refine ⟨⟨3, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 half (by omega)).trans h15.symm
    · refine ⟨⟨4, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 14 (by omega)).trans h16.symm
    · refine ⟨⟨4, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 12 (by omega)).trans h17.symm
    · refine ⟨⟨4, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 13 (by omega) (by omega)).trans h18.symm
    · refine ⟨⟨4, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 12 (by omega) (by omega)).trans h19.symm
    · refine ⟨⟨5, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 10 (by omega) (by omega)).trans h20.symm
    · refine ⟨⟨5, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 15 (by omega) (by omega)).trans h21.symm
    · refine ⟨⟨5, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 11 (by omega)).trans h22.symm
    · refine ⟨⟨5, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 9 (by omega)).trans h23.symm
    · refine ⟨⟨6, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 3 (by omega)).trans h24.symm
    · refine ⟨⟨6, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 2 (by omega) (by omega)).trans h25.symm
    · refine ⟨⟨6, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 9 (by omega) (by omega)).trans h26.symm
    · refine ⟨⟨6, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 7 (by omega)).trans h27.symm
    · refine ⟨⟨7, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 3 (by omega) (by omega)).trans h28.symm
    · refine ⟨⟨7, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 13 (by omega)).trans h29.symm
    · refine ⟨⟨7, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 7 (by omega) (by omega)).trans h30.symm
    · refine ⟨⟨7, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 2 (by omega)).trans h31.symm
  · have hcases : ev = 10 ∨ ev = half + 6 ∨ ev = half + 2 ∨ ev = 2 ∨ ev = half + 1 ∨ ev = half - 1 ∨ ev = 9 ∨ ev = 5 ∨ ev = half + 7 ∨ ev = half ∨ ev = half - 4 ∨ ev = half + 13 ∨ ev = half + 9 ∨ ev = half + 12 ∨ ev = 7 ∨ ev = half + 4 ∨ ev = half + 3 ∨ ev = 4 ∨ ev = 11 ∨ ev = half + 11 ∨ ev = half - 2 ∨ ev = 1 ∨ ev = half + 14 ∨ ev = 6 ∨ ev = 3 ∨ ev = half + 8 ∨ ev = half + 5 ∨ ev = 2 * half - 1 ∨ ev = half - 3 ∨ ev = 0 ∨ ev = 8 ∨ ev = half + 10 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31
    · refine ⟨⟨0, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 10 (by omega)).trans h0.symm
    · refine ⟨⟨0, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 6 (by omega)).trans h1.symm
    · refine ⟨⟨0, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 2 (by omega)).trans h2.symm
    · refine ⟨⟨0, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 2 (by omega)).trans h3.symm
    · refine ⟨⟨1, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 1 (by omega)).trans h4.symm
    · refine ⟨⟨1, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_sub_8 1 (by omega)).trans h5.symm
    · refine ⟨⟨1, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 9 (by omega)).trans h6.symm
    · refine ⟨⟨1, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 5 (by omega)).trans h7.symm
    · refine ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 7 (by omega)).trans h8.symm
    · refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 half (by omega)).trans h9.symm
    · refine ⟨⟨2, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_sub_8 4 (by omega)).trans h10.symm
    · refine ⟨⟨2, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 13 (by omega)).trans h11.symm
    · refine ⟨⟨3, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 9 (by omega)).trans h12.symm
    · refine ⟨⟨3, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 12 (by omega)).trans h13.symm
    · refine ⟨⟨3, by omega⟩, ⟨6, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 7 (by omega)).trans h14.symm
    · refine ⟨⟨3, by omega⟩, ⟨7, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 4 (by omega)).trans h15.symm
    · refine ⟨⟨4, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 3 (by omega)).trans h16.symm
    · refine ⟨⟨4, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 4 (by omega)).trans h17.symm
    · refine ⟨⟨4, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 11 (by omega)).trans h18.symm
    · refine ⟨⟨4, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 11 (by omega)).trans h19.symm
    · refine ⟨⟨5, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_sub_8 2 (by omega)).trans h20.symm
    · refine ⟨⟨5, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 1 (by omega)).trans h21.symm
    · refine ⟨⟨5, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 14 (by omega)).trans h22.symm
    · refine ⟨⟨5, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 6 (by omega)).trans h23.symm
    · refine ⟨⟨6, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 3 (by omega)).trans h24.symm
    · refine ⟨⟨6, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 8 (by omega)).trans h25.symm
    · refine ⟨⟨6, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 5 (by omega)).trans h26.symm
    · refine ⟨⟨6, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_8 1 (by omega) (by omega)).trans h27.symm
    · refine ⟨⟨7, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_sub_8 3 (by omega)).trans h28.symm
    · refine ⟨⟨7, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 0 (by omega)).trans h29.symm
    · refine ⟨⟨7, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_8 8 (by omega)).trans h30.symm
    · refine ⟨⟨7, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_8 10 (by omega)).trans h31.symm

end DihedralMagic
