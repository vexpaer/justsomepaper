/-
  DihedralMagic/Core6.lean
  Universal 6x6 LMS core over D_{2*half} for all half >= 9.
-/
import DihedralMagic.Group
import DihedralMagic.Blocks

namespace DihedralMagic
open Dihedral

private theorem rot_eq_one_of_mul_6 {half : Nat} (hh : 9 ≤ half) {e : Int} (k : Int)
    (h : e = k * ((2 * half : Nat) : Int)) :
    rot (by omega : 0 < 2 * half) e = one (by omega) := by
  rw [h, ← rot_zero, rot_eq_iff]
  simp [Int.mul_emod_left]

private def lookup_6 {α : Type} (e : Nat) : List (Nat × α) → α → α
  | [], d => d
  | (k, v) :: rest, d => if e = k then v else lookup_6 e rest d

private theorem lookup_6_hit {α : Type} {e k : Nat} {v d : α} {rest : List (Nat × α)}
    (h : e = k) : lookup_6 e ((k, v) :: rest) d = v := by simp [lookup_6, h]

private theorem lookup_6_miss {α : Type} {e k : Nat} {v d : α} {rest : List (Nat × α)}
    (h : e ≠ k) : lookup_6 e ((k, v) :: rest) d = lookup_6 e rest d := by simp [lookup_6, h]

/-- Universal 6x6 core over `D_{2*half}` for all `half ≥ 9`. -/
def core6 (half : Nat) (hh : 9 ≤ half) (i j : Fin 6) : Dihedral (2 * half) :=
  match i.val, j.val with
  | 0, 0 => rot (by omega : 0 < 2 * half) (4 : Int)
  | 0, 1 => refl (by omega : 0 < 2 * half) (3 : Int)
  | 0, 2 => rot (by omega : 0 < 2 * half) (8 : Int)
  | 0, 3 => refl (by omega : 0 < 2 * half) (8 : Int)
  | 0, 4 => rot (by omega : 0 < 2 * half) (7 : Int)
  | 0, 5 => rot (by omega : 0 < 2 * half) (2 : Int)
  | 1, 0 => refl (by omega : 0 < 2 * half) ((half : Int) + 8)
  | 1, 1 => rot (by omega : 0 < 2 * half) (-3 : Int)
  | 1, 2 => rot (by omega : 0 < 2 * half) (-1 : Int)
  | 1, 3 => refl (by omega : 0 < 2 * half) (5 : Int)
  | 1, 4 => rot (by omega : 0 < 2 * half) (-7 : Int)
  | 1, 5 => rot (by omega : 0 < 2 * half) (half : Int)
  | 2, 0 => rot (by omega : 0 < 2 * half) (3 : Int)
  | 2, 1 => rot (by omega : 0 < 2 * half) (-6 : Int)
  | 2, 2 => rot (by omega : 0 < 2 * half) (-5 : Int)
  | 2, 3 => rot (by omega : 0 < 2 * half) (6 : Int)
  | 2, 4 => refl (by omega : 0 < 2 * half) ((half : Int) + 6)
  | 2, 5 => refl (by omega : 0 < 2 * half) ((half : Int) + 4)
  | 3, 0 => refl (by omega : 0 < 2 * half) ((half : Int) + 1)
  | 3, 1 => refl (by omega : 0 < 2 * half) (4 : Int)
  | 3, 2 => rot (by omega : 0 < 2 * half) (-4 : Int)
  | 3, 3 => rot (by omega : 0 < 2 * half) (0 : Int)
  | 3, 4 => refl (by omega : 0 < 2 * half) (7 : Int)
  | 3, 5 => refl (by omega : 0 < 2 * half) (half : Int)
  | 4, 0 => rot (by omega : 0 < 2 * half) (1 : Int)
  | 4, 1 => rot (by omega : 0 < 2 * half) (-2 : Int)
  | 4, 2 => refl (by omega : 0 < 2 * half) (0 : Int)
  | 4, 3 => refl (by omega : 0 < 2 * half) ((half : Int) + 5)
  | 4, 4 => refl (by omega : 0 < 2 * half) ((half : Int) + 7)
  | 4, 5 => refl (by omega : 0 < 2 * half) (1 : Int)
  | 5, 0 => rot (by omega : 0 < 2 * half) (5 : Int)
  | 5, 1 => rot (by omega : 0 < 2 * half) (-8 : Int)
  | 5, 2 => refl (by omega : 0 < 2 * half) (2 : Int)
  | 5, 3 => refl (by omega : 0 < 2 * half) ((half : Int) + 2)
  | 5, 4 => refl (by omega : 0 < 2 * half) (6 : Int)
  | 5, 5 => refl (by omega : 0 < 2 * half) ((half : Int) + 3)
  | _, _ => one (by omega)

theorem core6_rows (half : Nat) (hh : 9 ≤ half) (i : Fin 6) :
    listProd (by omega : 0 < 2 * half) (rowList (core6 half hh) i) = one (by omega) := by
  rcases i with ⟨iv, hiv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨0, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_refl, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨1, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_refl, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (1 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨2, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨3, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨4, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨5, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨5, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨5, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨5, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨5, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (-1 : Int) (by omega)

theorem core6_cols (half : Nat) (hh : 9 ≤ half) (j : Fin 6) :
    listProd (by omega : 0 < 2 * half) (colListBT (core6 half hh) j) = one (by omega) := by
  rcases j with ⟨jv, hjv⟩
  rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨0, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_refl, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨1, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, rot_mul_refl, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨2, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨3, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨4, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (-1 : Int) (by omega)
  · have hl : 0 < 2 * half := by omega
    change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨5, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨5, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨5, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨5, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨5, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨5, by omega⟩] = one hl
    simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, refl_mul_rot, rot_mul_rot]
    exact rot_eq_one_of_mul_6 hh (1 : Int) (by omega)

theorem core6_mainDiag (half : Nat) (hh : 9 ≤ half) :
    listProd (by omega : 0 < 2 * half) (mainDiagList (core6 half hh)) = one (by omega) := by
  have hl : 0 < 2 * half := by omega
  change listProd hl [core6 half hh ⟨0, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨5, by omega⟩ ⟨5, by omega⟩] = one hl
  simp only [core6, listProd_cons, listProd_nil, mul_one, refl_mul_refl, rot_mul_rot]
  exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)

theorem core6_antiDiag (half : Nat) (hh : 9 ≤ half) :
    listProd (by omega : 0 < 2 * half) (antiDiagList (core6 half hh)) = one (by omega) := by
  have hl : 0 < 2 * half := by omega
  change listProd hl [core6 half hh ⟨5, by omega⟩ ⟨0, by omega⟩, core6 half hh ⟨4, by omega⟩ ⟨1, by omega⟩, core6 half hh ⟨3, by omega⟩ ⟨2, by omega⟩, core6 half hh ⟨2, by omega⟩ ⟨3, by omega⟩, core6 half hh ⟨1, by omega⟩ ⟨4, by omega⟩, core6 half hh ⟨0, by omega⟩ ⟨5, by omega⟩] = one hl
  simp only [core6, listProd_cons, listProd_nil, mul_one, rot_mul_rot]
  exact rot_eq_one_of_mul_6 hh (0 : Int) (by omega)

/-- Membership predicate for the 36 elements covered by `core6`. -/
def inCore6 (half : Nat) (g : Dihedral (2 * half)) : Prop :=
  match g.isRefl with
  | false => g.exp.val ≤ 8 ∨ g.exp.val = half ∨ 2 * half - 8 ≤ g.exp.val
  | true  => g.exp.val ≤ 8 ∨ (half ≤ g.exp.val ∧ g.exp.val ≤ half + 8)

private def invCore6RotTable (half : Nat) : List (Nat × (Fin 6 × Fin 6)) := [
  (4, (⟨0, by omega⟩, ⟨0, by omega⟩)),
  (8, (⟨0, by omega⟩, ⟨2, by omega⟩)),
  (7, (⟨0, by omega⟩, ⟨4, by omega⟩)),
  (2, (⟨0, by omega⟩, ⟨5, by omega⟩)),
  (2 * half - 3, (⟨1, by omega⟩, ⟨1, by omega⟩)),
  (2 * half - 1, (⟨1, by omega⟩, ⟨2, by omega⟩)),
  (2 * half - 7, (⟨1, by omega⟩, ⟨4, by omega⟩)),
  (half, (⟨1, by omega⟩, ⟨5, by omega⟩)),
  (3, (⟨2, by omega⟩, ⟨0, by omega⟩)),
  (2 * half - 6, (⟨2, by omega⟩, ⟨1, by omega⟩)),
  (2 * half - 5, (⟨2, by omega⟩, ⟨2, by omega⟩)),
  (6, (⟨2, by omega⟩, ⟨3, by omega⟩)),
  (2 * half - 4, (⟨3, by omega⟩, ⟨2, by omega⟩)),
  (0, (⟨3, by omega⟩, ⟨3, by omega⟩)),
  (1, (⟨4, by omega⟩, ⟨0, by omega⟩)),
  (2 * half - 2, (⟨4, by omega⟩, ⟨1, by omega⟩)),
  (5, (⟨5, by omega⟩, ⟨0, by omega⟩)),
  (2 * half - 8, (⟨5, by omega⟩, ⟨1, by omega⟩)),
]

private def invCore6ReflTable (half : Nat) : List (Nat × (Fin 6 × Fin 6)) := [
  (3, (⟨0, by omega⟩, ⟨1, by omega⟩)),
  (8, (⟨0, by omega⟩, ⟨3, by omega⟩)),
  (half + 8, (⟨1, by omega⟩, ⟨0, by omega⟩)),
  (5, (⟨1, by omega⟩, ⟨3, by omega⟩)),
  (half + 6, (⟨2, by omega⟩, ⟨4, by omega⟩)),
  (half + 4, (⟨2, by omega⟩, ⟨5, by omega⟩)),
  (half + 1, (⟨3, by omega⟩, ⟨0, by omega⟩)),
  (4, (⟨3, by omega⟩, ⟨1, by omega⟩)),
  (7, (⟨3, by omega⟩, ⟨4, by omega⟩)),
  (half, (⟨3, by omega⟩, ⟨5, by omega⟩)),
  (0, (⟨4, by omega⟩, ⟨2, by omega⟩)),
  (half + 5, (⟨4, by omega⟩, ⟨3, by omega⟩)),
  (half + 7, (⟨4, by omega⟩, ⟨4, by omega⟩)),
  (1, (⟨4, by omega⟩, ⟨5, by omega⟩)),
  (2, (⟨5, by omega⟩, ⟨2, by omega⟩)),
  (half + 2, (⟨5, by omega⟩, ⟨3, by omega⟩)),
  (6, (⟨5, by omega⟩, ⟨4, by omega⟩)),
  (half + 3, (⟨5, by omega⟩, ⟨5, by omega⟩)),
]

/-- Explicit inverse lookup for `core6`. -/
def invCore6 (half : Nat) (g : Dihedral (2 * half)) : Fin 6 × Fin 6 :=
  match g.isRefl with
  | false => lookup_6 g.exp.val (invCore6RotTable half) (⟨0, by omega⟩, ⟨0, by omega⟩)
  | true  => lookup_6 g.exp.val (invCore6ReflTable half) (⟨0, by omega⟩, ⟨0, by omega⟩)

private theorem emod_pos_6 {half : Nat} (v : Nat) (hv : v < 2 * half) :
    ((v : Int) % ((2 * half : Nat) : Int)).toNat = v := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem emod_neg_6 {half : Nat} (v : Nat) (hv0 : 0 < v) (hv : v < 2 * half) :
    ((-(v : Int)) % ((2 * half : Nat) : Int)).toNat = 2 * half - v := by
  have h1 : (-(v : Int)) = ((2 * half - v : Nat) : Int) + ((2 * half : Nat) : Int) * (-1) := by omega
  rw [h1, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem emod_half_add_6 {half : Nat} (v : Nat) (hv : v < half) :
    ((((half : Int) + (v : Int)) % ((2 * half : Nat) : Int))).toNat = half + v := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

private theorem emod_half_sub_6 {half : Nat} (v : Nat) (hv : v < half) :
    ((((half : Int) - (v : Int)) % ((2 * half : Nat) : Int))).toNat = half - v := by
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem core6_mem (half : Nat) (hh : 9 ≤ half) (i j : Fin 6) :
    inCore6 half (core6 half hh i j) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = 4 := emod_pos_6 4 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = 3 := emod_pos_6 3 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨2, by omega⟩).exp.val = 8 := emod_pos_6 8 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨3, by omega⟩).exp.val = 8 := emod_pos_6 8 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨4, by omega⟩).exp.val = 7 := emod_pos_6 7 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨5, by omega⟩).exp.val = 2 := emod_pos_6 2 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = half + 8 := emod_half_add_6 8 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 3 := emod_neg_6 3 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 1 := emod_neg_6 1 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨3, by omega⟩).exp.val = 5 := emod_pos_6 5 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨4, by omega⟩).exp.val = 2 * half - 7 := emod_neg_6 7 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨5, by omega⟩).exp.val = half := emod_pos_6 half (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨0, by omega⟩).exp.val = 3 := emod_pos_6 3 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 6 := emod_neg_6 6 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 5 := emod_neg_6 5 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨3, by omega⟩).exp.val = 6 := emod_pos_6 6 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨4, by omega⟩).exp.val = half + 6 := emod_half_add_6 6 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨5, by omega⟩).exp.val = half + 4 := emod_half_add_6 4 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨0, by omega⟩).exp.val = half + 1 := emod_half_add_6 1 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨1, by omega⟩).exp.val = 4 := emod_pos_6 4 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 4 := emod_neg_6 4 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨3, by omega⟩).exp.val = 0 := emod_pos_6 0 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨4, by omega⟩).exp.val = 7 := emod_pos_6 7 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨5, by omega⟩).exp.val = half := emod_pos_6 half (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨0, by omega⟩).exp.val = 1 := emod_pos_6 1 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 2 := emod_neg_6 2 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨2, by omega⟩).exp.val = 0 := emod_pos_6 0 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨3, by omega⟩).exp.val = half + 5 := emod_half_add_6 5 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨4, by omega⟩).exp.val = half + 7 := emod_half_add_6 7 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨5, by omega⟩).exp.val = 1 := emod_pos_6 1 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨0, by omega⟩).exp.val = 5 := emod_pos_6 5 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 8 := emod_neg_6 8 (by omega) (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨2, by omega⟩).exp.val = 2 := emod_pos_6 2 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨3, by omega⟩).exp.val = half + 2 := emod_half_add_6 2 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨4, by omega⟩).exp.val = 6 := emod_pos_6 6 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨5, by omega⟩).exp.val = half + 3 := emod_half_add_6 3 (by omega)
    show (core6 half hh ⟨_, _⟩ ⟨_, _⟩).exp.val ≤ _ ∨ _; omega

theorem core6_left_inv (half : Nat) (hh : 9 ≤ half) (i j : Fin 6) :
    invCore6 half (core6 half hh i j) = (i, j) := by
  rcases i with ⟨iv, hiv⟩; rcases j with ⟨jv, hjv⟩
  rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 ∨ iv = 4 ∨ iv = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases (by omega : jv = 0 ∨ jv = 1 ∨ jv = 2 ∨ jv = 3 ∨ jv = 4 ∨ jv = 5) with rfl | rfl | rfl | rfl | rfl | rfl
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = 4 := emod_pos_6 4 (by omega)
    change lookup_6 (core6 half hh ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_hit rfl]
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = 3 := emod_pos_6 3 (by omega)
    change lookup_6 (core6 half hh ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_hit rfl]
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨2, by omega⟩).exp.val = 8 := emod_pos_6 8 (by omega)
    change lookup_6 (core6 half hh ⟨0, by omega⟩ ⟨2, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨3, by omega⟩).exp.val = 8 := emod_pos_6 8 (by omega)
    change lookup_6 (core6 half hh ⟨0, by omega⟩ ⟨3, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨4, by omega⟩).exp.val = 7 := emod_pos_6 7 (by omega)
    change lookup_6 (core6 half hh ⟨0, by omega⟩ ⟨4, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨0, by omega⟩ ⟨5, by omega⟩).exp.val = 2 := emod_pos_6 2 (by omega)
    change lookup_6 (core6 half hh ⟨0, by omega⟩ ⟨5, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = half + 8 := emod_half_add_6 8 (by omega)
    change lookup_6 (core6 half hh ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 3 := emod_neg_6 3 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 1 := emod_neg_6 1 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨1, by omega⟩ ⟨2, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨3, by omega⟩).exp.val = 5 := emod_pos_6 5 (by omega)
    change lookup_6 (core6 half hh ⟨1, by omega⟩ ⟨3, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨4, by omega⟩).exp.val = 2 * half - 7 := emod_neg_6 7 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨1, by omega⟩ ⟨4, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨1, by omega⟩ ⟨5, by omega⟩).exp.val = half := emod_pos_6 half (by omega)
    change lookup_6 (core6 half hh ⟨1, by omega⟩ ⟨5, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨0, by omega⟩).exp.val = 3 := emod_pos_6 3 (by omega)
    change lookup_6 (core6 half hh ⟨2, by omega⟩ ⟨0, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 6 := emod_neg_6 6 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨2, by omega⟩ ⟨1, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 5 := emod_neg_6 5 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨2, by omega⟩ ⟨2, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨3, by omega⟩).exp.val = 6 := emod_pos_6 6 (by omega)
    change lookup_6 (core6 half hh ⟨2, by omega⟩ ⟨3, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨4, by omega⟩).exp.val = half + 6 := emod_half_add_6 6 (by omega)
    change lookup_6 (core6 half hh ⟨2, by omega⟩ ⟨4, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨2, by omega⟩ ⟨5, by omega⟩).exp.val = half + 4 := emod_half_add_6 4 (by omega)
    change lookup_6 (core6 half hh ⟨2, by omega⟩ ⟨5, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨0, by omega⟩).exp.val = half + 1 := emod_half_add_6 1 (by omega)
    change lookup_6 (core6 half hh ⟨3, by omega⟩ ⟨0, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨1, by omega⟩).exp.val = 4 := emod_pos_6 4 (by omega)
    change lookup_6 (core6 half hh ⟨3, by omega⟩ ⟨1, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨2, by omega⟩).exp.val = 2 * half - 4 := emod_neg_6 4 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨3, by omega⟩ ⟨2, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨3, by omega⟩).exp.val = 0 := emod_pos_6 0 (by omega)
    change lookup_6 (core6 half hh ⟨3, by omega⟩ ⟨3, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨4, by omega⟩).exp.val = 7 := emod_pos_6 7 (by omega)
    change lookup_6 (core6 half hh ⟨3, by omega⟩ ⟨4, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨3, by omega⟩ ⟨5, by omega⟩).exp.val = half := emod_pos_6 half (by omega)
    change lookup_6 (core6 half hh ⟨3, by omega⟩ ⟨5, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨0, by omega⟩).exp.val = 1 := emod_pos_6 1 (by omega)
    change lookup_6 (core6 half hh ⟨4, by omega⟩ ⟨0, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 2 := emod_neg_6 2 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨4, by omega⟩ ⟨1, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨2, by omega⟩).exp.val = 0 := emod_pos_6 0 (by omega)
    change lookup_6 (core6 half hh ⟨4, by omega⟩ ⟨2, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨3, by omega⟩).exp.val = half + 5 := emod_half_add_6 5 (by omega)
    change lookup_6 (core6 half hh ⟨4, by omega⟩ ⟨3, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨4, by omega⟩).exp.val = half + 7 := emod_half_add_6 7 (by omega)
    change lookup_6 (core6 half hh ⟨4, by omega⟩ ⟨4, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨4, by omega⟩ ⟨5, by omega⟩).exp.val = 1 := emod_pos_6 1 (by omega)
    change lookup_6 (core6 half hh ⟨4, by omega⟩ ⟨5, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨0, by omega⟩).exp.val = 5 := emod_pos_6 5 (by omega)
    change lookup_6 (core6 half hh ⟨5, by omega⟩ ⟨0, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - 8 := emod_neg_6 8 (by omega) (by omega)
    change lookup_6 (core6 half hh ⟨5, by omega⟩ ⟨1, by omega⟩).exp.val (invCore6RotTable half) _ = _
    rw [he]; unfold invCore6RotTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨2, by omega⟩).exp.val = 2 := emod_pos_6 2 (by omega)
    change lookup_6 (core6 half hh ⟨5, by omega⟩ ⟨2, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨3, by omega⟩).exp.val = half + 2 := emod_half_add_6 2 (by omega)
    change lookup_6 (core6 half hh ⟨5, by omega⟩ ⟨3, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨4, by omega⟩).exp.val = 6 := emod_pos_6 6 (by omega)
    change lookup_6 (core6 half hh ⟨5, by omega⟩ ⟨4, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]
  · have he : (core6 half hh ⟨5, by omega⟩ ⟨5, by omega⟩).exp.val = half + 3 := emod_half_add_6 3 (by omega)
    change lookup_6 (core6 half hh ⟨5, by omega⟩ ⟨5, by omega⟩).exp.val (invCore6ReflTable half) _ = _
    rw [he]; unfold invCore6ReflTable
    rw [lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_miss (by omega), lookup_6_hit rfl]

theorem core6_inj (half : Nat) (hh : 9 ≤ half) (i1 j1 i2 j2 : Fin 6)
    (heq : core6 half hh i1 j1 = core6 half hh i2 j2) : i1 = i2 ∧ j1 = j2 := by
  have h := congrArg (invCore6 half) heq
  rw [core6_left_inv, core6_left_inv] at h
  exact Prod.mk.inj h

theorem core6_surj (half : Nat) (hh : 9 ≤ half) (g : Dihedral (2 * half))
    (hg : inCore6 half g) : ∃ i j, core6 half hh i j = g := by
  cases g with | mk bg eg =>
  rcases eg with ⟨ev, hev⟩
  simp only [inCore6] at hg
  cases bg
  · have hcases : ev = 4 ∨ ev = 8 ∨ ev = 7 ∨ ev = 2 ∨ ev = 2 * half - 3 ∨ ev = 2 * half - 1 ∨ ev = 2 * half - 7 ∨ ev = half ∨ ev = 3 ∨ ev = 2 * half - 6 ∨ ev = 2 * half - 5 ∨ ev = 6 ∨ ev = 2 * half - 4 ∨ ev = 0 ∨ ev = 1 ∨ ev = 2 * half - 2 ∨ ev = 5 ∨ ev = 2 * half - 8 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
    · refine ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 4 (by omega)).trans h0.symm
    · refine ⟨⟨0, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 8 (by omega)).trans h1.symm
    · refine ⟨⟨0, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 7 (by omega)).trans h2.symm
    · refine ⟨⟨0, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 2 (by omega)).trans h3.symm
    · refine ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 3 (by omega) (by omega)).trans h4.symm
    · refine ⟨⟨1, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 1 (by omega) (by omega)).trans h5.symm
    · refine ⟨⟨1, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 7 (by omega) (by omega)).trans h6.symm
    · refine ⟨⟨1, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 half (by omega)).trans h7.symm
    · refine ⟨⟨2, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 3 (by omega)).trans h8.symm
    · refine ⟨⟨2, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 6 (by omega) (by omega)).trans h9.symm
    · refine ⟨⟨2, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 5 (by omega) (by omega)).trans h10.symm
    · refine ⟨⟨2, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 6 (by omega)).trans h11.symm
    · refine ⟨⟨3, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 4 (by omega) (by omega)).trans h12.symm
    · refine ⟨⟨3, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 0 (by omega)).trans h13.symm
    · refine ⟨⟨4, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 1 (by omega)).trans h14.symm
    · refine ⟨⟨4, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 2 (by omega) (by omega)).trans h15.symm
    · refine ⟨⟨5, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 5 (by omega)).trans h16.symm
    · refine ⟨⟨5, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_neg_6 8 (by omega) (by omega)).trans h17.symm
  · have hcases : ev = 3 ∨ ev = 8 ∨ ev = half + 8 ∨ ev = 5 ∨ ev = half + 6 ∨ ev = half + 4 ∨ ev = half + 1 ∨ ev = 4 ∨ ev = 7 ∨ ev = half ∨ ev = 0 ∨ ev = half + 5 ∨ ev = half + 7 ∨ ev = 1 ∨ ev = 2 ∨ ev = half + 2 ∨ ev = 6 ∨ ev = half + 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17
    · refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 3 (by omega)).trans h0.symm
    · refine ⟨⟨0, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 8 (by omega)).trans h1.symm
    · refine ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 8 (by omega)).trans h2.symm
    · refine ⟨⟨1, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 5 (by omega)).trans h3.symm
    · refine ⟨⟨2, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 6 (by omega)).trans h4.symm
    · refine ⟨⟨2, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 4 (by omega)).trans h5.symm
    · refine ⟨⟨3, by omega⟩, ⟨0, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 1 (by omega)).trans h6.symm
    · refine ⟨⟨3, by omega⟩, ⟨1, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 4 (by omega)).trans h7.symm
    · refine ⟨⟨3, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 7 (by omega)).trans h8.symm
    · refine ⟨⟨3, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 half (by omega)).trans h9.symm
    · refine ⟨⟨4, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 0 (by omega)).trans h10.symm
    · refine ⟨⟨4, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 5 (by omega)).trans h11.symm
    · refine ⟨⟨4, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 7 (by omega)).trans h12.symm
    · refine ⟨⟨4, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 1 (by omega)).trans h13.symm
    · refine ⟨⟨5, by omega⟩, ⟨2, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 2 (by omega)).trans h14.symm
    · refine ⟨⟨5, by omega⟩, ⟨3, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 2 (by omega)).trans h15.symm
    · refine ⟨⟨5, by omega⟩, ⟨4, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_pos_6 6 (by omega)).trans h16.symm
    · refine ⟨⟨5, by omega⟩, ⟨5, by omega⟩, ext_eq (by rfl) ?_⟩
      exact (emod_half_add_6 3 (by omega)).trans h17.symm

end DihedralMagic
