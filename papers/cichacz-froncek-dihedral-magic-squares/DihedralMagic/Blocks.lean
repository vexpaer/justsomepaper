/-
  DihedralMagic/Blocks.lean
  Pure 2x2 rotation blocks (R+, R-, RT+, RT-) and pure 2x2 reflection blocks
  (S++, S-+, S+-, S--, ST++, ST-+) over D_l, with exact pair-product formulas
  and bijection characterizations onto their 4-element index sets.
-/
import DihedralMagic.Group

namespace DihedralMagic

open Dihedral

/-- A 2x2 block of elements in `D_l`. -/
abbrev Block (l : Nat) := Fin 2 → Fin 2 → Dihedral l

/-! ## Pure Rotation 2x2 Blocks -/

/-- `R^+(a) = [[r^a, r^{-a}], [r^{-(a+1)}, r^{a+1}]]`:
    rows = (0, 0), cols (B->T) = (-1, +1). -/
def blkRPlus {l : Nat} (hl : 0 < l) (a : Nat) : Block l := fun r c =>
  match r.val, c.val with
  | 0, 0 => rot hl (a : Int)
  | 0, 1 => rot hl (-(a : Int))
  | 1, 0 => rot hl (-((a + 1 : Nat) : Int))
  | _, _ => rot hl ((a + 1 : Nat) : Int)

/-- `R^-(a) = [[r^{-a}, r^a], [r^{a+1}, r^{-(a+1)}]]`:
    rows = (0, 0), cols (B->T) = (+1, -1). -/
def blkRMinus {l : Nat} (hl : 0 < l) (a : Nat) : Block l := fun r c =>
  match r.val, c.val with
  | 0, 0 => rot hl (-(a : Int))
  | 0, 1 => rot hl (a : Int)
  | 1, 0 => rot hl ((a + 1 : Nat) : Int)
  | _, _ => rot hl (-((a + 1 : Nat) : Int))

/-- `R^{T+}(a) = [[r^a, r^{-(a+1)}], [r^{-a}, r^{a+1}]]`:
    rows = (-1, +1), cols (B->T) = (0, 0). -/
def blkRTPlus {l : Nat} (hl : 0 < l) (a : Nat) : Block l := fun r c =>
  match r.val, c.val with
  | 0, 0 => rot hl (a : Int)
  | 0, 1 => rot hl (-((a + 1 : Nat) : Int))
  | 1, 0 => rot hl (-(a : Int))
  | _, _ => rot hl ((a + 1 : Nat) : Int)

/-- `R^{T-}(a) = [[r^{-a}, r^{a+1}], [r^a, r^{-(a+1)}]]`:
    rows = (+1, -1), cols (B->T) = (0, 0). -/
def blkRTMinus {l : Nat} (hl : 0 < l) (a : Nat) : Block l := fun r c =>
  match r.val, c.val with
  | 0, 0 => rot hl (-(a : Int))
  | 0, 1 => rot hl ((a + 1 : Nat) : Int)
  | 1, 0 => rot hl (a : Int)
  | _, _ => rot hl (-((a + 1 : Nat) : Int))

/-! ## Pure Reflection 2x2 Blocks -/

/-- `S_{++}(c) = [[r^c s, r^{c+1} s], [r^{c+2} s, r^{c+3} s]]`:
    rows = (-1, -1), cols (B->T) = (+2, +2), md = -3, ad = +1. -/
def blkSpp {l : Nat} (hl : 0 < l) (c : Nat) : Block l := fun r col =>
  match r.val, col.val with
  | 0, 0 => refl hl (c : Int)
  | 0, 1 => refl hl ((c + 1 : Nat) : Int)
  | 1, 0 => refl hl ((c + 2 : Nat) : Int)
  | _, _ => refl hl ((c + 3 : Nat) : Int)

/-- `S_{-+}(c) = [[r^{c+1} s, r^c s], [r^{c+3} s, r^{c+2} s]]`:
    rows = (+1, +1), cols (B->T) = (+2, +2), md = -1, ad = +3. -/
def blkSmp {l : Nat} (hl : 0 < l) (c : Nat) : Block l := fun r col =>
  match r.val, col.val with
  | 0, 0 => refl hl ((c + 1 : Nat) : Int)
  | 0, 1 => refl hl (c : Int)
  | 1, 0 => refl hl ((c + 3 : Nat) : Int)
  | _, _ => refl hl ((c + 2 : Nat) : Int)

/-- `S_{+-}(c) = [[r^{c+2} s, r^{c+3} s], [r^c s, r^{c+1} s]]`:
    rows = (-1, -1), cols (B->T) = (-2, -2), md = +1, ad = -3. -/
def blkSpm {l : Nat} (hl : 0 < l) (c : Nat) : Block l := fun r col =>
  match r.val, col.val with
  | 0, 0 => refl hl ((c + 2 : Nat) : Int)
  | 0, 1 => refl hl ((c + 3 : Nat) : Int)
  | 1, 0 => refl hl (c : Int)
  | _, _ => refl hl ((c + 1 : Nat) : Int)

/-- `S_{--}(c) = [[r^{c+3} s, r^{c+2} s], [r^{c+1} s, r^c s]]`:
    rows = (+1, +1), cols (B->T) = (-2, -2), md = +3, ad = -1. -/
def blkSmm {l : Nat} (hl : 0 < l) (c : Nat) : Block l := fun r col =>
  match r.val, col.val with
  | 0, 0 => refl hl ((c + 3 : Nat) : Int)
  | 0, 1 => refl hl ((c + 2 : Nat) : Int)
  | 1, 0 => refl hl ((c + 1 : Nat) : Int)
  | _, _ => refl hl (c : Int)

/-- `ST_{++}(c) = [[r^c s, r^{c+2} s], [r^{c+1} s, r^{c+3} s]]`:
    rows = (-2, -2), cols (B->T) = (+1, +1). -/
def blkSTpp {l : Nat} (hl : 0 < l) (c : Nat) : Block l := fun r col =>
  match r.val, col.val with
  | 0, 0 => refl hl (c : Int)
  | 0, 1 => refl hl ((c + 2 : Nat) : Int)
  | 1, 0 => refl hl ((c + 1 : Nat) : Int)
  | _, _ => refl hl ((c + 3 : Nat) : Int)

/-- `ST_{-+}(c) = [[r^{c+2} s, r^c s], [r^{c+3} s, r^{c+1} s]]`:
    rows = (+2, +2), cols (B->T) = (+1, +1). -/
def blkSTmp {l : Nat} (hl : 0 < l) (c : Nat) : Block l := fun r col =>
  match r.val, col.val with
  | 0, 0 => refl hl ((c + 2 : Nat) : Int)
  | 0, 1 => refl hl (c : Int)
  | 1, 0 => refl hl ((c + 3 : Nat) : Int)
  | _, _ => refl hl ((c + 1 : Nat) : Int)

/-! ## Pair-Product Lemmas for All 10 Block Types -/

theorem blkRPlus_row0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRPlus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ * blkRPlus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 0 := by
  simp only [blkRPlus, rot_mul_rot]; congr 1; omega

theorem blkRPlus_row1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRPlus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRPlus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl 0 := by
  simp only [blkRPlus, rot_mul_rot]; congr 1; omega

theorem blkRPlus_col0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRPlus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRPlus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl (-1) := by
  simp only [blkRPlus, rot_mul_rot]; congr 1; omega

theorem blkRPlus_col1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRPlus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ * blkRPlus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkRPlus, rot_mul_rot]; congr 1; omega

theorem blkRMinus_row0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRMinus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ * blkRMinus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 0 := by
  simp only [blkRMinus, rot_mul_rot]; congr 1; omega

theorem blkRMinus_row1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRMinus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRMinus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl 0 := by
  simp only [blkRMinus, rot_mul_rot]; congr 1; omega

theorem blkRMinus_col0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRMinus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRMinus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl 1 := by
  simp only [blkRMinus, rot_mul_rot]; congr 1; omega

theorem blkRMinus_col1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRMinus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ * blkRMinus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-1) := by
  simp only [blkRMinus, rot_mul_rot]; congr 1; omega

theorem blkRTPlus_row0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTPlus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ * blkRTPlus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-1) := by
  simp only [blkRTPlus, rot_mul_rot]; congr 1; omega

theorem blkRTPlus_row1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTPlus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRTPlus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkRTPlus, rot_mul_rot]; congr 1; omega

theorem blkRTPlus_col0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTPlus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRTPlus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl 0 := by
  simp only [blkRTPlus, rot_mul_rot]; congr 1; omega

theorem blkRTPlus_col1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTPlus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ * blkRTPlus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 0 := by
  simp only [blkRTPlus, rot_mul_rot]; congr 1; omega

theorem blkRTMinus_row0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTMinus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ * blkRTMinus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkRTMinus, rot_mul_rot]; congr 1; omega

theorem blkRTMinus_row1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTMinus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRTMinus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl (-1) := by
  simp only [blkRTMinus, rot_mul_rot]; congr 1; omega

theorem blkRTMinus_col0 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTMinus hl a ⟨1, by omega⟩ ⟨0, by omega⟩ * blkRTMinus hl a ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl 0 := by
  simp only [blkRTMinus, rot_mul_rot]; congr 1; omega

theorem blkRTMinus_col1 {l : Nat} (hl : 0 < l) (a : Nat) :
    blkRTMinus hl a ⟨1, by omega⟩ ⟨1, by omega⟩ * blkRTMinus hl a ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 0 := by
  simp only [blkRTMinus, rot_mul_rot]; congr 1; omega

-- Reflection blocks
theorem blkSpp_row0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSpp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-1) := by
  simp only [blkSpp, refl_mul_refl]; congr 1; omega

theorem blkSpp_row1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSpp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl (-1) := by
  simp only [blkSpp, refl_mul_refl]; congr 1; omega

theorem blkSpp_col0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSpp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl 2 := by
  simp only [blkSpp, refl_mul_refl]; congr 1; omega

theorem blkSpp_col1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ * blkSpp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 2 := by
  simp only [blkSpp, refl_mul_refl]; congr 1; omega

theorem blkSpp_md {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSpp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl (-3) := by
  simp only [blkSpp, refl_mul_refl]; congr 1; omega

theorem blkSmp_row0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSmp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkSmp, refl_mul_refl]; congr 1; omega

theorem blkSmp_row1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSmp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkSmp, refl_mul_refl]; congr 1; omega

theorem blkSmp_col0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSmp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl 2 := by
  simp only [blkSmp, refl_mul_refl]; congr 1; omega

theorem blkSmp_col1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ * blkSmp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 2 := by
  simp only [blkSmp, refl_mul_refl]; congr 1; omega

theorem blkSmp_ad {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSmp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 3 := by
  simp only [blkSmp, refl_mul_refl]; congr 1; omega

theorem blkSpm_row0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpm hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSpm hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-1) := by
  simp only [blkSpm, refl_mul_refl]; congr 1; omega

theorem blkSpm_row1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpm hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSpm hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl (-1) := by
  simp only [blkSpm, refl_mul_refl]; congr 1; omega

theorem blkSpm_col0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpm hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSpm hl c ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl (-2) := by
  simp only [blkSpm, refl_mul_refl]; congr 1; omega

theorem blkSpm_col1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpm hl c ⟨1, by omega⟩ ⟨1, by omega⟩ * blkSpm hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-2) := by
  simp only [blkSpm, refl_mul_refl]; congr 1; omega

theorem blkSpm_ad {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSpm hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSpm hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-3) := by
  simp only [blkSpm, refl_mul_refl]; congr 1; omega

theorem blkSmm_row0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmm hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSmm hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkSmm, refl_mul_refl]; congr 1; omega

theorem blkSmm_row1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmm hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSmm hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkSmm, refl_mul_refl]; congr 1; omega

theorem blkSmm_col0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmm hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSmm hl c ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl (-2) := by
  simp only [blkSmm, refl_mul_refl]; congr 1; omega

theorem blkSmm_col1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmm hl c ⟨1, by omega⟩ ⟨1, by omega⟩ * blkSmm hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-2) := by
  simp only [blkSmm, refl_mul_refl]; congr 1; omega

theorem blkSmm_md {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSmm hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSmm hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl 3 := by
  simp only [blkSmm, refl_mul_refl]; congr 1; omega

theorem blkSTpp_row0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTpp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSTpp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl (-2) := by
  simp only [blkSTpp, refl_mul_refl]; congr 1; omega

theorem blkSTpp_row1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTpp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSTpp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl (-2) := by
  simp only [blkSTpp, refl_mul_refl]; congr 1; omega

theorem blkSTpp_col0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTpp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSTpp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl 1 := by
  simp only [blkSTpp, refl_mul_refl]; congr 1; omega

theorem blkSTpp_col1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTpp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ * blkSTpp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkSTpp, refl_mul_refl]; congr 1; omega

theorem blkSTmp_row0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTmp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ * blkSTmp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 2 := by
  simp only [blkSTmp, refl_mul_refl]; congr 1; omega

theorem blkSTmp_row1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTmp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSTmp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ = rot hl 2 := by
  simp only [blkSTmp, refl_mul_refl]; congr 1; omega

theorem blkSTmp_col0 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTmp hl c ⟨1, by omega⟩ ⟨0, by omega⟩ * blkSTmp hl c ⟨0, by omega⟩ ⟨0, by omega⟩ = rot hl 1 := by
  simp only [blkSTmp, refl_mul_refl]; congr 1; omega

theorem blkSTmp_col1 {l : Nat} (hl : 0 < l) (c : Nat) :
    blkSTmp hl c ⟨1, by omega⟩ ⟨1, by omega⟩ * blkSTmp hl c ⟨0, by omega⟩ ⟨1, by omega⟩ = rot hl 1 := by
  simp only [blkSTmp, refl_mul_refl]; congr 1; omega

/-! ## Membership and Bijection onto Quadruples -/

/-- The 4-element symmetric rotation quadruple `{±a, ±(a+1)}` in `D_{2*half}`. -/
def inRQuad (half a : Nat) (g : Dihedral (2 * half)) : Prop :=
  g.isRefl = false ∧
  (g.exp.val = a ∨ g.exp.val = 2 * half - a ∨ g.exp.val = a + 1 ∨ g.exp.val = 2 * half - (a + 1))

/-- The 4-element consecutive reflection quadruple `{c, c+1, c+2, c+3}` in `D_l`. -/
def inSQuad (l c : Nat) (g : Dihedral l) : Prop :=
  g.isRefl = true ∧ c ≤ g.exp.val ∧ g.exp.val ≤ c + 3

theorem exp_rot_nat {l : Nat} (hl : 0 < l) {x : Nat} (hx : x < l) :
    (rot hl (x : Int)).exp.val = x := by
  simp only [rot, intModFin]
  have h1 : (x : Int) % (l : Int) = (x : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]; omega

theorem exp_rot_neg {l : Nat} (hl : 0 < l) {x : Nat} (h0 : 0 < x) (hx : x < l) :
    (rot hl (-(x : Int))).exp.val = l - x := by
  simp only [rot, intModFin]
  have h1 : (-(x : Int)) % (l : Int) = ((l - x : Nat) : Int) := by
    have h2 : (-(x : Int)) = ((l - x : Nat) : Int) + (l : Int) * (-1) := by omega
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  rw [h1]; omega

theorem exp_refl_nat {l : Nat} (hl : 0 < l) {x : Nat} (hx : x < l) :
    (refl hl (x : Int)).exp.val = x := by
  simp only [refl, intModFin]
  have h1 : (x : Int) % (l : Int) = (x : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [h1]; omega

/-- A `2×2` block `B` is a bijection onto predicate `P` if every entry satisfies `P`,
    `B` is injective, and every `g` satisfying `P` is hit by `B`. -/
def BlockBij {l : Nat} (B : Block l) (P : Dihedral l → Prop) : Prop :=
  (∀ r c, P (B r c)) ∧
  (∀ r1 c1 r2 c2, B r1 c1 = B r2 c2 → r1 = r2 ∧ c1 = c2) ∧
  (∀ g, P g → ∃ r c, B r c = g)

private theorem fin2_cases (x : Fin 2) : x = ⟨0, by omega⟩ ∨ x = ⟨1, by omega⟩ := by
  rcases x with ⟨v, hv⟩
  rcases (by omega : v = 0 ∨ v = 1) with h0 | h1
  · left; exact Fin.ext h0
  · right; exact Fin.ext h1

theorem blkRPlus_bij {half a : Nat} (hl : 0 < 2 * half) (ha0 : 1 ≤ a) (ha1 : a + 1 < half) :
    BlockBij (blkRPlus hl a) (inRQuad half a) := by
  have h00 : (blkRPlus hl a ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = a :=
    exp_rot_nat hl (by omega)
  have h01 : (blkRPlus hl a ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - a :=
    exp_rot_neg hl (by omega) (by omega)
  have h10 : (blkRPlus hl a ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - (a + 1) :=
    exp_rot_neg hl (by omega) (by omega)
  have h11 : (blkRPlus hl a ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = a + 1 :=
    exp_rot_nat hl (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
    · exact ⟨rfl, Or.inl h00⟩
    · exact ⟨rfl, Or.inr (Or.inl h01)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr h10))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl h11))⟩
  · intro r1 c1 r2 c2 heq
    have hv : (blkRPlus hl a r1 c1).exp.val = (blkRPlus hl a r2 c2).exp.val := by rw [heq]
    rcases fin2_cases r1 with rfl | rfl <;> rcases fin2_cases c1 with rfl | rfl <;>
    rcases fin2_cases r2 with rfl | rfl <;> rcases fin2_cases c2 with rfl | rfl <;>
    simp only [h00, h01, h10, h11] at hv <;> first | exact ⟨rfl, rfl⟩ | omega
  · intro g ⟨hb, hg⟩
    rcases hg with h | h | h | h
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h00.trans h.symm)⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h01.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h11.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h10.trans h.symm)⟩

theorem blkRMinus_bij {half a : Nat} (hl : 0 < 2 * half) (ha0 : 1 ≤ a) (ha1 : a + 1 < half) :
    BlockBij (blkRMinus hl a) (inRQuad half a) := by
  have h00 : (blkRMinus hl a ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - a :=
    exp_rot_neg hl (by omega) (by omega)
  have h01 : (blkRMinus hl a ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = a :=
    exp_rot_nat hl (by omega)
  have h10 : (blkRMinus hl a ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = a + 1 :=
    exp_rot_nat hl (by omega)
  have h11 : (blkRMinus hl a ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - (a + 1) :=
    exp_rot_neg hl (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
    · exact ⟨rfl, Or.inr (Or.inl h00)⟩
    · exact ⟨rfl, Or.inl h01⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl h10))⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr h11))⟩
  · intro r1 c1 r2 c2 heq
    have hv : (blkRMinus hl a r1 c1).exp.val = (blkRMinus hl a r2 c2).exp.val := by rw [heq]
    rcases fin2_cases r1 with rfl | rfl <;> rcases fin2_cases c1 with rfl | rfl <;>
    rcases fin2_cases r2 with rfl | rfl <;> rcases fin2_cases c2 with rfl | rfl <;>
    simp only [h00, h01, h10, h11] at hv <;> first | exact ⟨rfl, rfl⟩ | omega
  · intro g ⟨hb, hg⟩
    rcases hg with h | h | h | h
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h01.trans h.symm)⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h00.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h10.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h11.trans h.symm)⟩

theorem blkRTPlus_bij {half a : Nat} (hl : 0 < 2 * half) (ha0 : 1 ≤ a) (ha1 : a + 1 < half) :
    BlockBij (blkRTPlus hl a) (inRQuad half a) := by
  have h00 : (blkRTPlus hl a ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = a :=
    exp_rot_nat hl (by omega)
  have h01 : (blkRTPlus hl a ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - (a + 1) :=
    exp_rot_neg hl (by omega) (by omega)
  have h10 : (blkRTPlus hl a ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - a :=
    exp_rot_neg hl (by omega) (by omega)
  have h11 : (blkRTPlus hl a ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = a + 1 :=
    exp_rot_nat hl (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
    · exact ⟨rfl, Or.inl h00⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr h01))⟩
    · exact ⟨rfl, Or.inr (Or.inl h10)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl h11))⟩
  · intro r1 c1 r2 c2 heq
    have hv : (blkRTPlus hl a r1 c1).exp.val = (blkRTPlus hl a r2 c2).exp.val := by rw [heq]
    rcases fin2_cases r1 with rfl | rfl <;> rcases fin2_cases c1 with rfl | rfl <;>
    rcases fin2_cases r2 with rfl | rfl <;> rcases fin2_cases c2 with rfl | rfl <;>
    simp only [h00, h01, h10, h11] at hv <;> first | exact ⟨rfl, rfl⟩ | omega
  · intro g ⟨hb, hg⟩
    rcases hg with h | h | h | h
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h00.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h10.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h11.trans h.symm)⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h01.trans h.symm)⟩

theorem blkRTMinus_bij {half a : Nat} (hl : 0 < 2 * half) (ha0 : 1 ≤ a) (ha1 : a + 1 < half) :
    BlockBij (blkRTMinus hl a) (inRQuad half a) := by
  have h00 : (blkRTMinus hl a ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = 2 * half - a :=
    exp_rot_neg hl (by omega) (by omega)
  have h01 : (blkRTMinus hl a ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = a + 1 :=
    exp_rot_nat hl (by omega)
  have h10 : (blkRTMinus hl a ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = a :=
    exp_rot_nat hl (by omega)
  have h11 : (blkRTMinus hl a ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = 2 * half - (a + 1) :=
    exp_rot_neg hl (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · intro r c
    rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases c with rfl | rfl
    · exact ⟨rfl, Or.inr (Or.inl h00)⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inl h01))⟩
    · exact ⟨rfl, Or.inl h10⟩
    · exact ⟨rfl, Or.inr (Or.inr (Or.inr h11))⟩
  · intro r1 c1 r2 c2 heq
    have hv : (blkRTMinus hl a r1 c1).exp.val = (blkRTMinus hl a r2 c2).exp.val := by rw [heq]
    rcases fin2_cases r1 with rfl | rfl <;> rcases fin2_cases c1 with rfl | rfl <;>
    rcases fin2_cases r2 with rfl | rfl <;> rcases fin2_cases c2 with rfl | rfl <;>
    simp only [h00, h01, h10, h11] at hv <;> first | exact ⟨rfl, rfl⟩ | omega
  · intro g ⟨hb, hg⟩
    rcases hg with h | h | h | h
    · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h10.trans h.symm)⟩
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ext_eq (by exact hb.symm) (h00.trans h.symm)⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h01.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ext_eq (by exact hb.symm) (h11.trans h.symm)⟩

private theorem sblock_bij_helper {l c : Nat} (B : Block l)
    (hb : ∀ r col, (B r col).isRefl = true)
    (v00 v01 v10 v11 : Nat)
    (h00 : (B ⟨0, by omega⟩ ⟨0, by omega⟩).exp.val = c + v00)
    (h01 : (B ⟨0, by omega⟩ ⟨1, by omega⟩).exp.val = c + v01)
    (h10 : (B ⟨1, by omega⟩ ⟨0, by omega⟩).exp.val = c + v10)
    (h11 : (B ⟨1, by omega⟩ ⟨1, by omega⟩).exp.val = c + v11)
    (hperm : v00 ≤ 3 ∧ v01 ≤ 3 ∧ v10 ≤ 3 ∧ v11 ≤ 3 ∧
             v00 ≠ v01 ∧ v00 ≠ v10 ∧ v00 ≠ v11 ∧ v01 ≠ v10 ∧ v01 ≠ v11 ∧ v10 ≠ v11) :
    BlockBij B (inSQuad l c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r col
    rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases col with rfl | rfl
    · exact ⟨hb _ _, by omega, by omega⟩
    · exact ⟨hb _ _, by omega, by omega⟩
    · exact ⟨hb _ _, by omega, by omega⟩
    · exact ⟨hb _ _, by omega, by omega⟩
  · intro r1 c1 r2 c2 heq
    have hv : (B r1 c1).exp.val = (B r2 c2).exp.val := by rw [heq]
    rcases fin2_cases r1 with rfl | rfl <;> rcases fin2_cases c1 with rfl | rfl <;>
    rcases fin2_cases r2 with rfl | rfl <;> rcases fin2_cases c2 with rfl | rfl <;>
    simp only [h00, h01, h10, h11] at hv <;> first | exact ⟨rfl, rfl⟩ | omega
  · intro g ⟨hbg, hlo, hhi⟩
    have hcases : g.exp.val = c + v00 ∨ g.exp.val = c + v01 ∨
                  g.exp.val = c + v10 ∨ g.exp.val = c + v11 := by omega
    rcases hcases with h | h | h | h
    · exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, ext_eq ((hb _ _).trans hbg.symm) (h00.trans h.symm)⟩
    · exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ext_eq ((hb _ _).trans hbg.symm) (h01.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, ext_eq ((hb _ _).trans hbg.symm) (h10.trans h.symm)⟩
    · exact ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ext_eq ((hb _ _).trans hbg.symm) (h11.trans h.symm)⟩

theorem blkSpp_bij {l c : Nat} (hl : 0 < l) (hc : c + 3 < l) :
    BlockBij (blkSpp hl c) (inSQuad l c) :=
  sblock_bij_helper (blkSpp hl c)
    (fun r col => by rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases col with rfl | rfl <;> rfl)
    0 1 2 3 (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega))
    (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega)) (by omega)

theorem blkSmp_bij {l c : Nat} (hl : 0 < l) (hc : c + 3 < l) :
    BlockBij (blkSmp hl c) (inSQuad l c) :=
  sblock_bij_helper (blkSmp hl c)
    (fun r col => by rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases col with rfl | rfl <;> rfl)
    1 0 3 2 (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega))
    (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega)) (by omega)

theorem blkSpm_bij {l c : Nat} (hl : 0 < l) (hc : c + 3 < l) :
    BlockBij (blkSpm hl c) (inSQuad l c) :=
  sblock_bij_helper (blkSpm hl c)
    (fun r col => by rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases col with rfl | rfl <;> rfl)
    2 3 0 1 (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega))
    (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega)) (by omega)

theorem blkSmm_bij {l c : Nat} (hl : 0 < l) (hc : c + 3 < l) :
    BlockBij (blkSmm hl c) (inSQuad l c) :=
  sblock_bij_helper (blkSmm hl c)
    (fun r col => by rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases col with rfl | rfl <;> rfl)
    3 2 1 0 (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega))
    (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega)) (by omega)

theorem blkSTpp_bij {l c : Nat} (hl : 0 < l) (hc : c + 3 < l) :
    BlockBij (blkSTpp hl c) (inSQuad l c) :=
  sblock_bij_helper (blkSTpp hl c)
    (fun r col => by rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases col with rfl | rfl <;> rfl)
    0 2 1 3 (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega))
    (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega)) (by omega)

theorem blkSTmp_bij {l c : Nat} (hl : 0 < l) (hc : c + 3 < l) :
    BlockBij (blkSTmp hl c) (inSQuad l c) :=
  sblock_bij_helper (blkSTmp hl c)
    (fun r col => by rcases fin2_cases r with rfl | rfl <;> rcases fin2_cases col with rfl | rfl <;> rfl)
    2 0 3 1 (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega))
    (exp_refl_nat hl (by omega)) (exp_refl_nat hl (by omega)) (by omega)

end DihedralMagic
