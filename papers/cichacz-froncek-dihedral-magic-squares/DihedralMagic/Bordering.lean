/-
  DihedralMagic/Bordering.lean
  One-step concentric ring bordering engine: expands any 2m x 2m square (m >= 3)
  with unit row, column, and diagonal products to a 2(m+2) x 2(m+2) square with
  unit row, column, and diagonal products, preserving bijectivity onto the
  disjoint union of the inner set and the 4(m+1) pure 2x2 ring blocks.
-/
import DihedralMagic.Group
import DihedralMagic.Blocks

namespace DihedralMagic

open Dihedral

/-! ## List-Product Splitting Lemmas for `List.finRange` -/

private theorem finRange_succ_eq (n : Nat) :
    List.finRange (n + 1) = ⟨0, by omega⟩ :: (List.finRange n).map Fin.succ := by
  exact List.finRange_succ

private theorem finRange_succ_last (n : Nat) :
    List.finRange (n + 1) = (List.finRange n).map Fin.castSucc ++ [⟨n, by omega⟩] := by
  exact List.finRange_succ_last

/-- Split a `Fin (n + 2)` map into first element, middle `n` elements, and last element?
    We need `2` elements at the front, `n` in the middle, and `2` at the back: `Fin (n + 4)`. -/
private theorem map_finRange_eq_of_eq {α : Type} {n m : Nat} (hnm : n = m)
    (f : Fin n → α) (g : Fin m → α) (hfg : ∀ (i : Nat) (hi : i < n), f ⟨i, hi⟩ = g ⟨i, hnm ▸ hi⟩) :
    (List.finRange n).map f = (List.finRange m).map g := by
  apply List.ext_getElem
  · simp [hnm]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_finRange]
    exact hfg i (by simp at h1; exact h1)

theorem listProd_border_split {l m : Nat} (hl : 0 < l) (f : Fin (2 * (m + 2)) → Dihedral l) :
    listProd hl ((List.finRange (2 * (m + 2))).map f) =
      (f ⟨0, by omega⟩ * f ⟨1, by omega⟩) *
      listProd hl ((List.finRange (2 * m)).map (fun t => f ⟨t.val + 2, by omega⟩)) *
      (f ⟨2 * m + 2, by omega⟩ * f ⟨2 * m + 3, by omega⟩) := by
  let g : Fin (2 * m + 4) → Dihedral l := fun t => f ⟨t.val, by omega⟩
  have hfg : (List.finRange (2 * (m + 2))).map f = (List.finRange (2 * m + 4)).map g :=
    map_finRange_eq_of_eq (by omega) f g (fun _ _ => rfl)
  rw [hfg]
  have h1 : (List.finRange (2 * m + 4)).map g =
      g ⟨0, by omega⟩ :: g ⟨1, by omega⟩ ::
      ((List.finRange (2 * m + 2)).map (fun t => g ⟨t.val + 2, by omega⟩)) := by
    rw [finRange_succ_eq (2 * m + 3), List.map_cons, List.map_map]
    rw [finRange_succ_eq (2 * m + 2), List.map_cons, List.map_map]
    rfl
  have h2 : (List.finRange (2 * m + 2)).map (fun t => g ⟨t.val + 2, by omega⟩) =
      ((List.finRange (2 * m)).map (fun t => g ⟨t.val + 2, by omega⟩)) ++
      [g ⟨2 * m + 2, by omega⟩, g ⟨2 * m + 3, by omega⟩] := by
    rw [finRange_succ_last (2 * m + 1), List.map_append, List.map_map, List.map_singleton]
    rw [finRange_succ_last (2 * m), List.map_append, List.map_map, List.map_singleton]
    simp only [List.append_assoc, List.singleton_append]
    rfl
  rw [h1, h2, listProd_cons, listProd_cons, listProd_append, listProd_two]
  simp only [mul_assoc]
  rfl

/-- Product of `2 * k` elements grouped into `k` consecutive pairs, when every pair is `rot hl 0`. -/
theorem listProd_pairs_zero {l k : Nat} (hl : 0 < l) (f : Fin (2 * k) → Dihedral l)
    (hp : ∀ j : Fin k, f ⟨2 * j.val, by omega⟩ * f ⟨2 * j.val + 1, by omega⟩ = rot hl 0) :
    listProd hl ((List.finRange (2 * k)).map f) = one hl := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hsplit : (List.finRange (2 * (k + 1))).map f =
        f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
        (List.finRange (2 * k)).map (fun t => f ⟨t.val + 2, by omega⟩) := by
      let g : Fin ((2 * k + 1) + 1) → Dihedral l := fun t => f ⟨t.val, by omega⟩
      rw [map_finRange_eq_of_eq (by omega) f g (fun _ _ => rfl)]
      rw [finRange_succ_eq (2 * k + 1), List.map_cons, List.map_map]
      rw [finRange_succ_eq (2 * k), List.map_cons, List.map_map]
      rfl
    rw [hsplit, listProd_cons, listProd_cons, ← mul_assoc]
    have h0 := hp ⟨0, by omega⟩
    dsimp only at h0
    rw [h0, rot_zero, one_mul]
    apply ih
    intro j
    have hj := hp ⟨j.val + 1, by omega⟩
    dsimp only at hj
    have heq1 : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * (j.val + 1), by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have heq2 : (⟨2 * j.val + 1 + 2, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * (j.val + 1) + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [heq1, heq2]
    exact hj

/-- Product of `2 * k` elements grouped into `k` consecutive pairs, where pair `j` equals `rot hl (e j)`. -/
theorem listProd_pairs_rot {l k : Nat} (hl : 0 < l) (f : Fin (2 * k) → Dihedral l) (e : Fin k → Int)
    (hp : ∀ j : Fin k, f ⟨2 * j.val, by omega⟩ * f ⟨2 * j.val + 1, by omega⟩ = rot hl (e j)) :
    listProd hl ((List.finRange (2 * k)).map f) =
      rot hl (((List.finRange k).map e).foldl (· + ·) 0) := by
  have hfold : ∀ (a : Int) (xs : List Int), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
    intro a xs
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldl_cons]
      rw [ih (a + x), ih (0 + x)]
      omega
  induction k with
  | zero =>
    simp [listProd_nil, rot_zero]
  | succ k ih =>
    have hsplit : (List.finRange (2 * (k + 1))).map f =
        f ⟨0, by omega⟩ :: f ⟨1, by omega⟩ ::
        (List.finRange (2 * k)).map (fun t => f ⟨t.val + 2, by omega⟩) := by
      let g : Fin ((2 * k + 1) + 1) → Dihedral l := fun t => f ⟨t.val, by omega⟩
      rw [map_finRange_eq_of_eq (by omega) f g (fun _ _ => rfl)]
      rw [finRange_succ_eq (2 * k + 1), List.map_cons, List.map_map]
      rw [finRange_succ_eq (2 * k), List.map_cons, List.map_map]
      rfl
    rw [hsplit, listProd_cons, listProd_cons, ← mul_assoc]
    have h0 := hp ⟨0, by omega⟩
    dsimp only at h0
    rw [h0]
    have hrest := ih (fun t => f ⟨t.val + 2, by omega⟩) (fun j => e ⟨j.val + 1, by omega⟩) (by
      intro j
      have hj := hp ⟨j.val + 1, by omega⟩
      dsimp only at hj
      have heq1 : (⟨2 * j.val + 2, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * (j.val + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have heq2 : (⟨2 * j.val + 1 + 2, by omega⟩ : Fin (2 * (k + 1))) = ⟨2 * (j.val + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq1, heq2]
      exact hj)
    rw [hrest, rot_mul_rot]
    congr 1
    rw [finRange_succ_eq, List.map_cons, List.map_map, List.foldl_cons]
    rw [hfold (0 + e ⟨0, by omega⟩)]
    have hmap : ((List.finRange k).map (e ∘ Fin.succ)) = (List.finRange k).map (fun j => e ⟨j.val + 1, by omega⟩) := by
      congr 1
    rw [hmap]
    omega

/-! ## Alternating Sum Lemmas for Left/Right Border Columns -/

/-- Alternating `(+2, -2)` sum of even length `2 * p` is `0`. -/
theorem foldl_alt2_zero (p : Nat) :
    ((List.finRange (2 * p)).map (fun k => if k.val % 2 = 0 then (2 : Int) else (-2 : Int))).foldl (· + ·) 0 = 0 := by
  have hfold : ∀ (a : Int) (xs : List Int), xs.foldl (· + ·) a = a + xs.foldl (· + ·) 0 := by
    intro a xs
    induction xs generalizing a with
    | nil => simp
    | cons x xs ih => simp only [List.foldl_cons]; rw [ih (a + x), ih (0 + x)]; omega
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, finRange_succ_eq, List.map_cons, List.map_map]
    rw [finRange_succ_eq, List.map_cons, List.map_map]
    simp only [List.foldl_cons, Function.comp_apply, Fin.val_succ]
    have h0 : (0 : Nat) % 2 = 0 := rfl
    have h1 : ¬ ((0 + 1 : Nat) % 2 = 0) := by omega
    simp only [h1, ↓reduceIte]
    have hmap : (List.finRange (2 * p)).map (((fun k => if k.val % 2 = 0 then (2 : Int) else -2) ∘ Fin.succ) ∘ Fin.succ) =
        (List.finRange (2 * p)).map (fun x => if x.val % 2 = 0 then (2 : Int) else -2) := by
      congr 1; funext x
      simp only [Function.comp_apply, Fin.val_succ]
      have : (x.val + 1 + 1) % 2 = x.val % 2 := by omega
      simp only [this]
    rw [hmap, hfold]
    omega

/-! ## Concentric Ring Definition (`addRing`) -/

/-- Slot assignment for the `2 * m + 2` rotation blocks in the ring around an `m × m` block core:
    - `0 .. m-1`: top edge `(0, j+1)` (`blkRPlus`)
    - `m .. 2m-1`: bottom edge `(m+1, j+1)` (`blkRMinus`)
    - `2m`: left edge `(1, 0)` (`blkRTPlus`)
    - `2m+1`: right edge `(1, m+1)` (`blkRTMinus`)
    Slot assignment for the `2 * m + 2` reflection blocks:
    - `0`: top-left corner `(0, 0)` (`blkSpp`)
    - `1`: top-right corner `(0, m+1)` (`blkSmp`)
    - `2`: bottom-left corner `(m+1, 0)` (`blkSpm`)
    - `3`: bottom-right corner `(m+1, m+1)` (`blkSmm`)
    - `4 + k` (`0 ≤ k < m-1`): left edge `(k+2, 0)`
    - `4 + (m-1) + k` (`0 ≤ k < m-1`): right edge `(k+2, m+1)` -/
def leftSBlock {l : Nat} (hl : 0 < l) (m k c : Nat) : Block l :=
  if m % 2 = 1 then
    if k % 2 = 0 then blkSpp hl c else blkSpm hl c
  else
    if k = 0 ∨ k = 1 then blkSTpp hl c
    else if k = 2 then blkSpm hl c
    else if (k - 3) % 2 = 0 then blkSpp hl c else blkSpm hl c

def rightSBlock {l : Nat} (hl : 0 < l) (m k c : Nat) : Block l :=
  if m % 2 = 1 then
    if k % 2 = 0 then blkSmp hl c else blkSmm hl c
  else
    if k = 0 ∨ k = 1 then blkSTmp hl c
    else if k = 2 then blkSmm hl c
    else if (k - 3) % 2 = 0 then blkSmp hl c else blkSmm hl c

/-- Look up the `2×2` block at ring position `(br, bc)` on the boundary of an `(m+2) × (m+2)` block grid. -/
def ringBlock {l : Nat} (hl : 0 < l) {m : Nat} (hm : 3 ≤ m)
    (rStarts sStarts : Fin (2 * m + 2) → Nat) (br bc : Nat) : Block l :=
  if br = 0 then
    if bc = 0 then blkSpp hl (sStarts ⟨0, by omega⟩)
    else if hbc : bc ≤ m then blkRPlus hl (rStarts ⟨bc - 1, by omega⟩)
    else blkSmp hl (sStarts ⟨1, by omega⟩)
  else if hbr : br ≤ m then
    if bc = 0 then
      if br = 1 then blkRTPlus hl (rStarts ⟨2 * m, by omega⟩)
      else leftSBlock hl m (br - 2) (sStarts ⟨4 + (br - 2), by omega⟩)
    else
      if br = 1 then blkRTMinus hl (rStarts ⟨2 * m + 1, by omega⟩)
      else rightSBlock hl m (br - 2) (sStarts ⟨m + 3 + (br - 2), by omega⟩)
  else
    if bc = 0 then blkSpm hl (sStarts ⟨2, by omega⟩)
    else if hbc : bc ≤ m then blkRMinus hl (rStarts ⟨m + (bc - 1), by omega⟩)
    else blkSmm hl (sStarts ⟨3, by omega⟩)

/-- One-step concentric ring expansion from `2*m × 2*m` to `2*(m+2) × 2*(m+2)`. -/
def addRing {l : Nat} (hl : 0 < l) {m : Nat} (hm : 3 ≤ m)
    (inner : Fin (2 * m) → Fin (2 * m) → Dihedral l)
    (rStarts sStarts : Fin (2 * m + 2) → Nat)
    (i j : Fin (2 * (m + 2))) : Dihedral l :=
  if hi : 2 ≤ i.val ∧ i.val < 2 * m + 2 then
    if hj : 2 ≤ j.val ∧ j.val < 2 * m + 2 then
      inner ⟨i.val - 2, by omega⟩ ⟨j.val - 2, by omega⟩
    else
      ringBlock hl hm rStarts sStarts (i.val / 2) (j.val / 2)
        ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩
  else
    ringBlock hl hm rStarts sStarts (i.val / 2) (j.val / 2)
      ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩

/-! ## Row, Column, and Diagonal Product Preservation -/

private theorem leftRight_row_cancel {l : Nat} (hl : 0 < l) (m k c1 c2 : Nat) (dr : Fin 2) :
    (leftSBlock hl m k c1 dr ⟨0, by omega⟩ * leftSBlock hl m k c1 dr ⟨1, by omega⟩) *
    (rightSBlock hl m k c2 dr ⟨0, by omega⟩ * rightSBlock hl m k c2 dr ⟨1, by omega⟩) =
    one hl := by
  have hdr : dr = ⟨0, by omega⟩ ∨ dr = ⟨1, by omega⟩ := by
    rcases dr with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · left; simp
    · right; simp
  unfold leftSBlock rightSBlock
  by_cases hm : m % 2 = 1
  · simp only [hm, ↓reduceIte]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      rcases hdr with rfl | rfl
      · rw [blkSpp_row0, blkSmp_row0, rot_mul_rot]; simp [rot_zero]
      · rw [blkSpp_row1, blkSmp_row1, rot_mul_rot]; simp [rot_zero]
    · simp only [hk, ↓reduceIte]
      rcases hdr with rfl | rfl
      · rw [blkSpm_row0, blkSmm_row0, rot_mul_rot]; simp [rot_zero]
      · rw [blkSpm_row1, blkSmm_row1, rot_mul_rot]; simp [rot_zero]
  · simp only [hm, ↓reduceIte]
    by_cases hk01 : k = 0 ∨ k = 1
    · simp only [hk01, ↓reduceIte]
      rcases hdr with rfl | rfl
      · rw [blkSTpp_row0, blkSTmp_row0, rot_mul_rot]; simp [rot_zero]
      · rw [blkSTpp_row1, blkSTmp_row1, rot_mul_rot]; simp [rot_zero]
    · simp only [hk01, ↓reduceIte]
      by_cases hk2 : k = 2
      · simp only [hk2, ↓reduceIte]
        rcases hdr with rfl | rfl
        · rw [blkSpm_row0, blkSmm_row0, rot_mul_rot]; simp [rot_zero]
        · rw [blkSpm_row1, blkSmm_row1, rot_mul_rot]; simp [rot_zero]
      · simp only [hk2, ↓reduceIte]
        by_cases hk3 : (k - 3) % 2 = 0
        · simp only [hk3, ↓reduceIte]
          rcases hdr with rfl | rfl
          · rw [blkSpp_row0, blkSmp_row0, rot_mul_rot]; simp [rot_zero]
          · rw [blkSpp_row1, blkSmp_row1, rot_mul_rot]; simp [rot_zero]
        · simp only [hk3, ↓reduceIte]
          rcases hdr with rfl | rfl
          · rw [blkSpm_row0, blkSmm_row0, rot_mul_rot]; simp [rot_zero]
          · rw [blkSpm_row1, blkSmm_row1, rot_mul_rot]; simp [rot_zero]

/-- The column-product exponent of `leftSBlock` (and identically `rightSBlock`) at index `k`. -/
private def sColExp (m k : Nat) : Int :=
  if m % 2 = 1 then
    if k % 2 = 0 then 2 else -2
  else
    if k = 0 ∨ k = 1 then 1
    else if k = 2 then -2
    else if (k - 3) % 2 = 0 then 2 else -2

private theorem leftSBlock_col {l : Nat} (hl : 0 < l) (m k c : Nat) (dc : Fin 2) :
    leftSBlock hl m k c ⟨1, by omega⟩ dc * leftSBlock hl m k c ⟨0, by omega⟩ dc =
      rot hl (sColExp m k) := by
  have hdc : dc = ⟨0, by omega⟩ ∨ dc = ⟨1, by omega⟩ := by
    rcases dc with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · left; simp
    · right; simp
  unfold leftSBlock sColExp
  by_cases hm : m % 2 = 1
  · simp only [hm, ↓reduceIte]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      rcases hdc with rfl | rfl
      · exact blkSpp_col0 hl c
      · exact blkSpp_col1 hl c
    · simp only [hk, ↓reduceIte]
      rcases hdc with rfl | rfl
      · exact blkSpm_col0 hl c
      · exact blkSpm_col1 hl c
  · simp only [hm, ↓reduceIte]
    by_cases hk01 : k = 0 ∨ k = 1
    · simp only [hk01, ↓reduceIte]
      rcases hdc with rfl | rfl
      · exact blkSTpp_col0 hl c
      · exact blkSTpp_col1 hl c
    · simp only [hk01, ↓reduceIte]
      by_cases hk2 : k = 2
      · simp only [hk2, ↓reduceIte]
        rcases hdc with rfl | rfl
        · exact blkSpm_col0 hl c
        · exact blkSpm_col1 hl c
      · simp only [hk2, ↓reduceIte]
        by_cases hk3 : (k - 3) % 2 = 0
        · simp only [hk3, ↓reduceIte]
          rcases hdc with rfl | rfl
          · exact blkSpp_col0 hl c
          · exact blkSpp_col1 hl c
        · simp only [hk3, ↓reduceIte]
          rcases hdc with rfl | rfl
          · exact blkSpm_col0 hl c
          · exact blkSpm_col1 hl c

private theorem rightSBlock_col {l : Nat} (hl : 0 < l) (m k c : Nat) (dc : Fin 2) :
    rightSBlock hl m k c ⟨1, by omega⟩ dc * rightSBlock hl m k c ⟨0, by omega⟩ dc =
      rot hl (sColExp m k) := by
  have hdc : dc = ⟨0, by omega⟩ ∨ dc = ⟨1, by omega⟩ := by
    rcases dc with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1) with rfl | rfl
    · left; simp
    · right; simp
  unfold rightSBlock sColExp
  by_cases hm : m % 2 = 1
  · simp only [hm, ↓reduceIte]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]
      rcases hdc with rfl | rfl
      · exact blkSmp_col0 hl c
      · exact blkSmp_col1 hl c
    · simp only [hk, ↓reduceIte]
      rcases hdc with rfl | rfl
      · exact blkSmm_col0 hl c
      · exact blkSmm_col1 hl c
  · simp only [hm, ↓reduceIte]
    by_cases hk01 : k = 0 ∨ k = 1
    · simp only [hk01, ↓reduceIte]
      rcases hdc with rfl | rfl
      · exact blkSTmp_col0 hl c
      · exact blkSTmp_col1 hl c
    · simp only [hk01, ↓reduceIte]
      by_cases hk2 : k = 2
      · simp only [hk2, ↓reduceIte]
        rcases hdc with rfl | rfl
        · exact blkSmm_col0 hl c
        · exact blkSmm_col1 hl c
      · simp only [hk2, ↓reduceIte]
        by_cases hk3 : (k - 3) % 2 = 0
        · simp only [hk3, ↓reduceIte]
          rcases hdc with rfl | rfl
          · exact blkSmp_col0 hl c
          · exact blkSmp_col1 hl c
        · simp only [hk3, ↓reduceIte]
          rcases hdc with rfl | rfl
          · exact blkSmm_col0 hl c
          · exact blkSmm_col1 hl c

/-- For every `m ≥ 3`, the sum of `sColExp m (m - 2 - t)` for `t = 0 .. m - 2` is `0`. -/
private theorem sum_sColExp_rev_zero {m : Nat} (hm : 3 ≤ m) :
    ((List.finRange (m - 1)).map (fun t => sColExp m (m - 2 - t.val))).foldl (· + ·) 0 = 0 := by
  have hfold_rev : ∀ (xs : List Int), xs.reverse.foldl (· + ·) 0 = xs.foldl (· + ·) 0 := by
    intro xs
    have hshift : ∀ (a : Int) (ys : List Int), ys.foldl (· + ·) a = a + ys.foldl (· + ·) 0 := by
      intro a ys
      induction ys generalizing a with
      | nil => simp
      | cons y ys ih => simp only [List.foldl_cons]; rw [ih (a + y), ih (0 + y)]; omega
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      simp only [List.foldl_cons]
      rw [hshift (0 + x)]
      omega
  -- First show forward sum is 0, and note reverse equals forward!
  have hrev_eq : ((List.finRange (m - 1)).map (fun t => sColExp m (m - 2 - t.val))) =
      ((List.finRange (m - 1)).map (fun t => sColExp m t.val)).reverse := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange, List.length_map,
        List.length_finRange]
      congr 1
  rw [hrev_eq, hfold_rev]
  have hshift : ∀ (a : Int) (ys : List Int), ys.foldl (· + ·) a = a + ys.foldl (· + ·) 0 := by
    intro a ys
    induction ys generalizing a with
    | nil => simp
    | cons y ys ih => simp only [List.foldl_cons]; rw [ih (a + y), ih (0 + y)]; omega
  by_cases hodd : m % 2 = 1
  · have heq : m - 1 = 2 * ((m - 1) / 2) := by omega
    rw [heq]
    have hmap : (List.finRange (2 * ((m - 1) / 2))).map (fun t => sColExp m t.val) =
        (List.finRange (2 * ((m - 1) / 2))).map (fun k => if k.val % 2 = 0 then (2 : Int) else -2) := by
      congr 1; funext t; unfold sColExp; simp [hodd]
    rw [hmap]
    exact foldl_alt2_zero ((m - 1) / 2)
  · -- m ≥ 4 even: m - 1 = 3 + 2 * p where p = (m - 4) / 2
    have hm4 : 4 ≤ m := by omega
    have heq : m - 1 = (2 * ((m - 4) / 2)) + 3 := by omega
    rw [heq]
    rw [show 2 * ((m - 4) / 2) + 3 = (2 * ((m - 4) / 2) + 2) + 1 by omega, finRange_succ_eq, List.map_cons, List.map_map]
    rw [show 2 * ((m - 4) / 2) + 2 = (2 * ((m - 4) / 2) + 1) + 1 by omega, finRange_succ_eq, List.map_cons, List.map_map]
    rw [finRange_succ_eq, List.map_cons, List.map_map]
    simp only [List.foldl_cons, Function.comp_apply, Fin.val_succ]
    have hs0 : sColExp m 0 = 1 := by unfold sColExp; simp [hodd]
    have hs1 : sColExp m 1 = 1 := by unfold sColExp; simp [hodd]
    have hs2 : sColExp m 2 = -2 := by unfold sColExp; simp [hodd]
    simp only [hs0, hs1, hs2]
    have hmap : (List.finRange (2 * ((m - 4) / 2))).map ((((fun t => sColExp m t.val) ∘ Fin.succ) ∘ Fin.succ) ∘ Fin.succ) =
        (List.finRange (2 * ((m - 4) / 2))).map (fun k => if k.val % 2 = 0 then (2 : Int) else -2) := by
      congr 1; funext x
      simp only [Function.comp_apply, Fin.val_succ]
      unfold sColExp
      have hne2 : ¬ (x.val + 1 + 1 + 1 = 2) := by omega
      have hsub : x.val + 1 + 1 + 1 - 3 = x.val := by omega
      simp [hodd, hne2, hsub]
    rw [hmap, hshift]
    have hz := foldl_alt2_zero ((m - 4) / 2)
    omega

/-- Row preservation for `addRing`. -/
theorem addRing_rows {l : Nat} (hl : 0 < l) {m : Nat} (hm : 3 ≤ m)
    (inner : Fin (2 * m) → Fin (2 * m) → Dihedral l)
    (hInner : ∀ i : Fin (2 * m), listProd hl (rowList inner i) = one hl)
    (rStarts sStarts : Fin (2 * m + 2) → Nat)
    (i : Fin (2 * (m + 2))) :
    listProd hl (rowList (addRing hl hm inner rStarts sStarts) i) = one hl := by
  unfold rowList
  rw [listProd_border_split hl (fun j => addRing hl hm inner rStarts sStarts i j)]
  by_cases hi : 2 ≤ i.val ∧ i.val < 2 * m + 2
  · -- Interior row: left block * (inner row = one) * right block = one!
    have hmid : listProd hl ((List.finRange (2 * m)).map
        (fun t => addRing hl hm inner rStarts sStarts i ⟨t.val + 2, by omega⟩)) = one hl := by
      have hEq : (List.finRange (2 * m)).map
          (fun t => addRing hl hm inner rStarts sStarts i ⟨t.val + 2, by omega⟩) =
          rowList inner ⟨i.val - 2, by omega⟩ := by
        unfold rowList
        congr 1; funext t
        unfold addRing
        have ht : 2 ≤ t.val + 2 ∧ t.val + 2 < 2 * m + 2 := by omega
        simp only [hi, ht, and_self, ↓reduceDIte]
        exact congrArg (inner ⟨i.val - 2, by omega⟩) (Fin.ext (by dsimp; omega))
      rw [hEq]
      exact hInner ⟨i.val - 2, by omega⟩
    rw [hmid, mul_one]
    have hL0 : addRing hl hm inner rStarts sStarts i ⟨0, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) 0 ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩ := by
      unfold addRing
      have h0 : ¬ (2 ≤ 0 ∧ 0 < 2 * m + 2) := by omega
      rw [dite_eq_left hi, dite_eq_right h0]; simp
    have hL1 : addRing hl hm inner rStarts sStarts i ⟨1, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) 0 ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩ := by
      unfold addRing
      have h1 : ¬ (2 ≤ 1 ∧ 1 < 2 * m + 2) := by omega
      rw [dite_eq_left hi, dite_eq_right h1]; simp
    have hR0 : addRing hl hm inner rStarts sStarts i ⟨2 * m + 2, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) (m + 1) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩ := by
      unfold addRing
      have h2 : ¬ (2 ≤ 2 * m + 2 ∧ 2 * m + 2 < 2 * m + 2) := by omega
      rw [dite_eq_left hi, dite_eq_right h2]
      have hd : (2 * m + 2) / 2 = m + 1 := by omega
      have hmd : (2 * m + 2) % 2 = 0 := by omega
      simp only [hd, hmd]
    have hR1 : addRing hl hm inner rStarts sStarts i ⟨2 * m + 3, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) (m + 1) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩ := by
      unfold addRing
      have h3 : ¬ (2 ≤ 2 * m + 3 ∧ 2 * m + 3 < 2 * m + 2) := by omega
      rw [dite_eq_left hi, dite_eq_right h3]
      have hd : (2 * m + 3) / 2 = m + 1 := by omega
      have hmd : (2 * m + 3) % 2 = 1 := by omega
      simp only [hd, hmd]
    rw [hL0, hL1, hR0, hR1]
    have hbr0 : i.val / 2 ≠ 0 := by omega
    have hbrle : i.val / 2 ≤ m := by omega
    have hm1ne0 : m + 1 ≠ 0 := by omega
    unfold ringBlock
    simp only [hbr0, hbrle, hm1ne0, ↓reduceIte, ↓reduceDIte]
    by_cases hbr1 : i.val / 2 = 1
    · simp only [hbr1, ↓reduceIte]
      rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hr0 | hr1
      · simp only [hr0]
        rw [blkRTPlus_row0, blkRTMinus_row0, rot_mul_rot]; simp [rot_zero]
      · simp only [hr1]
        rw [blkRTPlus_row1, blkRTMinus_row1, rot_mul_rot]; simp [rot_zero]
    · simp only [hbr1, ↓reduceIte]
      exact leftRight_row_cancel hl m (i.val / 2 - 2) _ _ ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩
  · -- Top border rows (i < 2) or bottom border rows (i ≥ 2m + 2)
    have hmid : listProd hl ((List.finRange (2 * m)).map
        (fun t => addRing hl hm inner rStarts sStarts i ⟨t.val + 2, by omega⟩)) = one hl := by
      apply listProd_pairs_zero hl
      intro j
      have h0 : addRing hl hm inner rStarts sStarts i ⟨2 * j.val + 2, by omega⟩ =
          ringBlock hl hm rStarts sStarts (i.val / 2) (j.val + 1) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩ := by
        unfold addRing; simp only [hi, ↓reduceDIte]
        have hd : (2 * j.val + 2) / 2 = j.val + 1 := by omega
        have hmd : (2 * j.val + 2) % 2 = 0 := by omega
        simp only [hd, hmd]
      have h1 : addRing hl hm inner rStarts sStarts i ⟨2 * j.val + 1 + 2, by omega⟩ =
          ringBlock hl hm rStarts sStarts (i.val / 2) (j.val + 1) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩ := by
        unfold addRing; simp only [hi, ↓reduceDIte]
        have hd : (2 * j.val + 1 + 2) / 2 = j.val + 1 := by omega
        have hmd : (2 * j.val + 1 + 2) % 2 = 1 := by omega
        simp only [hd, hmd]
      rw [h0, h1]
      have hjne0 : j.val + 1 ≠ 0 := by omega
      have hjle : j.val + 1 ≤ m := by omega
      rcases (by omega : i.val / 2 = 0 ∨ ¬ (i.val / 2 ≤ m)) with htop | hbot
      · unfold ringBlock; simp only [htop, hjne0, hjle, ↓reduceIte, ↓reduceDIte]
        rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hr0 | hr1
        · simp only [hr0]; exact blkRPlus_row0 hl _
        · simp only [hr1]; exact blkRPlus_row1 hl _
      · have hne0 : i.val / 2 ≠ 0 := by omega
        unfold ringBlock; simp only [hne0, hbot, hjne0, hjle, ↓reduceIte, ↓reduceDIte]
        rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hr0 | hr1
        · simp only [hr0]; exact blkRMinus_row0 hl _
        · simp only [hr1]; exact blkRMinus_row1 hl _
    rw [hmid, mul_one]
    have hL0 : addRing hl hm inner rStarts sStarts i ⟨0, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) 0 ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩ := by
      unfold addRing; simp only [hi, ↓reduceDIte]
    have hL1 : addRing hl hm inner rStarts sStarts i ⟨1, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) 0 ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩ := by
      unfold addRing; simp only [hi, ↓reduceDIte]
    have hR0 : addRing hl hm inner rStarts sStarts i ⟨2 * m + 2, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) (m + 1) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨0, by omega⟩ := by
      unfold addRing; simp only [hi, ↓reduceDIte]
      have hd : (2 * m + 2) / 2 = m + 1 := by omega
      have hmd : (2 * m + 2) % 2 = 0 := by omega
      simp only [hd, hmd]
    have hR1 : addRing hl hm inner rStarts sStarts i ⟨2 * m + 3, by omega⟩ =
        ringBlock hl hm rStarts sStarts (i.val / 2) (m + 1) ⟨i.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨1, by omega⟩ := by
      unfold addRing; simp only [hi, ↓reduceDIte]
      have hd : (2 * m + 3) / 2 = m + 1 := by omega
      have hmd : (2 * m + 3) % 2 = 1 := by omega
      simp only [hd, hmd]
    rw [hL0, hL1, hR0, hR1]
    have hm1ne0 : m + 1 ≠ 0 := by omega
    have hm1gt : ¬ (m + 1 ≤ m) := by omega
    rcases (by omega : i.val / 2 = 0 ∨ ¬ (i.val / 2 ≤ m)) with htop | hbot
    · unfold ringBlock; simp only [htop, hm1ne0, hm1gt, ↓reduceIte, ↓reduceDIte]
      rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hr0 | hr1
      · simp only [hr0]; rw [blkSpp_row0, blkSmp_row0, rot_mul_rot]; simp [rot_zero]
      · simp only [hr1]; rw [blkSpp_row1, blkSmp_row1, rot_mul_rot]; simp [rot_zero]
    · have hne0 : i.val / 2 ≠ 0 := by omega
      unfold ringBlock; simp only [hne0, hbot, hm1ne0, hm1gt, ↓reduceIte, ↓reduceDIte]
      rcases (by omega : i.val % 2 = 0 ∨ i.val % 2 = 1) with hr0 | hr1
      · simp only [hr0]; rw [blkSpm_row0, blkSmm_row0, rot_mul_rot]; simp [rot_zero]
      · simp only [hr1]; rw [blkSpm_row1, blkSmm_row1, rot_mul_rot]; simp [rot_zero]

/-- Column (bottom-to-top) preservation for `addRing`. -/
theorem addRing_cols {l : Nat} (hl : 0 < l) {m : Nat} (hm : 3 ≤ m)
    (inner : Fin (2 * m) → Fin (2 * m) → Dihedral l)
    (hInner : ∀ j : Fin (2 * m), listProd hl (colListBT inner j) = one hl)
    (rStarts sStarts : Fin (2 * m + 2) → Nat)
    (j : Fin (2 * (m + 2))) :
    listProd hl (colListBT (addRing hl hm inner rStarts sStarts) j) = one hl := by
  unfold colListBT
  rw [listProd_border_split hl (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - t.val, by omega⟩ j)]
  by_cases hj : 2 ≤ j.val ∧ j.val < 2 * m + 2
  · -- Interior column: bottom block (RMinus) * (inner col = one) * top block (RPlus) = one!
    have hmid : listProd hl ((List.finRange (2 * m)).map
        (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ j)) = one hl := by
      have hEq : (List.finRange (2 * m)).map
          (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ j) =
          colListBT inner ⟨j.val - 2, by omega⟩ := by
        unfold colListBT
        congr 1; funext t
        unfold addRing
        have ht : 2 ≤ 2 * (m + 2) - 1 - (t.val + 2) ∧ 2 * (m + 2) - 1 - (t.val + 2) < 2 * m + 2 := by omega
        simp only [ht, hj, and_self, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      rw [hEq]
      exact hInner ⟨j.val - 2, by omega⟩
    rw [hmid, mul_one]
    have hB0 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - 0, by omega⟩ j =
        ringBlock hl hm rStarts sStarts (m + 1) (j.val / 2) ⟨1, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - 0 ∧ 2 * (m + 2) - 1 - 0 < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - 0) / 2 = m + 1 := by omega
      have hmd : (2 * (m + 2) - 1 - 0) % 2 = 1 := by omega
      simp only [hd, hmd]
    have hB1 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - 1, by omega⟩ j =
        ringBlock hl hm rStarts sStarts (m + 1) (j.val / 2) ⟨0, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - 1 ∧ 2 * (m + 2) - 1 - 1 < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - 1) / 2 = m + 1 := by omega
      have hmd : (2 * (m + 2) - 1 - 1) % 2 = 0 := by omega
      simp only [hd, hmd]
    have hT0 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * m + 2), by omega⟩ j =
        ringBlock hl hm rStarts sStarts 0 (j.val / 2) ⟨1, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - (2 * m + 2) ∧ 2 * (m + 2) - 1 - (2 * m + 2) < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - (2 * m + 2)) / 2 = 0 := by omega
      have hmd : (2 * (m + 2) - 1 - (2 * m + 2)) % 2 = 1 := by omega
      simp only [hd, hmd]
    have hT1 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * m + 3), by omega⟩ j =
        ringBlock hl hm rStarts sStarts 0 (j.val / 2) ⟨0, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - (2 * m + 3) ∧ 2 * (m + 2) - 1 - (2 * m + 3) < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - (2 * m + 3)) / 2 = 0 := by omega
      have hmd : (2 * (m + 2) - 1 - (2 * m + 3)) % 2 = 0 := by omega
      simp only [hd, hmd]
    rw [hB0, hB1, hT0, hT1]
    have hbc0 : j.val / 2 ≠ 0 := by omega
    have hbcle : j.val / 2 ≤ m := by omega
    have hm1ne0 : m + 1 ≠ 0 := by omega
    have hm1gt : ¬ (m + 1 ≤ m) := by omega
    unfold ringBlock
    simp only [hm1ne0, hm1gt, hbc0, hbcle, ↓reduceIte, ↓reduceDIte]
    rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with hc0 | hc1
    · simp only [hc0]; rw [blkRMinus_col0, blkRPlus_col0, rot_mul_rot]; simp [rot_zero]
    · simp only [hc1]; rw [blkRMinus_col1, blkRPlus_col1, rot_mul_rot]; simp [rot_zero]
  · -- Left border cols (j < 2) or right border cols (j ≥ 2m + 2)
    -- Middle `2 * m` entries: first `2 * (m - 1)` are S-blocks (summing to 0), last `2` are RT-block (0)!
    have hmid : listProd hl ((List.finRange (2 * m)).map
        (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ j)) = one hl := by
      have hsplit_m : (List.finRange (2 * m)).map
          (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ j) =
          ((List.finRange (2 * (m - 1))).map
            (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ j)) ++
          [addRing hl hm inner rStarts sStarts ⟨3, by omega⟩ j,
           addRing hl hm inner rStarts sStarts ⟨2, by omega⟩ j] := by
        rw [map_finRange_eq_of_eq (show 2 * m = 2 * (m - 1) + 2 by omega)
              (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ j)
              (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ j)
              (fun _ _ => rfl)]
        rw [finRange_succ_last (2 * (m - 1) + 1), List.map_append, List.map_map, List.map_singleton]
        rw [finRange_succ_last (2 * (m - 1)), List.map_append, List.map_map, List.map_singleton]
        simp only [List.append_assoc, List.singleton_append]
        congr 1
        congr 1
        · exact congrArg (fun x => addRing hl hm inner rStarts sStarts x j) (Fin.ext (by dsimp; omega))
        · exact congrArg (fun x => [addRing hl hm inner rStarts sStarts x j]) (Fin.ext (by dsimp; omega))
      rw [hsplit_m, listProd_append, listProd_two]
      -- Last 2 entries are block-row 1 (RTPlus / RTMinus), whose col product is `rot hl 0`!
      have hRT : addRing hl hm inner rStarts sStarts ⟨3, by omega⟩ j *
                 addRing hl hm inner rStarts sStarts ⟨2, by omega⟩ j = one hl := by
        have h3 : addRing hl hm inner rStarts sStarts ⟨3, by omega⟩ j =
            ringBlock hl hm rStarts sStarts 1 (j.val / 2) ⟨1, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
          unfold addRing
          have h3i : 2 ≤ 3 ∧ 3 < 2 * m + 2 := by omega
          rw [dite_eq_left h3i, dite_eq_right hj]; simp
        have h2 : addRing hl hm inner rStarts sStarts ⟨2, by omega⟩ j =
            ringBlock hl hm rStarts sStarts 1 (j.val / 2) ⟨0, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
          unfold addRing
          have h2i : 2 ≤ 2 ∧ 2 < 2 * m + 2 := by omega
          rw [dite_eq_left h2i, dite_eq_right hj]; simp
        rw [h3, h2]
        have h1ne0 : (1 : Nat) ≠ 0 := by omega
        have h1le : (1 : Nat) ≤ m := by omega
        unfold ringBlock
        simp only [h1ne0, h1le, ↓reduceIte, ↓reduceDIte]
        rcases (by omega : j.val / 2 = 0 ∨ j.val / 2 ≠ 0) with hjl | hjr
        · simp only [hjl, ↓reduceIte]
          rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with hc0 | hc1
          · simp only [hc0]; rw [blkRTPlus_col0, rot_zero]
          · simp only [hc1]; rw [blkRTPlus_col1, rot_zero]
        · simp only [hjr, ↓reduceIte]
          rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with hc0 | hc1
          · simp only [hc0]; rw [blkRTMinus_col0, rot_zero]
          · simp only [hc1]; rw [blkRTMinus_col1, rot_zero]
      rw [hRT, mul_one]
      -- First `2 * (m - 1)` entries are the S-blocks at block-rows `m, m-1, ..., 2`!
      rw [listProd_pairs_rot hl _ (fun t => sColExp m (m - 2 - t.val))]
      · rw [sum_sColExp_rev_zero hm, rot_zero]
      · intro t
        have h0 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * t.val + 2), by omega⟩ j =
            ringBlock hl hm rStarts sStarts (m - t.val) (j.val / 2) ⟨1, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
          unfold addRing
          have hi0 : 2 ≤ 2 * (m + 2) - 1 - (2 * t.val + 2) ∧ 2 * (m + 2) - 1 - (2 * t.val + 2) < 2 * m + 2 := by omega
          rw [dite_eq_left hi0, dite_eq_right hj]
          have hd : (2 * (m + 2) - 1 - (2 * t.val + 2)) / 2 = m - t.val := by omega
          have hmd : (2 * (m + 2) - 1 - (2 * t.val + 2)) % 2 = 1 := by omega
          simp only [hd, hmd]
        have h1 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * t.val + 1 + 2), by omega⟩ j =
            ringBlock hl hm rStarts sStarts (m - t.val) (j.val / 2) ⟨0, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
          unfold addRing
          have hi1 : 2 ≤ 2 * (m + 2) - 1 - (2 * t.val + 1 + 2) ∧ 2 * (m + 2) - 1 - (2 * t.val + 1 + 2) < 2 * m + 2 := by omega
          rw [dite_eq_left hi1, dite_eq_right hj]
          have hd : (2 * (m + 2) - 1 - (2 * t.val + 1 + 2)) / 2 = m - t.val := by omega
          have hmd : (2 * (m + 2) - 1 - (2 * t.val + 1 + 2)) % 2 = 0 := by omega
          simp only [hd, hmd]
        rw [h0, h1]
        have hne0 : m - t.val ≠ 0 := by omega
        have hle : m - t.val ≤ m := by omega
        have hne1 : m - t.val ≠ 1 := by omega
        have hsub : m - t.val - 2 = m - 2 - t.val := by omega
        unfold ringBlock
        simp only [hne0, hle, hne1, ↓reduceIte, ↓reduceDIte, hsub]
        by_cases hjl : j.val / 2 = 0
        · simp only [hjl, ↓reduceIte]; exact leftSBlock_col hl m _ _ _
        · simp only [hjl, ↓reduceIte]; exact rightSBlock_col hl m _ _ _
    rw [hmid, mul_one]
    -- Corner cancellation: bottom corner (-2) * top corner (+2) = one!
    have hB0 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - 0, by omega⟩ j =
        ringBlock hl hm rStarts sStarts (m + 1) (j.val / 2) ⟨1, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - 0 ∧ 2 * (m + 2) - 1 - 0 < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - 0) / 2 = m + 1 := by omega
      have hmd : (2 * (m + 2) - 1 - 0) % 2 = 1 := by omega
      simp only [hd, hmd]
    have hB1 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - 1, by omega⟩ j =
        ringBlock hl hm rStarts sStarts (m + 1) (j.val / 2) ⟨0, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - 1 ∧ 2 * (m + 2) - 1 - 1 < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - 1) / 2 = m + 1 := by omega
      have hmd : (2 * (m + 2) - 1 - 1) % 2 = 0 := by omega
      simp only [hd, hmd]
    have hT0 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * m + 2), by omega⟩ j =
        ringBlock hl hm rStarts sStarts 0 (j.val / 2) ⟨1, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - (2 * m + 2) ∧ 2 * (m + 2) - 1 - (2 * m + 2) < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - (2 * m + 2)) / 2 = 0 := by omega
      have hmd : (2 * (m + 2) - 1 - (2 * m + 2)) % 2 = 1 := by omega
      simp only [hd, hmd]
    have hT1 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * m + 3), by omega⟩ j =
        ringBlock hl hm rStarts sStarts 0 (j.val / 2) ⟨0, by omega⟩ ⟨j.val % 2, Nat.mod_lt _ (by omega)⟩ := by
      unfold addRing
      have hnot : ¬ (2 ≤ 2 * (m + 2) - 1 - (2 * m + 3) ∧ 2 * (m + 2) - 1 - (2 * m + 3) < 2 * m + 2) := by omega
      simp only [hnot, ↓reduceDIte]
      have hd : (2 * (m + 2) - 1 - (2 * m + 3)) / 2 = 0 := by omega
      have hmd : (2 * (m + 2) - 1 - (2 * m + 3)) % 2 = 0 := by omega
      simp only [hd, hmd]
    rw [hB0, hB1, hT0, hT1]
    have hm1ne0 : m + 1 ≠ 0 := by omega
    have hm1gt : ¬ (m + 1 ≤ m) := by omega
    rcases (by omega : j.val / 2 = 0 ∨ ¬ (j.val / 2 ≤ m)) with hjl | hjr
    · unfold ringBlock; simp only [hm1ne0, hm1gt, hjl, ↓reduceIte, ↓reduceDIte]
      rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with hc0 | hc1
      · simp only [hc0]; rw [blkSpm_col0, blkSpp_col0, rot_mul_rot]; simp [rot_zero]
      · simp only [hc1]; rw [blkSpm_col1, blkSpp_col1, rot_mul_rot]; simp [rot_zero]
    · have hne0 : j.val / 2 ≠ 0 := by omega
      unfold ringBlock; simp only [hm1ne0, hm1gt, hne0, hjr, ↓reduceIte, ↓reduceDIte]
      rcases (by omega : j.val % 2 = 0 ∨ j.val % 2 = 1) with hc0 | hc1
      · simp only [hc0]; rw [blkSmm_col0, blkSmp_col0, rot_mul_rot]; simp [rot_zero]
      · simp only [hc1]; rw [blkSmm_col1, blkSmp_col1, rot_mul_rot]; simp [rot_zero]

/-- Main diagonal preservation for `addRing`. -/
theorem addRing_mainDiag {l : Nat} (hl : 0 < l) {m : Nat} (hm : 3 ≤ m)
    (inner : Fin (2 * m) → Fin (2 * m) → Dihedral l)
    (hInner : listProd hl (mainDiagList inner) = one hl)
    (rStarts sStarts : Fin (2 * m + 2) → Nat) :
    listProd hl (mainDiagList (addRing hl hm inner rStarts sStarts)) = one hl := by
  unfold mainDiagList
  rw [listProd_border_split hl (fun t => addRing hl hm inner rStarts sStarts t t)]
  have hmid : listProd hl ((List.finRange (2 * m)).map
      (fun t => addRing hl hm inner rStarts sStarts ⟨t.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩)) = one hl := by
    have hEq : (List.finRange (2 * m)).map
        (fun t => addRing hl hm inner rStarts sStarts ⟨t.val + 2, by omega⟩ ⟨t.val + 2, by omega⟩) =
        mainDiagList inner := by
      unfold mainDiagList
      congr 1; funext t
      unfold addRing
      have ht : 2 ≤ t.val + 2 ∧ t.val + 2 < 2 * m + 2 := by omega
      simp only [ht, and_self, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    rw [hEq]; exact hInner
  rw [hmid, mul_one]
  have hTL0 : addRing hl hm inner rStarts sStarts ⟨0, by omega⟩ ⟨0, by omega⟩ =
      blkSpp hl (sStarts ⟨0, by omega⟩) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    unfold addRing ringBlock; simp
  have hTL1 : addRing hl hm inner rStarts sStarts ⟨1, by omega⟩ ⟨1, by omega⟩ =
      blkSpp hl (sStarts ⟨0, by omega⟩) ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    unfold addRing ringBlock; simp
  have hBR0 : addRing hl hm inner rStarts sStarts ⟨2 * m + 2, by omega⟩ ⟨2 * m + 2, by omega⟩ =
      blkSmm hl (sStarts ⟨3, by omega⟩) ⟨0, by omega⟩ ⟨0, by omega⟩ := by
    unfold addRing
    have hn : ¬ (2 ≤ 2 * m + 2 ∧ 2 * m + 2 < 2 * m + 2) := by omega
    simp only [hn, ↓reduceDIte]
    have hd : (2 * m + 2) / 2 = m + 1 := by omega
    have hmd : (2 * m + 2) % 2 = 0 := by omega
    simp only [hd, hmd]
    unfold ringBlock
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hBR1 : addRing hl hm inner rStarts sStarts ⟨2 * m + 3, by omega⟩ ⟨2 * m + 3, by omega⟩ =
      blkSmm hl (sStarts ⟨3, by omega⟩) ⟨1, by omega⟩ ⟨1, by omega⟩ := by
    unfold addRing
    have hn : ¬ (2 ≤ 2 * m + 3 ∧ 2 * m + 3 < 2 * m + 2) := by omega
    simp only [hn, ↓reduceDIte]
    have hd : (2 * m + 3) / 2 = m + 1 := by omega
    have hmd : (2 * m + 3) % 2 = 1 := by omega
    simp only [hd, hmd]
    unfold ringBlock
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  rw [hTL0, hTL1, hBR0, hBR1, blkSpp_md, blkSmm_md, rot_mul_rot]
  simp [rot_zero]

/-- Backward diagonal preservation for `addRing`. -/
theorem addRing_antiDiag {l : Nat} (hl : 0 < l) {m : Nat} (hm : 3 ≤ m)
    (inner : Fin (2 * m) → Fin (2 * m) → Dihedral l)
    (hInner : listProd hl (antiDiagList inner) = one hl)
    (rStarts sStarts : Fin (2 * m + 2) → Nat) :
    listProd hl (antiDiagList (addRing hl hm inner rStarts sStarts)) = one hl := by
  unfold antiDiagList
  rw [listProd_border_split hl (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - t.val, by omega⟩ t)]
  have hmid : listProd hl ((List.finRange (2 * m)).map
      (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ ⟨t.val + 2, by omega⟩)) = one hl := by
    have hEq : (List.finRange (2 * m)).map
        (fun t => addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (t.val + 2), by omega⟩ ⟨t.val + 2, by omega⟩) =
        antiDiagList inner := by
      unfold antiDiagList
      congr 1; funext t
      unfold addRing
      have ht1 : 2 ≤ 2 * (m + 2) - 1 - (t.val + 2) ∧ 2 * (m + 2) - 1 - (t.val + 2) < 2 * m + 2 := by omega
      have ht2 : 2 ≤ t.val + 2 ∧ t.val + 2 < 2 * m + 2 := by omega
      simp only [ht1, ht2, and_self, ↓reduceDIte]
      congr 1 <;> exact Fin.ext (by dsimp; omega)
    rw [hEq]; exact hInner
  rw [hmid, mul_one]
  have hBL0 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - 0, by omega⟩ ⟨0, by omega⟩ =
      blkSpm hl (sStarts ⟨2, by omega⟩) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    unfold addRing
    have hn : ¬ (2 ≤ 2 * (m + 2) - 1 - 0 ∧ 2 * (m + 2) - 1 - 0 < 2 * m + 2) := by omega
    simp only [hn, ↓reduceDIte]
    have hd : (2 * (m + 2) - 1 - 0) / 2 = m + 1 := by omega
    have hmd : (2 * (m + 2) - 1 - 0) % 2 = 1 := by omega
    simp only [hd, hmd]
    unfold ringBlock
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hBL1 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - 1, by omega⟩ ⟨1, by omega⟩ =
      blkSpm hl (sStarts ⟨2, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    unfold addRing
    have hn : ¬ (2 ≤ 2 * (m + 2) - 1 - 1 ∧ 2 * (m + 2) - 1 - 1 < 2 * m + 2) := by omega
    simp only [hn, ↓reduceDIte]
    have hd : (2 * (m + 2) - 1 - 1) / 2 = m + 1 := by omega
    have hmd : (2 * (m + 2) - 1 - 1) % 2 = 0 := by omega
    simp only [hd, hmd]
    unfold ringBlock
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hTR0 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * m + 2), by omega⟩ ⟨2 * m + 2, by omega⟩ =
      blkSmp hl (sStarts ⟨1, by omega⟩) ⟨1, by omega⟩ ⟨0, by omega⟩ := by
    unfold addRing
    have hn : ¬ (2 ≤ 2 * (m + 2) - 1 - (2 * m + 2) ∧ 2 * (m + 2) - 1 - (2 * m + 2) < 2 * m + 2) := by omega
    simp only [hn, ↓reduceDIte]
    have hd1 : (2 * (m + 2) - 1 - (2 * m + 2)) / 2 = 0 := by omega
    have hm1 : (2 * (m + 2) - 1 - (2 * m + 2)) % 2 = 1 := by omega
    have hd2 : (2 * m + 2) / 2 = m + 1 := by omega
    have hm2 : (2 * m + 2) % 2 = 0 := by omega
    simp only [hd1, hm1, hd2, hm2]
    unfold ringBlock
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  have hTR1 : addRing hl hm inner rStarts sStarts ⟨2 * (m + 2) - 1 - (2 * m + 3), by omega⟩ ⟨2 * m + 3, by omega⟩ =
      blkSmp hl (sStarts ⟨1, by omega⟩) ⟨0, by omega⟩ ⟨1, by omega⟩ := by
    unfold addRing
    have hn : ¬ (2 ≤ 2 * (m + 2) - 1 - (2 * m + 3) ∧ 2 * (m + 2) - 1 - (2 * m + 3) < 2 * m + 2) := by omega
    simp only [hn, ↓reduceDIte]
    have hd1 : (2 * (m + 2) - 1 - (2 * m + 3)) / 2 = 0 := by omega
    have hm1 : (2 * (m + 2) - 1 - (2 * m + 3)) % 2 = 0 := by omega
    have hd2 : (2 * m + 3) / 2 = m + 1 := by omega
    have hm2 : (2 * m + 3) % 2 = 1 := by omega
    simp only [hd1, hm1, hd2, hm2]
    unfold ringBlock
    have h1 : m + 1 ≠ 0 := by omega
    have h2 : ¬ (m + 1 ≤ m) := by omega
    simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
  rw [hBL0, hBL1, hTR0, hTR1, blkSpm_ad, blkSmp_ad, rot_mul_rot]
  simp [rot_zero]

/-! ## Bijection Preservation for `addRing` -/

/-- An `n × n` array `A` is a bijection onto predicate `P`. -/
def ArrayBijOn (n l : Nat) (A : Fin n → Fin n → Dihedral l) (P : Dihedral l → Prop) : Prop :=
  (∀ i j, P (A i j)) ∧
  (∀ i1 j1 i2 j2, A i1 j1 = A i2 j2 → i1 = i2 ∧ j1 = j2) ∧
  (∀ g, P g → ∃ i j, A i j = g)

/-- The set of elements covered by one ring around an `m × m` block core. -/
def inRing (half m : Nat) (rStarts sStarts : Fin (2 * m + 2) → Nat) (g : Dihedral (2 * half)) : Prop :=
  (∃ k : Fin (2 * m + 2), inRQuad half (rStarts k) g) ∨
  (∃ k : Fin (2 * m + 2), inSQuad (2 * half) (sStarts k) g)

private theorem leftSBlock_bij {l : Nat} (hl : 0 < l) (m k c : Nat) (hc : c + 3 < l) :
    BlockBij (leftSBlock hl m k c) (inSQuad l c) := by
  unfold leftSBlock
  by_cases hm : m % 2 = 1
  · simp only [hm, ↓reduceIte]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]; exact blkSpp_bij hl hc
    · simp only [hk, ↓reduceIte]; exact blkSpm_bij hl hc
  · simp only [hm, ↓reduceIte]
    by_cases hk01 : k = 0 ∨ k = 1
    · simp only [hk01, ↓reduceIte]; exact blkSTpp_bij hl hc
    · simp only [hk01, ↓reduceIte]
      by_cases hk2 : k = 2
      · simp only [hk2, ↓reduceIte]; exact blkSpm_bij hl hc
      · simp only [hk2, ↓reduceIte]
        by_cases hk3 : (k - 3) % 2 = 0
        · simp only [hk3, ↓reduceIte]; exact blkSpp_bij hl hc
        · simp only [hk3, ↓reduceIte]; exact blkSpm_bij hl hc

private theorem rightSBlock_bij {l : Nat} (hl : 0 < l) (m k c : Nat) (hc : c + 3 < l) :
    BlockBij (rightSBlock hl m k c) (inSQuad l c) := by
  unfold rightSBlock
  by_cases hm : m % 2 = 1
  · simp only [hm, ↓reduceIte]
    by_cases hk : k % 2 = 0
    · simp only [hk, ↓reduceIte]; exact blkSmp_bij hl hc
    · simp only [hk, ↓reduceIte]; exact blkSmm_bij hl hc
  · simp only [hm, ↓reduceIte]
    by_cases hk01 : k = 0 ∨ k = 1
    · simp only [hk01, ↓reduceIte]; exact blkSTmp_bij hl hc
    · simp only [hk01, ↓reduceIte]
      by_cases hk2 : k = 2
      · simp only [hk2, ↓reduceIte]; exact blkSmm_bij hl hc
      · simp only [hk2, ↓reduceIte]
        by_cases hk3 : (k - 3) % 2 = 0
        · simp only [hk3, ↓reduceIte]; exact blkSmp_bij hl hc
        · simp only [hk3, ↓reduceIte]; exact blkSmm_bij hl hc

/-- Each boundary block coordinate `(br, bc)` maps to a unique slot in `Sum (Fin (2m+2)) (Fin (2m+2))`. -/
private def ringSlot {m : Nat} (hm : 3 ≤ m) (br bc : Nat) : Sum (Fin (2 * m + 2)) (Fin (2 * m + 2)) :=
  if br = 0 then
    if bc = 0 then Sum.inr ⟨0, by omega⟩
    else if hbc : bc ≤ m then Sum.inl ⟨bc - 1, by omega⟩
    else Sum.inr ⟨1, by omega⟩
  else if hbr : br ≤ m then
    if bc = 0 then
      if br = 1 then Sum.inl ⟨2 * m, by omega⟩
      else Sum.inr ⟨4 + (br - 2), by omega⟩
    else
      if br = 1 then Sum.inl ⟨2 * m + 1, by omega⟩
      else Sum.inr ⟨m + 3 + (br - 2), by omega⟩
  else
    if bc = 0 then Sum.inr ⟨2, by omega⟩
    else if hbc : bc ≤ m then Sum.inl ⟨m + (bc - 1), by omega⟩
    else Sum.inr ⟨3, by omega⟩

private def slotPred (half m : Nat) (rStarts sStarts : Fin (2 * m + 2) → Nat)
    (slot : Sum (Fin (2 * m + 2)) (Fin (2 * m + 2))) (g : Dihedral (2 * half)) : Prop :=
  match slot with
  | Sum.inl k => inRQuad half (rStarts k) g
  | Sum.inr k => inSQuad (2 * half) (sStarts k) g

private theorem ringBlock_bij {half m : Nat} (hl : 0 < 2 * half) (hm : 3 ≤ m)
    (rStarts sStarts : Fin (2 * m + 2) → Nat)
    (hrBnd : ∀ k, 1 ≤ rStarts k ∧ rStarts k + 1 < half)
    (hsBnd : ∀ k, sStarts k + 3 < 2 * half)
    (br bc : Nat) :
    BlockBij (ringBlock hl hm rStarts sStarts br bc)
      (slotPred half m rStarts sStarts (ringSlot hm br bc)) := by
  unfold ringBlock ringSlot slotPred
  by_cases hbr0 : br = 0
  · simp only [hbr0, ↓reduceIte]
    by_cases hbc0 : bc = 0
    · simp only [hbc0, ↓reduceIte]; exact blkSpp_bij hl (hsBnd _)
    · simp only [hbc0, ↓reduceIte]
      by_cases hbcle : bc ≤ m
      · simp only [hbcle, ↓reduceDIte]; exact blkRPlus_bij hl (hrBnd _).1 (hrBnd _).2
      · simp only [hbcle, ↓reduceDIte]; exact blkSmp_bij hl (hsBnd _)
  · simp only [hbr0, ↓reduceIte]
    by_cases hbrle : br ≤ m
    · simp only [hbrle, ↓reduceDIte]
      by_cases hbc0 : bc = 0
      · simp only [hbc0, ↓reduceIte]
        by_cases hbr1 : br = 1
        · simp only [hbr1, ↓reduceIte]; exact blkRTPlus_bij hl (hrBnd _).1 (hrBnd _).2
        · simp only [hbr1, ↓reduceIte]; exact leftSBlock_bij hl m _ _ (hsBnd _)
      · simp only [hbc0, ↓reduceIte]
        by_cases hbr1 : br = 1
        · simp only [hbr1, ↓reduceIte]; exact blkRTMinus_bij hl (hrBnd _).1 (hrBnd _).2
        · simp only [hbr1, ↓reduceIte]; exact rightSBlock_bij hl m _ _ (hsBnd _)
    · simp only [hbrle, ↓reduceDIte]
      by_cases hbc0 : bc = 0
      · simp only [hbc0, ↓reduceIte]; exact blkSpm_bij hl (hsBnd _)
      · simp only [hbc0, ↓reduceIte]
        by_cases hbcle : bc ≤ m
        · simp only [hbcle, ↓reduceDIte]; exact blkRMinus_bij hl (hrBnd _).1 (hrBnd _).2
        · simp only [hbcle, ↓reduceDIte]; exact blkSmm_bij hl (hsBnd _)

private theorem ringSlot_inj {m : Nat} (hm : 3 ≤ m) {br1 bc1 br2 bc2 : Nat}
    (hb1 : br1 ≤ m + 1 ∧ bc1 ≤ m + 1 ∧ (br1 = 0 ∨ br1 = m + 1 ∨ bc1 = 0 ∨ bc1 = m + 1))
    (hb2 : br2 ≤ m + 1 ∧ bc2 ≤ m + 1 ∧ (br2 = 0 ∨ br2 = m + 1 ∨ bc2 = 0 ∨ bc2 = m + 1))
    (heq : ringSlot hm br1 bc1 = ringSlot hm br2 bc2) :
    br1 = br2 ∧ bc1 = bc2 := by
  unfold ringSlot at heq
  -- Split into the 3 cases for br1 and 3 cases for br2
  by_cases r1_0 : br1 = 0 <;> by_cases r2_0 : br2 = 0
  · simp only [r1_0, r2_0, ↓reduceIte] at heq
    by_cases c1_0 : bc1 = 0 <;> by_cases c2_0 : bc2 = 0 <;>
    simp only [c1_0, c2_0, ↓reduceIte] at heq
    · omega
    · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; simp at this
    · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; simp at this
    · by_cases c1_m : bc1 ≤ m <;> by_cases c2_m : bc2 ≤ m <;> simp only [c1_m, c2_m, ↓reduceDIte] at heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · cases heq
      · omega
  · simp only [r1_0, r2_0, ↓reduceIte] at heq
    by_cases c1_0 : bc1 = 0 <;> by_cases r2_m : br2 ≤ m <;>
    simp only [c1_0, r2_m, ↓reduceIte, ↓reduceDIte] at heq
    · by_cases c2_0 : bc2 = 0 <;> by_cases r2_1 : br2 = 1 <;> simp only [c2_0, r2_1, ↓reduceIte] at heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases c2_0 : bc2 = 0 <;> simp only [c2_0, ↓reduceIte] at heq
      · injection heq with h; have := congrArg Fin.val h; simp at this
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; simp at this
    · by_cases c1_m : bc1 ≤ m <;> by_cases c2_0 : bc2 = 0 <;> by_cases r2_1 : br2 = 1 <;>
      simp only [c1_m, c2_0, r2_1, ↓reduceIte, ↓reduceDIte] at heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases c1_m : bc1 ≤ m <;> by_cases c2_0 : bc2 = 0 <;>
      simp only [c1_m, c2_0, ↓reduceIte, ↓reduceDIte] at heq
      · cases heq
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
        · cases heq
      · injection heq with h; have := congrArg Fin.val h; simp at this
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; simp at this
  · simp only [r1_0, r2_0, ↓reduceIte] at heq
    by_cases r1_m : br1 ≤ m <;> by_cases c2_0 : bc2 = 0 <;>
    simp only [r1_m, c2_0, ↓reduceIte, ↓reduceDIte] at heq
    · by_cases c1_0 : bc1 = 0 <;> by_cases r1_1 : br1 = 1 <;> simp only [c1_0, r1_1, ↓reduceIte] at heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases c1_0 : bc1 = 0 <;> by_cases r1_1 : br1 = 1 <;> by_cases c2_m : bc2 ≤ m <;>
      simp only [c1_0, r1_1, c2_m, ↓reduceIte, ↓reduceDIte] at heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases c1_0 : bc1 = 0 <;> simp only [c1_0, ↓reduceIte] at heq
      · injection heq with h; have := congrArg Fin.val h; simp at this
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; simp at this
    · by_cases c1_0 : bc1 = 0 <;> by_cases c2_m : bc2 ≤ m <;>
      simp only [c1_0, c2_m, ↓reduceIte, ↓reduceDIte] at heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; simp at this
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
        · cases heq
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; simp at this
  · simp only [r1_0, r2_0, ↓reduceIte] at heq
    by_cases r1_m : br1 ≤ m <;> by_cases r2_m : br2 ≤ m <;>
    simp only [r1_m, r2_m, ↓reduceDIte] at heq
    · by_cases c1_0 : bc1 = 0 <;> by_cases c2_0 : bc2 = 0 <;>
      by_cases r1_1 : br1 = 1 <;> by_cases r2_1 : br2 = 1 <;>
      simp only [c1_0, c2_0, r1_1, r2_1, ↓reduceIte] at heq
      · omega
      · cases heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · omega
      · cases heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases c1_0 : bc1 = 0 <;> by_cases r1_1 : br1 = 1 <;> by_cases c2_0 : bc2 = 0 <;>
      simp only [c1_0, r1_1, c2_0, ↓reduceIte] at heq
      · cases heq
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
        · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
        · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases c1_0 : bc1 = 0 <;> by_cases c2_0 : bc2 = 0 <;> by_cases r2_1 : br2 = 1 <;>
      simp only [c1_0, c2_0, r2_1, ↓reduceIte] at heq
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · cases heq
      · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
        · cases heq
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
        · cases heq
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
    · by_cases c1_0 : bc1 = 0 <;> by_cases c2_0 : bc2 = 0 <;>
      simp only [c1_0, c2_0, ↓reduceIte] at heq
      · omega
      · by_cases c2_m : bc2 ≤ m <;> simp only [c2_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; simp at this
      · by_cases c1_m : bc1 ≤ m <;> simp only [c1_m, ↓reduceDIte] at heq
        · cases heq
        · injection heq with h; have := congrArg Fin.val h; simp at this
      · by_cases c1_m : bc1 ≤ m <;> by_cases c2_m : bc2 ≤ m <;> simp only [c1_m, c2_m, ↓reduceDIte] at heq
        · injection heq with h; have := congrArg Fin.val h; dsimp at this; omega
        · cases heq
        · cases heq
        · omega

/-- Every slot in `Sum (Fin (2m+2)) (Fin (2m+2))` is realized by a boundary block `(br, bc)`. -/
private theorem ringSlot_surj {m : Nat} (hm : 3 ≤ m)
    (slot : Sum (Fin (2 * m + 2)) (Fin (2 * m + 2))) :
    ∃ br bc : Nat, br ≤ m + 1 ∧ bc ≤ m + 1 ∧
      (br = 0 ∨ br = m + 1 ∨ bc = 0 ∨ bc = m + 1) ∧
      ringSlot hm br bc = slot := by
  rcases slot with ⟨k, hk⟩ | ⟨k, hk⟩
  · by_cases hk1 : k < m
    · refine ⟨0, k + 1, by omega, by omega, Or.inl rfl, ?_⟩
      unfold ringSlot
      have hne0 : k + 1 ≠ 0 := by omega
      have hle : k + 1 ≤ m := by omega
      simp only [hne0, hle, ↓reduceIte, ↓reduceDIte]
      exact congrArg Sum.inl (Fin.ext (by dsimp))
    · by_cases hk2 : k < 2 * m
      · refine ⟨m + 1, k - m + 1, by omega, by omega, Or.inr (Or.inl rfl), ?_⟩
        unfold ringSlot
        have h1 : m + 1 ≠ 0 := by omega
        have h2 : ¬ (m + 1 ≤ m) := by omega
        have h3 : k - m + 1 ≠ 0 := by omega
        have h4 : k - m + 1 ≤ m := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases hk3 : k = 2 * m
        · refine ⟨1, 0, by omega, by omega, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
          unfold ringSlot
          have h1 : (1 : Nat) ≠ 0 := by omega
          have h2 : (1 : Nat) ≤ m := by omega
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · refine ⟨1, m + 1, by omega, by omega, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
          unfold ringSlot
          have h1 : (1 : Nat) ≠ 0 := by omega
          have h2 : (1 : Nat) ≤ m := by omega
          have h3 : m + 1 ≠ 0 := by omega
          simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
  · by_cases hk0 : k = 0
    · refine ⟨0, 0, by omega, by omega, Or.inl rfl, ?_⟩
      unfold ringSlot; simp [hk0]
    · by_cases hk1 : k = 1
      · refine ⟨0, m + 1, by omega, by omega, Or.inl rfl, ?_⟩
        unfold ringSlot
        have h1 : m + 1 ≠ 0 := by omega
        have h2 : ¬ (m + 1 ≤ m) := by omega
        simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)
      · by_cases hk2 : k = 2
        · refine ⟨m + 1, 0, by omega, by omega, Or.inr (Or.inl rfl), ?_⟩
          unfold ringSlot
          have h1 : m + 1 ≠ 0 := by omega
          have h2 : ¬ (m + 1 ≤ m) := by omega
          simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · by_cases hk3 : k = 3
          · refine ⟨m + 1, m + 1, by omega, by omega, Or.inr (Or.inl rfl), ?_⟩
            unfold ringSlot
            have h1 : m + 1 ≠ 0 := by omega
            have h2 : ¬ (m + 1 ≤ m) := by omega
            simp only [h1, h2, ↓reduceIte, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · by_cases hk4 : k < m + 3
            · refine ⟨k - 2, 0, by omega, by omega, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
              unfold ringSlot
              have h1 : k - 2 ≠ 0 := by omega
              have h2 : k - 2 ≤ m := by omega
              have h3 : k - 2 ≠ 1 := by omega
              simp only [h1, h2, h3, ↓reduceIte, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)
            · refine ⟨k - m - 1, m + 1, by omega, by omega, Or.inr (Or.inr (Or.inr rfl)), ?_⟩
              unfold ringSlot
              have h1 : k - m - 1 ≠ 0 := by omega
              have h2 : k - m - 1 ≤ m := by omega
              have h3 : m + 1 ≠ 0 := by omega
              have h4 : k - m - 1 ≠ 1 := by omega
              simp only [h1, h2, h3, h4, ↓reduceIte, ↓reduceDIte]
              congr 1; exact Fin.ext (by dsimp; omega)

/-- Bijection preservation theorem for `addRing`. -/
theorem addRing_bij {half m : Nat} (hl : 0 < 2 * half) (hm : 3 ≤ m)
    (inner : Fin (2 * m) → Fin (2 * m) → Dihedral (2 * half))
    (inInner : Dihedral (2 * half) → Prop)
    (hInnerBij : ArrayBijOn (2 * m) (2 * half) inner inInner)
    (rStarts sStarts : Fin (2 * m + 2) → Nat)
    (hrBnd : ∀ k, 1 ≤ rStarts k ∧ rStarts k + 1 < half)
    (hsBnd : ∀ k, sStarts k + 3 < 2 * half)
    (hDisjInner : ∀ g, inInner g → ¬ inRing half m rStarts sStarts g)
    (hDisjR : ∀ k1 k2 g, inRQuad half (rStarts k1) g → inRQuad half (rStarts k2) g → k1 = k2)
    (hDisjS : ∀ k1 k2 g, inSQuad (2 * half) (sStarts k1) g → inSQuad (2 * half) (sStarts k2) g → k1 = k2) :
    ArrayBijOn (2 * (m + 2)) (2 * half)
      (addRing hl hm inner rStarts sStarts)
      (fun g => inInner g ∨ inRing half m rStarts sStarts g) := by
  have hSlotDisj : ∀ s1 s2 g,
      slotPred half m rStarts sStarts s1 g → slotPred half m rStarts sStarts s2 g → s1 = s2 := by
    intro s1 s2 g h1 h2
    rcases s1 with k1 | k1 <;> rcases s2 with k2 | k2
    · exact congrArg Sum.inl (hDisjR k1 k2 g h1 h2)
    · exact False.elim (by have := h1.1; have := h2.1; simp_all)
    · exact False.elim (by have := h1.1; have := h2.1; simp_all)
    · exact congrArg Sum.inr (hDisjS k1 k2 g h1 h2)
  have hSlotMemRing : ∀ s g, slotPred half m rStarts sStarts s g → inRing half m rStarts sStarts g := by
    intro s g hs
    rcases s with k | k
    · exact Or.inl ⟨k, hs⟩
    · exact Or.inr ⟨k, hs⟩
  refine ⟨?_, ?_, ?_⟩
  · -- Membership
    intro i j
    unfold addRing
    by_cases hi : 2 ≤ i.val ∧ i.val < 2 * m + 2
    · by_cases hj : 2 ≤ j.val ∧ j.val < 2 * m + 2
      · simp only [hi, hj, and_self, ↓reduceDIte]
        exact Or.inl (hInnerBij.1 _ _)
      · simp only [hi, hj, and_self, ↓reduceDIte]
        exact Or.inr (hSlotMemRing _ _ ((ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd _ _).1 _ _))
    · simp only [hi, ↓reduceDIte]
      exact Or.inr (hSlotMemRing _ _ ((ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd _ _).1 _ _))
  · -- Injectivity
    intro i1 j1 i2 j2 heq
    by_cases h1 : (2 ≤ i1.val ∧ i1.val < 2 * m + 2) ∧ (2 ≤ j1.val ∧ j1.val < 2 * m + 2)
    · by_cases h2 : (2 ≤ i2.val ∧ i2.val < 2 * m + 2) ∧ (2 ≤ j2.val ∧ j2.val < 2 * m + 2)
      · unfold addRing at heq
        simp only [h1.1, h1.2, h2.1, h2.2, and_self, ↓reduceDIte] at heq
        have hidx := hInnerBij.2.1 _ _ _ _ heq
        exact ⟨Fin.ext (by have := congrArg Fin.val hidx.1; dsimp at this; omega),
               Fin.ext (by have := congrArg Fin.val hidx.2; dsimp at this; omega)⟩
      · -- cell 1 in inner, cell 2 in ring -> disjoint!
        have hm1 : inInner (addRing hl hm inner rStarts sStarts i1 j1) := by
          unfold addRing; simp only [h1.1, h1.2, and_self, ↓reduceDIte]; exact hInnerBij.1 _ _
        have hm2 : inRing half m rStarts sStarts (addRing hl hm inner rStarts sStarts i2 j2) := by
          unfold addRing
          by_cases hi2 : 2 ≤ i2.val ∧ i2.val < 2 * m + 2
          · have hj2 : ¬ (2 ≤ j2.val ∧ j2.val < 2 * m + 2) := fun hj => h2 ⟨hi2, hj⟩
            simp only [hi2, hj2, and_self, ↓reduceDIte]
            exact hSlotMemRing _ _ ((ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd _ _).1 _ _)
          · simp only [hi2, ↓reduceDIte]
            exact hSlotMemRing _ _ ((ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd _ _).1 _ _)
        rw [heq] at hm1
        exact False.elim (hDisjInner _ hm1 hm2)
    · by_cases h2 : (2 ≤ i2.val ∧ i2.val < 2 * m + 2) ∧ (2 ≤ j2.val ∧ j2.val < 2 * m + 2)
      · have hm2 : inInner (addRing hl hm inner rStarts sStarts i2 j2) := by
          unfold addRing; simp only [h2.1, h2.2, and_self, ↓reduceDIte]; exact hInnerBij.1 _ _
        have hm1 : inRing half m rStarts sStarts (addRing hl hm inner rStarts sStarts i1 j1) := by
          unfold addRing
          by_cases hi1 : 2 ≤ i1.val ∧ i1.val < 2 * m + 2
          · have hj1 : ¬ (2 ≤ j1.val ∧ j1.val < 2 * m + 2) := fun hj => h1 ⟨hi1, hj⟩
            simp only [hi1, hj1, and_self, ↓reduceDIte]
            exact hSlotMemRing _ _ ((ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd _ _).1 _ _)
          · simp only [hi1, ↓reduceDIte]
            exact hSlotMemRing _ _ ((ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd _ _).1 _ _)
        rw [← heq] at hm2
        exact False.elim (hDisjInner _ hm2 hm1)
      · -- Both cells in ring!
        have hval1 : addRing hl hm inner rStarts sStarts i1 j1 =
            ringBlock hl hm rStarts sStarts (i1.val / 2) (j1.val / 2)
              ⟨i1.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨j1.val % 2, Nat.mod_lt _ (by omega)⟩ := by
          unfold addRing
          by_cases hi1 : 2 ≤ i1.val ∧ i1.val < 2 * m + 2
          · have hj1 : ¬ (2 ≤ j1.val ∧ j1.val < 2 * m + 2) := fun hj => h1 ⟨hi1, hj⟩
            simp only [hi1, hj1, and_self, ↓reduceDIte]
          · simp only [hi1, ↓reduceDIte]
        have hval2 : addRing hl hm inner rStarts sStarts i2 j2 =
            ringBlock hl hm rStarts sStarts (i2.val / 2) (j2.val / 2)
              ⟨i2.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨j2.val % 2, Nat.mod_lt _ (by omega)⟩ := by
          unfold addRing
          by_cases hi2 : 2 ≤ i2.val ∧ i2.val < 2 * m + 2
          · have hj2 : ¬ (2 ≤ j2.val ∧ j2.val < 2 * m + 2) := fun hj => h2 ⟨hi2, hj⟩
            simp only [hi2, hj2, and_self, ↓reduceDIte]
          · simp only [hi2, ↓reduceDIte]
        rw [hval1, hval2] at heq
        have hp1 := (ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd (i1.val / 2) (j1.val / 2)).1
          ⟨i1.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨j1.val % 2, Nat.mod_lt _ (by omega)⟩
        have hp2 := (ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd (i2.val / 2) (j2.val / 2)).1
          ⟨i2.val % 2, Nat.mod_lt _ (by omega)⟩ ⟨j2.val % 2, Nat.mod_lt _ (by omega)⟩
        rw [heq] at hp1
        have hslot := hSlotDisj _ _ _ hp1 hp2
        have hblk := ringSlot_inj hm
          ⟨by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega⟩ hslot
        have hbr : i1.val / 2 = i2.val / 2 := hblk.1
        have hbc : j1.val / 2 = j2.val / 2 := hblk.2
        rw [hbr, hbc] at heq
        have hloc := (ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd (i2.val / 2) (j2.val / 2)).2.1
          _ _ _ _ heq
        have hrm := congrArg Fin.val hloc.1
        have hcm := congrArg Fin.val hloc.2
        dsimp at hrm hcm
        exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
  · -- Surjectivity
    intro g hg
    rcases hg with hgIn | hgRing
    · obtain ⟨i, j, hij⟩ := hInnerBij.2.2 g hgIn
      refine ⟨⟨i.val + 2, by omega⟩, ⟨j.val + 2, by omega⟩, ?_⟩
      unfold addRing
      have hi : 2 ≤ i.val + 2 ∧ i.val + 2 < 2 * m + 2 := by omega
      have hj : 2 ≤ j.val + 2 ∧ j.val + 2 < 2 * m + 2 := by omega
      simp only [hi, hj, and_self, ↓reduceDIte]
      have hi' : (⟨i.val + 2 - 2, by omega⟩ : Fin (2 * m)) = i := Fin.ext (by dsimp; omega)
      have hj' : (⟨j.val + 2 - 2, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp; omega)
      rw [hi', hj']; exact hij
    · have hslotEx : ∃ slot, slotPred half m rStarts sStarts slot g := by
        rcases hgRing with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨Sum.inl k, hk⟩
        · exact ⟨Sum.inr k, hk⟩
      obtain ⟨slot, hslot⟩ := hslotEx
      obtain ⟨br, bc, hbrle, hbcle, hbdry, hslotEq⟩ := ringSlot_surj hm slot
      rw [← hslotEq] at hslot
      obtain ⟨dr, dc, hblk⟩ := (ringBlock_bij hl hm rStarts sStarts hrBnd hsBnd br bc).2.2 g hslot
      refine ⟨⟨2 * br + dr.val, by omega⟩, ⟨2 * bc + dc.val, by omega⟩, ?_⟩
      have hnot : ¬ ((2 ≤ 2 * br + dr.val ∧ 2 * br + dr.val < 2 * m + 2) ∧
                     (2 ≤ 2 * bc + dc.val ∧ 2 * bc + dc.val < 2 * m + 2)) := by omega
      have hdivr : (2 * br + dr.val) / 2 = br := by omega
      have hmodr : (2 * br + dr.val) % 2 = dr.val := by omega
      have hdivc : (2 * bc + dc.val) / 2 = bc := by omega
      have hmodc : (2 * bc + dc.val) % 2 = dc.val := by omega
      unfold addRing
      by_cases hi : 2 ≤ 2 * br + dr.val ∧ 2 * br + dr.val < 2 * m + 2
      · have hj : ¬ (2 ≤ 2 * bc + dc.val ∧ 2 * bc + dc.val < 2 * m + 2) := fun h => hnot ⟨hi, h⟩
        simp only [hi, hj, and_self, ↓reduceDIte, hdivr, hmodr, hdivc, hmodc]
        exact hblk
      · simp only [hi, ↓reduceDIte, hdivr, hmodr, hdivc, hmodc]
        exact hblk

end DihedralMagic
