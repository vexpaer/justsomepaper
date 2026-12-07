/-
  DihedralMagic/Group.lean
  Pure Lean 4.36.0 definitions of the dihedral group D_l (order 2l),
  its multiplication, list products, and the exact definitions of
  SMS, LSMS, MS, and LMS from Cichacz & Froncek (2026/2027) and
  Cichacz (Utilitas Mathematica 129, 2026).
-/

namespace DihedralMagic

/-- The dihedral group D_l of order 2l:
    `⟨false, ⟨k, hk⟩⟩` represents the rotation `r^k`,
    `⟨true,  ⟨k, hk⟩⟩` represents the reflection `r^k s`. -/
structure Dihedral (l : Nat) where
  isRefl : Bool
  exp : Fin l
  deriving DecidableEq, Repr

namespace Dihedral

/-- Identity element `r^0`. -/
def one {l : Nat} (hl : 0 < l) : Dihedral l :=
  ⟨false, ⟨0, hl⟩⟩

/-- Convert an integer to `Fin l` via Euclidean remainder `e % l`. -/
def intModFin {l : Nat} (hl : 0 < l) (e : Int) : Fin l :=
  ⟨(e % (l : Int)).toNat, by
    have h0 : 0 ≤ e % (l : Int) := Int.emod_nonneg e (by omega)
    have h1 : e % (l : Int) < (l : Int) := Int.emod_lt_of_pos e (by omega)
    omega⟩

/-- Rotation `r^e` for any integer exponent `e`. -/
def rot {l : Nat} (hl : 0 < l) (e : Int) : Dihedral l :=
  ⟨false, intModFin hl e⟩

/-- Reflection `r^e s` for any integer exponent `e`. -/
def refl {l : Nat} (hl : 0 < l) (e : Int) : Dihedral l :=
  ⟨true, intModFin hl e⟩

/-- Group multiplication in `D_l`:
    `r^a * (r^b s^c) = r^{a+b} s^c`, `(r^a s) * (r^b s^c) = r^{a-b} s^{1-c}`. -/
def mul {l : Nat} (x y : Dihedral l) : Dihedral l :=
  match x.isRefl with
  | false => ⟨y.isRefl, ⟨(x.exp.val + y.exp.val) % l, Nat.mod_lt _ (Fin.pos x.exp)⟩⟩
  | true  => ⟨!y.isRefl, ⟨(x.exp.val + (l - y.exp.val)) % l, Nat.mod_lt _ (Fin.pos x.exp)⟩⟩

instance {l : Nat} : Mul (Dihedral l) := ⟨Dihedral.mul⟩

theorem ext_eq {l : Nat} {x y : Dihedral l}
    (hb : x.isRefl = y.isRefl) (he : x.exp.val = y.exp.val) : x = y := by
  cases x; cases y
  simp only at hb he
  subst hb
  congr
  exact Fin.ext he

theorem one_mul {l : Nat} (hl : 0 < l) (x : Dihedral l) : one hl * x = x := by
  apply ext_eq
  · rfl
  · show (0 + x.exp.val) % l = x.exp.val
    simp [Nat.mod_eq_of_lt x.exp.isLt]

theorem mul_one {l : Nat} (hl : 0 < l) (x : Dihedral l) : x * one hl = x := by
  cases x with | mk b e =>
  cases b
  · apply ext_eq
    · rfl
    · show (e.val + 0) % l = e.val
      simp [Nat.mod_eq_of_lt e.isLt]
  · apply ext_eq
    · rfl
    · show (e.val + (l - 0)) % l = e.val
      have h1 : e.val + (l - 0) = e.val + l := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt e.isLt]

theorem rot_zero {l : Nat} (hl : 0 < l) : rot hl 0 = one hl := by
  apply ext_eq
  · rfl
  · simp [rot, intModFin, one]

theorem rot_eq_iff {l : Nat} (hl : 0 < l) (a b : Int) :
    rot hl a = rot hl b ↔ a % (l : Int) = b % (l : Int) := by
  constructor
  · intro h
    have hv : (rot hl a).exp.val = (rot hl b).exp.val := by rw [h]
    simp only [rot, intModFin] at hv
    have ha : 0 ≤ a % (l : Int) := Int.emod_nonneg a (by omega)
    have hb : 0 ≤ b % (l : Int) := Int.emod_nonneg b (by omega)
    omega
  · intro h
    apply ext_eq
    · rfl
    · simp [rot, intModFin, h]

theorem refl_eq_iff {l : Nat} (hl : 0 < l) (a b : Int) :
    refl hl a = refl hl b ↔ a % (l : Int) = b % (l : Int) := by
  constructor
  · intro h
    have hv : (refl hl a).exp.val = (refl hl b).exp.val := by rw [h]
    simp only [refl, intModFin] at hv
    have ha : 0 ≤ a % (l : Int) := Int.emod_nonneg a (by omega)
    have hb : 0 ≤ b % (l : Int) := Int.emod_nonneg b (by omega)
    omega
  · intro h
    apply ext_eq
    · rfl
    · simp [refl, intModFin, h]

private theorem toNat_add_mod {l : Nat} (hl : 0 < l) (a b : Int) :
    ((a % (l : Int)).toNat + (b % (l : Int)).toNat) % l = ((a + b) % (l : Int)).toNat := by
  have ha0 : 0 ≤ a % (l : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (l : Int) := Int.emod_nonneg b (by omega)
  have hab0 : 0 ≤ (a + b) % (l : Int) := Int.emod_nonneg (a + b) (by omega)
  have hcast : (((((a % (l : Int)).toNat + (b % (l : Int)).toNat) % l : Nat) : Int)) = (a + b) % (l : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha0, Int.toNat_of_nonneg hb0, ← Int.add_emod]
  omega

private theorem toNat_sub_mod {l : Nat} (hl : 0 < l) (a b : Int) :
    ((a % (l : Int)).toNat + (l - (b % (l : Int)).toNat)) % l = ((a - b) % (l : Int)).toNat := by
  have ha0 : 0 ≤ a % (l : Int) := Int.emod_nonneg a (by omega)
  have hb0 : 0 ≤ b % (l : Int) := Int.emod_nonneg b (by omega)
  have hb1 : b % (l : Int) < (l : Int) := Int.emod_lt_of_pos b (by omega)
  have hab0 : 0 ≤ (a - b) % (l : Int) := Int.emod_nonneg (a - b) (by omega)
  have hsub : ((l - (b % (l : Int)).toNat : Nat) : Int) = (l : Int) - b % (l : Int) := by omega
  have hcast : (((((a % (l : Int)).toNat + (l - (b % (l : Int)).toNat)) % l : Nat) : Int)) = (a - b) % (l : Int) := by
    rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg ha0, hsub]
    have h2 : (a % (l : Int) + ((l : Int) - b % (l : Int))) % (l : Int) =
        (a % (l : Int) - b % (l : Int)) % (l : Int) := by
      have : a % (l : Int) + ((l : Int) - b % (l : Int)) = (a % (l : Int) - b % (l : Int)) + (l : Int) := by omega
      rw [this, Int.add_emod_right]
    rw [h2, ← Int.sub_emod]
  omega

theorem rot_mul_rot {l : Nat} (hl : 0 < l) (a b : Int) :
    rot hl a * rot hl b = rot hl (a + b) := by
  apply ext_eq
  · rfl
  · exact toNat_add_mod hl a b

theorem rot_mul_refl {l : Nat} (hl : 0 < l) (a b : Int) :
    rot hl a * refl hl b = refl hl (a + b) := by
  apply ext_eq
  · rfl
  · exact toNat_add_mod hl a b

theorem refl_mul_rot {l : Nat} (hl : 0 < l) (a b : Int) :
    refl hl a * rot hl b = refl hl (a - b) := by
  apply ext_eq
  · rfl
  · exact toNat_sub_mod hl a b

theorem refl_mul_refl {l : Nat} (hl : 0 < l) (a b : Int) :
    refl hl a * refl hl b = rot hl (a - b) := by
  apply ext_eq
  · rfl
  · exact toNat_sub_mod hl a b

private theorem eq_rot_of_false {l : Nat} (hl : 0 < l) (e : Fin l) :
    (⟨false, e⟩ : Dihedral l) = rot hl (e.val : Int) := by
  apply ext_eq
  · rfl
  · simp only [rot, intModFin]
    have h1 : (e.val : Int) % (l : Int) = (e.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; omega

private theorem eq_refl_of_true {l : Nat} (hl : 0 < l) (e : Fin l) :
    (⟨true, e⟩ : Dihedral l) = refl hl (e.val : Int) := by
  apply ext_eq
  · rfl
  · simp only [refl, intModFin]
    have h1 : (e.val : Int) % (l : Int) = (e.val : Int) := Int.emod_eq_of_lt (by omega) (by omega)
    rw [h1]; omega

theorem mul_assoc {l : Nat} (x y z : Dihedral l) : (x * y) * z = x * (y * z) := by
  cases x with | mk bx ex =>
  cases y with | mk by_ ey =>
  cases z with | mk bz ez =>
  have hl : 0 < l := Fin.pos ex
  cases bx <;> cases by_ <;> cases bz
  · rw [eq_rot_of_false hl ex, eq_rot_of_false hl ey, eq_rot_of_false hl ez]
    simp only [rot_mul_rot]; congr 1; omega
  · rw [eq_rot_of_false hl ex, eq_rot_of_false hl ey, eq_refl_of_true hl ez]
    simp only [rot_mul_rot, rot_mul_refl]; congr 1; omega
  · rw [eq_rot_of_false hl ex, eq_refl_of_true hl ey, eq_rot_of_false hl ez]
    simp only [rot_mul_refl, refl_mul_rot]; congr 1; omega
  · rw [eq_rot_of_false hl ex, eq_refl_of_true hl ey, eq_refl_of_true hl ez]
    simp only [rot_mul_refl, refl_mul_refl, rot_mul_rot]; congr 1; omega
  · rw [eq_refl_of_true hl ex, eq_rot_of_false hl ey, eq_rot_of_false hl ez]
    simp only [refl_mul_rot, rot_mul_rot]; congr 1; omega
  · rw [eq_refl_of_true hl ex, eq_rot_of_false hl ey, eq_refl_of_true hl ez]
    simp only [refl_mul_rot, refl_mul_refl, rot_mul_refl]; congr 1; omega
  · rw [eq_refl_of_true hl ex, eq_refl_of_true hl ey, eq_rot_of_false hl ez]
    simp only [refl_mul_refl, rot_mul_rot, refl_mul_rot]; congr 1; omega
  · rw [eq_refl_of_true hl ex, eq_refl_of_true hl ey, eq_refl_of_true hl ez]
    simp only [refl_mul_refl, rot_mul_refl, refl_mul_rot]; congr 1; omega

/-- Left-to-right product of a list of elements in `D_l`. -/
def listProd {l : Nat} (hl : 0 < l) (xs : List (Dihedral l)) : Dihedral l :=
  xs.foldl (· * ·) (one hl)

theorem listProd_nil {l : Nat} (hl : 0 < l) : listProd hl [] = one hl := rfl

private theorem foldl_mul_shift {l : Nat} (a b : Dihedral l) (xs : List (Dihedral l)) :
    xs.foldl (· * ·) (a * b) = a * xs.foldl (· * ·) b := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [mul_assoc, ih]

theorem listProd_cons {l : Nat} (hl : 0 < l) (x : Dihedral l) (xs : List (Dihedral l)) :
    listProd hl (x :: xs) = x * listProd hl xs := by
  simp only [listProd, List.foldl_cons]
  rw [one_mul]
  have h := foldl_mul_shift x (one hl) xs
  rw [mul_one] at h
  exact h

theorem listProd_append {l : Nat} (hl : 0 < l) (xs ys : List (Dihedral l)) :
    listProd hl (xs ++ ys) = listProd hl xs * listProd hl ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, listProd_nil, one_mul]
  | cons x xs ih =>
    simp only [List.cons_append, listProd_cons, ih, mul_assoc]

theorem listProd_singleton {l : Nat} (hl : 0 < l) (x : Dihedral l) :
    listProd hl [x] = x := by
  rw [listProd_cons, listProd_nil, mul_one]

theorem listProd_two {l : Nat} (hl : 0 < l) (x y : Dihedral l) :
    listProd hl [x, y] = x * y := by
  rw [listProd_cons, listProd_singleton]

end Dihedral

/-! ## Exact Verbatim Definitions of Dihedral Magic Squares (Cichacz & Froncek 2026/2027, Cichacz 2026) -/

/-- A permutation of `Fin n`. -/
def IsPerm {n : Nat} (π : Fin n → Fin n) : Prop :=
  (∀ i j, π i = π j → i = j) ∧ (∀ j, ∃ i, π i = j)

/-- An `n × n` array `A` over `D_l` is bijective (entries are pairwise distinct and exhaust `D_l`). -/
def IsBijective (n l : Nat) (A : Fin n → Fin n → Dihedral l) : Prop :=
  (∀ i1 j1 i2 j2, A i1 j1 = A i2 j2 → i1 = i2 ∧ j1 = j2) ∧
  (∀ g : Dihedral l, ∃ i j, A i j = g)

/-- Row `i` read from left to right: `a_{i,0}, a_{i,1}, ..., a_{i,n-1}`. -/
def rowList {n l : Nat} (A : Fin n → Fin n → Dihedral l) (i : Fin n) : List (Dihedral l) :=
  (List.finRange n).map (fun j => A i j)

/-- Column `j` read from bottom to top: `a_{n-1,j}, a_{n-2,j}, ..., a_{0,j}`. -/
def colListBT {n l : Nat} (A : Fin n → Fin n → Dihedral l) (j : Fin n) : List (Dihedral l) :=
  (List.finRange n).map (fun t => A ⟨n - 1 - t.val, by omega⟩ j)

/-- Main diagonal read from top-left to bottom-right: `a_{0,0}, a_{1,1}, ..., a_{n-1,n-1}`. -/
def mainDiagList {n l : Nat} (A : Fin n → Fin n → Dihedral l) : List (Dihedral l) :=
  (List.finRange n).map (fun t => A t t)

/-- Backward diagonal read from bottom-left to top-right: `a_{n-1,0}, a_{n-2,1}, ..., a_{0,n-1}`. -/
def antiDiagList {n l : Nat} (A : Fin n → Fin n → Dihedral l) : List (Dihedral l) :=
  (List.finRange n).map (fun t => A ⟨n - 1 - t.val, by omega⟩ t)

/-- `SMS_{D_l}(n)`: semi-magic square with arbitrary row/column orderings. -/
def IsSMS (n l : Nat) (hl : 0 < l) (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l) : Prop :=
  IsBijective n l A ∧
  (∀ i : Fin n, ∃ π : Fin n → Fin n, IsPerm π ∧
    Dihedral.listProd hl ((List.finRange n).map (fun t => A i (π t))) = μ) ∧
  (∀ j : Fin n, ∃ τ : Fin n → Fin n, IsPerm τ ∧
    Dihedral.listProd hl ((List.finRange n).map (fun t => A (τ t) j)) = μ)

/-- `LSMS_{D_l}(n)`: linearly semi-magic square (rows left-to-right, columns bottom-to-top). -/
def IsLSMS (n l : Nat) (hl : 0 < l) (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l) : Prop :=
  IsBijective n l A ∧
  (∀ i : Fin n, Dihedral.listProd hl (rowList A i) = μ) ∧
  (∀ j : Fin n, Dihedral.listProd hl (colListBT A j) = μ)

/-- `MS_{D_l}(n)`: magic square (SMS plus arbitrary orderings on both main diagonals). -/
def IsMS (n l : Nat) (hl : 0 < l) (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l) : Prop :=
  IsSMS n l hl A μ ∧
  (∃ α : Fin n → Fin n, IsPerm α ∧
    Dihedral.listProd hl ((List.finRange n).map (fun t => A (α t) (α t))) = μ) ∧
  (∃ β : Fin n → Fin n, IsPerm β ∧
    Dihedral.listProd hl ((List.finRange n).map (fun t =>
      A (β t) ⟨n - 1 - (β t).val, by omega⟩)) = μ)

/-- `LMS_{D_l}(n)`: linearly magic square (LSMS plus linear main and backward diagonals). -/
def IsLMS (n l : Nat) (hl : 0 < l) (A : Fin n → Fin n → Dihedral l) (μ : Dihedral l) : Prop :=
  IsLSMS n l hl A μ ∧
  Dihedral.listProd hl (mainDiagList A) = μ ∧
  Dihedral.listProd hl (antiDiagList A) = μ

/-- Every `LMS` is an `LSMS`. -/
theorem IsLMS.toLSMS {n l : Nat} {hl : 0 < l} {A : Fin n → Fin n → Dihedral l} {μ : Dihedral l}
    (h : IsLMS n l hl A μ) : IsLSMS n l hl A μ := h.1

/-- Every `LSMS` is an `SMS`. -/
theorem IsLSMS.toSMS {n l : Nat} {hl : 0 < l} {A : Fin n → Fin n → Dihedral l} {μ : Dihedral l}
    (h : IsLSMS n l hl A μ) : IsSMS n l hl A μ := by
  refine ⟨h.1, ?_, ?_⟩
  · intro i
    refine ⟨id, ⟨fun _ _ h => h, fun j => ⟨j, rfl⟩⟩, h.2.1 i⟩
  · intro j
    refine ⟨fun t => ⟨n - 1 - t.val, by omega⟩, ⟨?_, ?_⟩, h.2.2 j⟩
    · intro a b hab
      have h1 : n - 1 - a.val = n - 1 - b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro k
      refine ⟨⟨n - 1 - k.val, by omega⟩, ?_⟩
      apply Fin.ext; dsimp; omega

/-- Every `LMS` is an `MS`. -/
theorem IsLMS.toMS {n l : Nat} {hl : 0 < l} {A : Fin n → Fin n → Dihedral l} {μ : Dihedral l}
    (h : IsLMS n l hl A μ) : IsMS n l hl A μ := by
  refine ⟨h.toLSMS.toSMS, ?_, ?_⟩
  · refine ⟨id, ⟨fun _ _ h => h, fun j => ⟨j, rfl⟩⟩, h.2.1⟩
  · refine ⟨fun t => ⟨n - 1 - t.val, by omega⟩, ⟨?_, ?_⟩, ?_⟩
    · intro a b hab
      have h1 : n - 1 - a.val = n - 1 - b.val := congrArg Fin.val hab
      exact Fin.ext (by omega)
    · intro k
      refine ⟨⟨n - 1 - k.val, by omega⟩, ?_⟩
      apply Fin.ext; dsimp; omega
    · have hEq : ((List.finRange n).map (fun t =>
          A ⟨n - 1 - t.val, by omega⟩ ⟨n - 1 - (n - 1 - t.val), by omega⟩)) =
          antiDiagList A := by
        unfold antiDiagList
        congr 1
        funext t
        congr 1
        apply Fin.ext; dsimp; omega
      rw [hEq]
      exact h.2.2

end DihedralMagic
