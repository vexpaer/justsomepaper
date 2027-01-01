import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore

/-!
# Heterogeneous 4-Copy Rank-5 Surface Certification Core

Shared Lean 4.36.0 + Mathlib infrastructure for
`papers/isotropic-zero-error-schmidt/rank-five-four-copy-heterogeneous-surfaces`:
1. `scaledM` and `scaledM_approx`: zero-division `Q`-scaled integer moment trees with
   automatic `1 / Q` uniform approximation error.
2. `gramFactor_point_exists_weights`: certified exact-point Neumann solver proving
   existence of an exact nonnegative 16-term rank-5 Gram-factor mixture matching any
   rational target Walsh vector `bNum / bDen`.
3. `bernstein_surface_isSchmidtNumberLe_five`: degree-2 tensor Bernstein convex
   combination reducing the entire 3D product surface
   `F_4 = (2 f)^4 / (2 (2 F_1)(2 F_2)(2 F_3))` on `[f - δ, f + δ]^3` to the 10 sorted
   Bernstein representatives via `S_3` site-permutation symmetry.
4. `prodIsoState_depolarize_site`: local Pauli depolarization on an arbitrary site `i0`
   lowering `F i0` down to `1 / 4` without increasing `IsSchmidtNumberLe k`.
5. `hetSurface_region_theorem`: one-call master theorem certifying all statements of
   Theorem 1 for a given `(f, δ)` region.
-/

namespace IsotropicZeroErrorSchmidt.HetSurfCore

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore

/-! ### Part 1: Small Helper Builders & Scaled Moment Trees -/

def fn4 (a0 a1 a2 a3 : Fin 4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2 | ⟨3, _⟩ => a3

def mkPerm4 (a0 a1 a2 a3 b0 b1 b2 b3 : Fin 4)
    (h1 : ∀ i : Fin 4, fn4 b0 b1 b2 b3 (fn4 a0 a1 a2 a3 i) = i)
    (h2 : ∀ i : Fin 4, fn4 a0 a1 a2 a3 (fn4 b0 b1 b2 b3 i) = i) : Equiv.Perm (Fin 4) :=
  ⟨fn4 a0 a1 a2 a3, fn4 b0 b1 b2 b3, h1, h2⟩

def t4 {α : Type} (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : α) : BinTree α 4 :=
  .node (.node (.node (.node (.leaf x0) (.leaf x1)) (.node (.leaf x2) (.leaf x3)))
               (.node (.node (.leaf x4) (.leaf x5)) (.node (.leaf x6) (.leaf x7))))
        (.node (.node (.node (.leaf x8) (.leaf x9)) (.node (.leaf x10) (.leaf x11)))
               (.node (.node (.leaf x12) (.leaf x13)) (.node (.leaf x14) (.leaf x15))))

/-! All 24 permutations of `Fin 4` (for compact `pivP` trees). -/
def pm0 : Equiv.Perm (Fin 4) := mkPerm4 0 1 2 3 0 1 2 3 (by decide) (by decide)
def pm1 : Equiv.Perm (Fin 4) := mkPerm4 0 1 3 2 0 1 3 2 (by decide) (by decide)
def pm2 : Equiv.Perm (Fin 4) := mkPerm4 0 2 1 3 0 2 1 3 (by decide) (by decide)
def pm3 : Equiv.Perm (Fin 4) := mkPerm4 0 3 1 2 0 2 3 1 (by decide) (by decide)
def pm4 : Equiv.Perm (Fin 4) := mkPerm4 0 2 3 1 0 3 1 2 (by decide) (by decide)
def pm5 : Equiv.Perm (Fin 4) := mkPerm4 0 3 2 1 0 3 2 1 (by decide) (by decide)
def pm6 : Equiv.Perm (Fin 4) := mkPerm4 1 0 2 3 1 0 2 3 (by decide) (by decide)
def pm7 : Equiv.Perm (Fin 4) := mkPerm4 1 0 3 2 1 0 3 2 (by decide) (by decide)
def pm8 : Equiv.Perm (Fin 4) := mkPerm4 2 0 1 3 1 2 0 3 (by decide) (by decide)
def pm9 : Equiv.Perm (Fin 4) := mkPerm4 3 0 1 2 1 2 3 0 (by decide) (by decide)
def pm10 : Equiv.Perm (Fin 4) := mkPerm4 2 0 3 1 1 3 0 2 (by decide) (by decide)
def pm11 : Equiv.Perm (Fin 4) := mkPerm4 3 0 2 1 1 3 2 0 (by decide) (by decide)
def pm12 : Equiv.Perm (Fin 4) := mkPerm4 1 2 0 3 2 0 1 3 (by decide) (by decide)
def pm13 : Equiv.Perm (Fin 4) := mkPerm4 1 3 0 2 2 0 3 1 (by decide) (by decide)
def pm14 : Equiv.Perm (Fin 4) := mkPerm4 2 1 0 3 2 1 0 3 (by decide) (by decide)
def pm15 : Equiv.Perm (Fin 4) := mkPerm4 3 1 0 2 2 1 3 0 (by decide) (by decide)
def pm16 : Equiv.Perm (Fin 4) := mkPerm4 2 3 0 1 2 3 0 1 (by decide) (by decide)
def pm17 : Equiv.Perm (Fin 4) := mkPerm4 3 2 0 1 2 3 1 0 (by decide) (by decide)
def pm18 : Equiv.Perm (Fin 4) := mkPerm4 1 2 3 0 3 0 1 2 (by decide) (by decide)
def pm19 : Equiv.Perm (Fin 4) := mkPerm4 1 3 2 0 3 0 2 1 (by decide) (by decide)
def pm20 : Equiv.Perm (Fin 4) := mkPerm4 2 1 3 0 3 1 0 2 (by decide) (by decide)
def pm21 : Equiv.Perm (Fin 4) := mkPerm4 3 1 2 0 3 1 2 0 (by decide) (by decide)
def pm22 : Equiv.Perm (Fin 4) := mkPerm4 2 3 1 0 3 2 0 1 (by decide) (by decide)
def pm23 : Equiv.Perm (Fin 4) := mkPerm4 3 2 1 0 3 2 1 0 (by decide) (by decide)

def fn3 (a0 a1 a2 : Fin 3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => a0 | ⟨1, _⟩ => a1 | ⟨2, _⟩ => a2

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private lemma sum_zmod2' {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma sum_G2_succ' {n : ℕ} {M : Type*} [AddCommMonoid M] (f : G2 (n + 1) → M) :
    ∑ x : G2 (n + 1), f x =
      (∑ x : G2 n, f (Fin.cons 0 x)) + (∑ x : G2 n, f (Fin.cons 1 x)) := by
  let e : G2 (n + 1) ≃ ZMod 2 × G2 n :=
    { toFun := fun x => (x 0, fun i => x i.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun x => by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun p => by
        ext <;> simp }
  rw [Fintype.sum_equiv e f (fun p => f (Fin.cons p.1 p.2)) (fun x => by
    dsimp only [e, Equiv.coe_fn_mk]
    congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp)]
  rw [Fintype.sum_prod_type, sum_zmod2']

/-- `Q`-scaled integer moment tree: `⌊(m(u) * Q) / m(0)⌋`. -/
def scaledM (Q : ℕ) (m : BinTree ℤ 4) : BinTree ℤ 4 :=
  mapTree (fun x => (x * (Q : ℤ)) / evalTree m 0) m

/-- Uniform `1 / Q` approximation bound for `scaledM Q m`. -/
lemma scaledM_approx (Q : ℕ) (hQ : 0 < Q) (m : BinTree ℤ 4) (hD : 0 < evalTree m 0) (u : G2 4) :
    |((evalTree m u : ℤ) : ℝ) / ((evalTree m 0 : ℤ) : ℝ) -
      ((evalTree (scaledM Q m) u : ℤ) : ℝ) / (Q : ℝ)| ≤ 1 / (Q : ℝ) := by
  simp only [scaledM, evalTree_mapTree]
  set x : ℤ := evalTree m u
  set d : ℤ := evalTree m 0
  set q : ℤ := (x * (Q : ℤ)) / d
  set r : ℤ := (x * (Q : ℤ)) % d
  have hdiv : d * q + r = x * (Q : ℤ) := Int.mul_ediv_add_emod (x * (Q : ℤ)) d
  have hr0 : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hD)
  have hrd : r < d := Int.emod_lt_of_pos _ hD
  have hdR_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hD
  have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hdivR : (d : ℝ) * (q : ℝ) + (r : ℝ) = (x : ℝ) * (Q : ℝ) := by exact_mod_cast hdiv
  have hdiff : (x : ℝ) / (d : ℝ) - (q : ℝ) / (Q : ℝ) = (r : ℝ) / ((d : ℝ) * (Q : ℝ)) := by
    have hdne : (d : ℝ) ≠ 0 := ne_of_gt hdR_pos
    have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQR_pos
    field_simp [hdne, hQne]
    linarith
  rw [hdiff, abs_of_nonneg (div_nonneg (by exact_mod_cast hr0) (mul_nonneg (le_of_lt hdR_pos) (le_of_lt hQR_pos)))]
  have hrR_le : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast le_of_lt hrd
  calc (r : ℝ) / ((d : ℝ) * (Q : ℝ))
      ≤ (d : ℝ) / ((d : ℝ) * (Q : ℝ)) :=
        div_le_div_of_nonneg_right hrR_le (mul_nonneg (le_of_lt hdR_pos) (le_of_lt hQR_pos))
    _ = 1 / (Q : ℝ) := by field_simp [ne_of_gt hdR_pos]

/-! ### Part 2: Zero-Division Scaled Integer Checkers & Exact-Point Neumann Solver -/

/-- Exact integer `ℓ_1` row error `∑_j |(if i = j then MQ else 0) - dotTree vRow cCol_j|`. -/
def rowErrSumScaled (MQ : ℤ) (vRow : BinTree ℤ 4) :
    {m : ℕ} → Bits m → Bool → BinTree (BinTree ℤ 4) m → ℕ
  | 0, .nil, isDiag, .leaf cCol =>
      ((if isDiag then MQ else 0) - dotTree vRow cCol).natAbs
  | _ + 1, .cons b bs, isDiag, .node cl cr =>
      rowErrSumScaled MQ vRow bs (isDiag && !b) cl +
      rowErrSumScaled MQ vRow bs (isDiag && b) cr

private lemma rowErrSumScaled_eq (MQ : ℤ) (vRow : BinTree ℤ 4) :
    {m : ℕ} → (rowIdx : Bits m) → (isDiag : Bool) → (cCols : BinTree (BinTree ℤ 4) m) →
      (rowErrSumScaled MQ vRow rowIdx isDiag cCols : ℝ) =
        ∑ j : G2 m,
          |(if isDiag && decide (evalBits rowIdx = j) then (MQ : ℝ) else 0) -
            (dotTree vRow (evalTree cCols j) : ℝ)|
  | 0, .nil, isDiag, .leaf cCol => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]
    have hEq : evalBits Bits.nil = (Fin.elim0 : G2 0) := rfl
    simp only [rowErrSumScaled, hEq, decide_true, Bool.and_true, evalTree]
    cases isDiag <;> simp [Int.cast_abs]
  | m + 1, .cons b bs, isDiag, .node cl cr => by
    rw [sum_G2_succ']
    simp only [rowErrSumScaled, Nat.cast_add, evalTree, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, one_ne_zero]
    rw [rowErrSumScaled_eq MQ vRow bs (isDiag && !b) cl,
      rowErrSumScaled_eq MQ vRow bs (isDiag && b) cr]
    have hConsEq : ∀ (x y : ZMod 2) (u v : G2 m),
        ((Fin.cons x u : G2 (m + 1)) = (Fin.cons y v : G2 (m + 1))) ↔ x = y ∧ u = v := fun x y u v => by
      constructor
      · intro h
        exact ⟨by simpa using congr_fun h 0, funext fun i => by simpa using congr_fun h i.succ⟩
      · rintro ⟨rfl, rfl⟩; rfl
    have hEqL : ∀ j : G2 m,
        (isDiag && decide (evalBits (.cons b bs) = Fin.cons 0 j)) =
        ((isDiag && !b) && decide (evalBits bs = j)) := fun j => by
      cases b <;> cases isDiag <;> simp [evalBits, hConsEq]
    have hEqR : ∀ j : G2 m,
        (isDiag && decide (evalBits (.cons b bs) = Fin.cons 1 j)) =
        ((isDiag && b) && decide (evalBits bs = j)) := fun j => by
      cases b <;> cases isDiag <;> simp [evalBits, hConsEq]
    simp_rw [hEqL, hEqR]

/-- Recursive checker that every row satisfies `rowErrSumScaled MQ vRow ≤ bound`. -/
def checkRowsErrScaled (MQ bound : ℕ) (cCols : BinTree (BinTree ℤ 4) 4) :
    {m : ℕ} → (Bits m → Bits 4) → BinTree (BinTree ℤ 4) m → Bool
  | 0, mkIdx, .leaf vRow =>
      decide (rowErrSumScaled (MQ : ℤ) vRow (mkIdx .nil) true cCols ≤ bound)
  | _ + 1, mkIdx, .node l r =>
      checkRowsErrScaled MQ bound cCols (fun bs => mkIdx (.cons false bs)) l &&
      checkRowsErrScaled MQ bound cCols (fun bs => mkIdx (.cons true bs)) r

private lemma checkRowsErrScaled_sound (MQ bound : ℕ) (cCols : BinTree (BinTree ℤ 4) 4) :
    {m : ℕ} → (mkIdx : Bits m → Bits 4) → (vRows : BinTree (BinTree ℤ 4) m) →
      checkRowsErrScaled MQ bound cCols mkIdx vRows = true →
      ∀ i : G2 m, rowErrSumScaled (MQ : ℤ) (evalTree vRows i) (mkIdx (bitsOfG2 i)) true cCols ≤ bound
  | 0, mkIdx, .leaf _, h, _ => by
    simp only [checkRowsErrScaled, decide_eq_true_eq] at h
    simpa [evalTree, bitsOfG2] using h
  | _ + 1, mkIdx, .node l r, h, i => by
    simp only [checkRowsErrScaled, Bool.and_eq_true] at h
    simp only [evalTree, bitsOfG2]
    rcases zmod2_cases (i 0) with hi | hi
    · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
      exact checkRowsErrScaled_sound MQ bound cCols _ l h.1 (fun k => i k.succ)
    · simp only [hi, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      exact checkRowsErrScaled_sound MQ bound cCols _ r h.2 (fun k => i k.succ)

/-- Recursive checker for `absSumTree vRow ≤ K_V_num` across all rows. -/
def checkRowsAbsScaled (K_V_num : ℕ) : {m : ℕ} → BinTree (BinTree ℤ 4) m → Bool
  | 0, .leaf vRow => decide (absSumTree vRow ≤ K_V_num)
  | _ + 1, .node l r => checkRowsAbsScaled K_V_num l && checkRowsAbsScaled K_V_num r

private lemma checkRowsAbsScaled_sound (K_V_num : ℕ) :
    {m : ℕ} → (vRows : BinTree (BinTree ℤ 4) m) →
      checkRowsAbsScaled K_V_num vRows = true →
      ∀ i : G2 m, absSumTree (evalTree vRows i) ≤ K_V_num
  | 0, .leaf _, h, _ => by
    simp only [checkRowsAbsScaled, decide_eq_true_eq] at h; exact h
  | _ + 1, .node l r, h, i => by
    simp only [checkRowsAbsScaled, Bool.and_eq_true] at h
    simp only [evalTree]
    split_ifs
    · exact checkRowsAbsScaled_sound K_V_num l h.1 _
    · exact checkRowsAbsScaled_sound K_V_num r h.2 _

/-- Recursive checker that every leaf of a `BinTree ℤ m` is `≥ lo`. -/
def checkAllGe (lo : ℤ) : {m : ℕ} → BinTree ℤ m → Bool
  | 0, .leaf v => decide (lo ≤ v)
  | _ + 1, .node l r => checkAllGe lo l && checkAllGe lo r

private lemma checkAllGe_sound (lo : ℤ) :
    {m : ℕ} → (t : BinTree ℤ m) → checkAllGe lo t = true → ∀ j : G2 m, lo ≤ evalTree t j
  | 0, .leaf _, h, _ => by
    simp only [checkAllGe, decide_eq_true_eq] at h; exact h
  | _ + 1, .node l r, h, j => by
    simp only [checkAllGe, Bool.and_eq_true] at h
    simp only [evalTree]
    split_ifs
    · exact checkAllGe_sound lo l h.1 _
    · exact checkAllGe_sound lo r h.2 _

/-- Recursive checker that `|bNum u * (Q * W_den) - bDen * dotTree (cRows u) w0| ≤ rMax * bDen * W_den`. -/
def checkResTree (Q W_den bDen rMax : ℕ) (w0 : BinTree ℤ 4) :
    {m : ℕ} → BinTree (BinTree ℤ 4) m → BinTree ℤ m → Bool
  | 0, .leaf cRow, .leaf bn =>
      decide ((bn * ((Q : ℤ) * (W_den : ℤ)) - (bDen : ℤ) * dotTree cRow w0).natAbs ≤ rMax * bDen * W_den)
  | _ + 1, .node cl cr, .node bl br =>
      checkResTree Q W_den bDen rMax w0 cl bl && checkResTree Q W_den bDen rMax w0 cr br

private lemma checkResTree_sound (Q W_den bDen rMax : ℕ) (w0 : BinTree ℤ 4) :
    {m : ℕ} → (cRows : BinTree (BinTree ℤ 4) m) → (bNum : BinTree ℤ m) →
      checkResTree Q W_den bDen rMax w0 cRows bNum = true →
      ∀ u : G2 m,
        ((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
          (bDen : ℤ) * dotTree (evalTree cRows u) w0).natAbs : ℕ) ≤ rMax * bDen * W_den
  | 0, .leaf _, .leaf _, h, _ => by
    simp only [checkResTree, decide_eq_true_eq] at h; exact h
  | _ + 1, .node cl cr, .node bl br, h, u => by
    simp only [checkResTree, Bool.and_eq_true] at h
    simp only [evalTree]
    split_ifs
    · exact checkResTree_sound Q W_den bDen rMax w0 cl bl h.1 _
    · exact checkResTree_sound Q W_den bDen rMax w0 cr br h.2 _

/-- Existence of an exact nonnegative 16-term rank-5 Gram-factor mixture matching
every Walsh moment `b (indVec U)` for `U : Finset (Fin 4)`. -/
def HasGramFactorMix (b : G2 4 → ℝ) : Prop :=
  ∃ (w : G2 4 → ℝ) (X : G2 4 → Matrix (G2 4) (Fin 5) ℝ),
    (∀ j : G2 4, 0 ≤ w j) ∧
    (∀ j : G2 4, 0 < ∑ a : G2 4, ∑ c : G2 4, (X j * (X j)ᵀ) a c ^ 2) ∧
    (∀ U : Finset (Fin 4), ∑ j : G2 4, w j * gramWalshMoment (X j * (X j)ᵀ) U = b (indVec U))

private lemma permFactor_frob_sq {n k : ℕ} (σ : Equiv.Perm (Fin n)) (X : Matrix (G2 n) (Fin k) ℝ) :
    (∑ a : G2 n, ∑ b : G2 n, (permFactor σ X * (permFactor σ X)ᵀ) a b ^ 2) =
    (∑ a : G2 n, ∑ b : G2 n, (X * Xᵀ) a b ^ 2) := by
  let eG : G2 n ≃ G2 n :=
    { toFun := fun a i => a (σ i)
      invFun := fun a i => a (σ.symm i)
      left_inv := fun a => by ext i; dsimp only; rw [Equiv.apply_symm_apply]
      right_inv := fun a => by ext i; dsimp only; rw [Equiv.symm_apply_apply] }
  have hP : ∀ a b : G2 n,
      (permFactor σ X * (permFactor σ X)ᵀ) a b = (X * Xᵀ) (eG a) (eG b) := fun a b => by
    simp [Matrix.mul_apply, permFactor, eG]
  simp_rw [hP]
  rw [Fintype.sum_equiv eG _ (fun a => ∑ b : G2 n, (X * Xᵀ) a (eG b) ^ 2) (fun _ => rfl)]
  refine Finset.sum_congr rfl fun a _ => ?_
  exact Fintype.sum_equiv eG _ (fun b => (X * Xᵀ) a b ^ 2) (fun _ => rfl)

/-- Certified exact-point Neumann solver: turns `scaledM`-verified approximate inverse `V`
and approximate nonnegative weights `w0` into an exact nonnegative Gram-factor mixture
matching `b_target` identically. -/
theorem gramFactor_point_exists_weights {m : ℕ}
    (M_V Q W_den bDen K_V_num rMax : ℕ) (wMinNum : ℤ)
    (hMV : 0 < M_V) (hQ : 0 < Q) (hWden : 0 < W_den) (hbDen : 0 < bDen) (hwMin0 : 0 ≤ wMinNum)
    (X : Fin m → BinTree Vec5 4)
    (M : Fin m → BinTree ℤ 4)
    (S : Fin m → BinTree ℤ 4)
    (hM : ∀ k : Fin m, gramMomentsTree (X k) = M k)
    (hS : ∀ k : Fin m, scaledM Q (M k) = S k)
    (hD : ∀ k : Fin m, 0 < evalTree (M k) 0)
    (pivK : BinTree (Fin m) 4)
    (pivP : BinTree (Equiv.Perm (Fin 4)) 4)
    (b_target : G2 4 → ℝ)
    (cCols : BinTree (BinTree ℤ 4) 4)
    (cRows : BinTree (BinTree ℤ 4) 4)
    (bNum : BinTree ℤ 4)
    (w0 : BinTree ℤ 4)
    (V_tree : BinTree (BinTree ℤ 4) 4)
    (hcCols : ∀ j u : G2 4,
      evalTree (evalTree cCols j) u = evalTree (S (evalTree pivK j)) (permG2 (evalTree pivP j) u))
    (hcRows : ∀ u j : G2 4,
      evalTree (evalTree cRows u) j = evalTree (evalTree cCols j) u)
    (hb : ∀ u : G2 4, ((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) = b_target u)
    (hErr : checkRowsErrScaled (M_V * Q) (M_V * Q / 4) cCols id V_tree = true)
    (hAbs : checkRowsAbsScaled K_V_num V_tree = true)
    (hWMin : checkAllGe wMinNum w0 = true)
    (hWSum : decide (sumTree w0 ≤ 4 * (W_den : ℤ)) = true)
    (hRes : checkResTree Q W_den bDen rMax w0 cRows bNum = true)
    (hNeum : 16 * ((K_V_num : ℝ) / (M_V : ℝ)) / (Q : ℝ) ≤ 1 / 4)
    (hMargin : 2 * ((K_V_num : ℝ) / (M_V : ℝ)) * (((rMax : ℝ) + 4) / (Q : ℝ)) ≤
      (wMinNum : ℝ) / (W_den : ℝ)) :
    HasGramFactorMix b_target := by
  have hMV_pos : (0 : ℝ) < (M_V : ℝ) := by exact_mod_cast hMV
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQ
  have hWden_pos : (0 : ℝ) < (W_den : ℝ) := by exact_mod_cast hWden
  have hbDen_pos : (0 : ℝ) < (bDen : ℝ) := by exact_mod_cast hbDen
  have hMQ_pos : (0 : ℝ) < (M_V : ℝ) * (Q : ℝ) := mul_pos hMV_pos hQ_pos
  let Xmat : G2 4 → Matrix (G2 4) (Fin 5) ℝ :=
    fun j => permFactor (evalTree pivP j) (evalVec5 (X (evalTree pivK j)))
  let C_ex : Matrix (G2 4) (G2 4) ℝ := fun u j =>
    ((evalTree (M (evalTree pivK j)) (permG2 (evalTree pivP j) u) : ℤ) : ℝ) /
      ((evalTree (M (evalTree pivK j)) 0 : ℤ) : ℝ)
  let C_ap : Matrix (G2 4) (G2 4) ℝ := fun u j =>
    ((evalTree (evalTree cCols j) u : ℤ) : ℝ) / (Q : ℝ)
  let V : Matrix (G2 4) (G2 4) ℝ := fun i u =>
    ((evalTree (evalTree V_tree i) u : ℤ) : ℝ) / (M_V : ℝ)
  let K_V : ℝ := (K_V_num : ℝ) / (M_V : ℝ)
  have hK_V_nn : 0 ≤ K_V := div_nonneg (Nat.cast_nonneg _) (le_of_lt hMV_pos)
  have hC_diff : ∀ u j : G2 4, |C_ex u j - C_ap u j| ≤ 1 / (Q : ℝ) := fun u j => by
    dsimp only [C_ex, C_ap]
    rw [hcCols j u, ← hS (evalTree pivK j)]
    exact scaledM_approx Q hQ (M (evalTree pivK j)) (hD (evalTree pivK j)) (permG2 (evalTree pivP j) u)
  have hV_bound : ∀ i : G2 4, ∑ u : G2 4, |V i u| ≤ K_V := fun i => by
    have habs := checkRowsAbsScaled_sound K_V_num V_tree hAbs i
    have hsum : ∑ u : G2 4, |V i u| = (absSumTree (evalTree V_tree i) : ℝ) / (M_V : ℝ) := by
      rw [absSumTree_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => ?_
      dsimp only [V]
      rw [abs_div, abs_of_pos hMV_pos]
    rw [hsum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast habs) (le_of_lt hMV_pos)
  have hVC_ap : ∀ i j : G2 4,
      (V * C_ap) i j = (dotTree (evalTree V_tree i) (evalTree cCols j) : ℝ) / ((M_V : ℝ) * (Q : ℝ)) := fun i j => by
    rw [Matrix.mul_apply, dotTree_eq, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    dsimp only [V, C_ap]
    ring
  have hI_err_ap : ∀ i : G2 4, ∑ j : G2 4, |(1 - V * C_ap) i j| ≤ 1 / 4 := fun i => by
    have herr := checkRowsErrScaled_sound (M_V * Q) (M_V * Q / 4) cCols id V_tree hErr i
    have hrow := rowErrSumScaled_eq ((M_V * Q : ℕ) : ℤ) (evalTree V_tree i) (bitsOfG2 i) true cCols
    have hterm : ∀ j : G2 4,
        |(1 - V * C_ap) i j| =
          |(if true && decide (evalBits (bitsOfG2 i) = j) then (((M_V * Q : ℕ) : ℤ) : ℝ) else 0) -
            (dotTree (evalTree V_tree i) (evalTree cCols j) : ℝ)| / ((M_V : ℝ) * (Q : ℝ)) := fun j => by
      rw [Matrix.sub_apply, Matrix.one_apply, hVC_ap i j, evalBits_bitsOfG2 i, Bool.true_and]
      have hMQ_ne : (M_V : ℝ) * (Q : ℝ) ≠ 0 := ne_of_gt hMQ_pos
      have hdiv_abs : ∀ x : ℝ, |x| / ((M_V : ℝ) * (Q : ℝ)) = |x / ((M_V : ℝ) * (Q : ℝ))| := fun x => by
        rw [abs_div, abs_of_pos hMQ_pos]
      rw [hdiv_abs]
      congr 1
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, decide_true, Nat.cast_mul]
        field_simp [hMQ_ne]
        push_cast; rfl
      · simp only [hij, ↓reduceIte, decide_false, Bool.false_eq_true, zero_sub]
        ring
    simp_rw [hterm, ← Finset.sum_div, ← hrow]
    have herrR : (rowErrSumScaled ((M_V * Q : ℕ) : ℤ) (evalTree V_tree i) (bitsOfG2 i) true cCols : ℝ) ≤
        ((M_V * Q / 4 : ℕ) : ℝ) := by exact_mod_cast herr
    have hdiv4 : ((M_V * Q / 4 : ℕ) : ℝ) ≤ ((M_V : ℝ) * (Q : ℝ)) / 4 := by
      have hnat : 4 * (M_V * Q / 4) ≤ M_V * Q := Nat.mul_div_le (M_V * Q) 4
      have hR : (4 : ℝ) * ((M_V * Q / 4 : ℕ) : ℝ) ≤ (M_V : ℝ) * (Q : ℝ) := by exact_mod_cast hnat
      linarith
    calc (rowErrSumScaled ((M_V * Q : ℕ) : ℤ) (evalTree V_tree i) (bitsOfG2 i) true cCols : ℝ) /
          ((M_V : ℝ) * (Q : ℝ))
        ≤ (((M_V : ℝ) * (Q : ℝ)) / 4) / ((M_V : ℝ) * (Q : ℝ)) :=
          div_le_div_of_nonneg_right (le_trans herrR hdiv4) (le_of_lt hMQ_pos)
      _ = 1 / 4 := by field_simp [ne_of_gt hMQ_pos]
  have hI_err_ex : ∀ i : G2 4, ∑ j : G2 4, |(1 - V * C_ex) i j| ≤ 1 / 2 := fun i => by
    have hdiff_j : ∀ j : G2 4, |(V * (C_ap - C_ex)) i j| ≤ K_V / (Q : ℝ) := fun j => by
      rw [Matrix.mul_apply]
      calc |∑ u : G2 4, V i u * (C_ap - C_ex) u j|
          ≤ ∑ u : G2 4, |V i u * (C_ap - C_ex) u j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ u : G2 4, |V i u| * |C_ex u j - C_ap u j| := by
            refine Finset.sum_congr rfl fun u _ => by rw [abs_mul, Matrix.sub_apply, abs_sub_comm]
        _ ≤ ∑ u : G2 4, |V i u| * (1 / (Q : ℝ)) :=
            Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hC_diff u j) (abs_nonneg _)
        _ = (∑ u : G2 4, |V i u|) * (1 / (Q : ℝ)) := by rw [← Finset.sum_mul]
        _ ≤ K_V * (1 / (Q : ℝ)) := mul_le_mul_of_nonneg_right (hV_bound i) (by positivity)
        _ = K_V / (Q : ℝ) := by ring
    have hcardG2 : (Fintype.card (G2 4) : ℝ) = 16 := by
      rw [Fintype.card_pi]; norm_num [ZMod.card]
    calc ∑ j : G2 4, |(1 - V * C_ex) i j|
        = ∑ j : G2 4, |(1 - V * C_ap) i j + (V * (C_ap - C_ex)) i j| := by
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have hmat : (1 - V * C_ex) = (1 - V * C_ap) + V * (C_ap - C_ex) := by
            rw [Matrix.mul_sub]; abel
          rw [hmat, Matrix.add_apply]
      _ ≤ ∑ j : G2 4, (|(1 - V * C_ap) i j| + |(V * (C_ap - C_ex)) i j|) :=
          Finset.sum_le_sum fun j _ => abs_add_le _ _
      _ = (∑ j : G2 4, |(1 - V * C_ap) i j|) + (∑ j : G2 4, |(V * (C_ap - C_ex)) i j|) :=
          Finset.sum_add_distrib
      _ ≤ 1 / 4 + ∑ _j : G2 4, (K_V / (Q : ℝ)) :=
          add_le_add (hI_err_ap i) (Finset.sum_le_sum fun j _ => hdiff_j j)
      _ = 1 / 4 + 16 * K_V / (Q : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardG2]; ring
      _ ≤ 1 / 2 := by linarith [hNeum]
  -- Residual bound for `w0_R`
  let w0_R : G2 4 → ℝ := fun j => ((evalTree w0 j : ℤ) : ℝ) / (W_den : ℝ)
  have hw0_ge : ∀ j : G2 4, (wMinNum : ℝ) / (W_den : ℝ) ≤ w0_R j := fun j =>
    div_le_div_of_nonneg_right (by exact_mod_cast checkAllGe_sound wMinNum w0 hWMin j) (le_of_lt hWden_pos)
  have hw0_nn : ∀ j : G2 4, 0 ≤ w0_R j := fun j =>
    le_trans (div_nonneg (by exact_mod_cast hwMin0) (le_of_lt hWden_pos)) (hw0_ge j)
  have hw0_sum : ∑ j : G2 4, w0_R j ≤ 4 := by
    have hsumZ : sumTree w0 ≤ 4 * (W_den : ℤ) := by simpa using hWSum
    have hsumR : (sumTree w0 : ℝ) ≤ 4 * (W_den : ℝ) := by exact_mod_cast hsumZ
    have hEq : ∑ j : G2 4, w0_R j = (sumTree w0 : ℝ) / (W_den : ℝ) := by
      rw [sumTree_eq, Finset.sum_div]
    rw [hEq, div_le_iff₀ hWden_pos]
    exact hsumR
  let r : G2 4 → ℝ := fun u => b_target u - (C_ex.mulVec w0_R) u
  have hr_bound : ∀ u : G2 4, |r u| ≤ ((rMax : ℝ) + 4) / (Q : ℝ) := fun u => by
    have hres_nat := checkResTree_sound Q W_den bDen rMax w0 cRows bNum hRes u
    have hres_ap : |b_target u - (C_ap.mulVec w0_R) u| ≤ (rMax : ℝ) / (Q : ℝ) := by
      rw [← hb u]
      have hmul : (C_ap.mulVec w0_R) u = (dotTree (evalTree cRows u) w0 : ℝ) / ((Q : ℝ) * (W_den : ℝ)) := by
        simp only [Matrix.mulVec, dotProduct, dotTree_eq, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hcRows u j]
        dsimp only [C_ap, w0_R]
        ring
      rw [hmul]
      have hden_pos : (0 : ℝ) < (bDen : ℝ) * ((Q : ℝ) * (W_den : ℝ)) :=
        mul_pos hbDen_pos (mul_pos hQ_pos hWden_pos)
      have hdiff : ((evalTree bNum u : ℤ) : ℝ) / (bDen : ℝ) -
            (dotTree (evalTree cRows u) w0 : ℝ) / ((Q : ℝ) * (W_den : ℝ)) =
          (((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
              (bDen : ℤ) * dotTree (evalTree cRows u) w0 : ℤ) : ℝ)) /
            ((bDen : ℝ) * ((Q : ℝ) * (W_den : ℝ))) := by
        have hbne : (bDen : ℝ) ≠ 0 := ne_of_gt hbDen_pos
        have hQne : (Q : ℝ) ≠ 0 := ne_of_gt hQ_pos
        have hWne : (W_den : ℝ) ≠ 0 := ne_of_gt hWden_pos
        push_cast
        field_simp [hbne, hQne, hWne]
      rw [hdiff, abs_div, abs_of_pos hden_pos]
      have hnatR : |((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
            (bDen : ℤ) * dotTree (evalTree cRows u) w0 : ℤ) : ℝ)| ≤
          (rMax : ℝ) * (bDen : ℝ) * (W_den : ℝ) := by
        rw [← Int.cast_abs]
        have h1 : (((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
              (bDen : ℤ) * dotTree (evalTree cRows u) w0).natAbs : ℕ) : ℝ) ≤
            ((rMax * bDen * W_den : ℕ) : ℝ) := by exact_mod_cast hres_nat
        simpa [Nat.cast_mul, Int.cast_natCast] using h1
      calc |((evalTree bNum u * ((Q : ℤ) * (W_den : ℤ)) -
              (bDen : ℤ) * dotTree (evalTree cRows u) w0 : ℤ) : ℝ)| /
            ((bDen : ℝ) * ((Q : ℝ) * (W_den : ℝ)))
          ≤ ((rMax : ℝ) * (bDen : ℝ) * (W_den : ℝ)) / ((bDen : ℝ) * ((Q : ℝ) * (W_den : ℝ))) :=
            div_le_div_of_nonneg_right hnatR (le_of_lt hden_pos)
        _ = (rMax : ℝ) / (Q : ℝ) := by
            field_simp [ne_of_gt hbDen_pos, ne_of_gt hQ_pos, ne_of_gt hWden_pos]
    have hres_ex : |(C_ap.mulVec w0_R) u - (C_ex.mulVec w0_R) u| ≤ 4 / (Q : ℝ) := by
      have hsub : (C_ap.mulVec w0_R) u - (C_ex.mulVec w0_R) u =
          ∑ j : G2 4, (C_ap u j - C_ex u j) * w0_R j := by
        simp only [Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hsub]
      calc |∑ j : G2 4, (C_ap u j - C_ex u j) * w0_R j|
          ≤ ∑ j : G2 4, |(C_ap u j - C_ex u j) * w0_R j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j : G2 4, |C_ex u j - C_ap u j| * w0_R j := by
            refine Finset.sum_congr rfl fun j _ => by
              rw [abs_mul, abs_sub_comm, abs_of_nonneg (hw0_nn j)]
        _ ≤ ∑ j : G2 4, (1 / (Q : ℝ)) * w0_R j :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hC_diff u j) (hw0_nn j)
        _ = (1 / (Q : ℝ)) * ∑ j : G2 4, w0_R j := by rw [← Finset.mul_sum]
        _ ≤ (1 / (Q : ℝ)) * 4 := mul_le_mul_of_nonneg_left hw0_sum (by positivity)
        _ = 4 / (Q : ℝ) := by ring
    have htri : |r u| ≤ |b_target u - (C_ap.mulVec w0_R) u| + |(C_ap.mulVec w0_R) u - (C_ex.mulVec w0_R) u| := by
      have : r u = (b_target u - (C_ap.mulVec w0_R) u) + ((C_ap.mulVec w0_R) u - (C_ex.mulVec w0_R) u) := by
        dsimp only [r]; ring
      rw [this]; exact abs_add_le _ _
    have hadd : (rMax : ℝ) / (Q : ℝ) + 4 / (Q : ℝ) = ((rMax : ℝ) + 4) / (Q : ℝ) := by ring
    linarith
  obtain ⟨δ, hδ_eq, hδ_bd⟩ := neumann_inv_perturbation C_ex V K_V (((rMax : ℝ) + 4) / (Q : ℝ))
    hK_V_nn (by positivity) hI_err_ex hV_bound r hr_bound
  refine ⟨fun j => w0_R j + δ j, Xmat, ?_, ?_, ?_⟩
  · intro j
    have h1 := (abs_le.mp (hδ_bd j)).1
    have h2 := hw0_ge j
    linarith [hMargin]
  · intro j
    dsimp only [Xmat]
    rw [permFactor_frob_sq]
    have hD_eq := gramMomentsTree_D_eq (X (evalTree pivK j))
    rw [hM (evalTree pivK j)] at hD_eq
    have hpos : (0 : ℝ) < ((evalTree (M (evalTree pivK j)) 0 : ℤ) : ℝ) := by
      exact_mod_cast hD (evalTree pivK j)
    have h16 : (0 : ℝ) < (2 : ℝ) ^ 4 := by norm_num
    nlinarith
  · intro U
    have hrow_eq : (C_ex.mulVec (fun j => w0_R j + δ j)) (indVec U) = b_target (indVec U) := by
      have hlin : C_ex.mulVec (fun j => w0_R j + δ j) = C_ex.mulVec w0_R + C_ex.mulVec δ := by
        ext u; simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      rw [hlin, Pi.add_apply, hδ_eq]
      dsimp only [r]; ring
    rw [← hrow_eq]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hwalsh_j : gramWalshMoment (Xmat j * (Xmat j)ᵀ) U = C_ex (indVec U) j := by
      dsimp only [Xmat, C_ex]
      rw [gramFactor_perm_walshMoment]
      have hwalsh := gramMomentsTree_walsh_eq (X (evalTree pivK j))
        (U.map (evalTree pivP j).symm.toEmbedding)
        (by rw [hM]; exact_mod_cast ne_of_gt (hD (evalTree pivK j)))
      rw [hM (evalTree pivK j), indVec_map_symm] at hwalsh
      exact hwalsh
    rw [hwalsh_j, mul_comm]

/-! ### Part 3: Degree-2 Tensor Bernstein Surface Reduction -/

def bL (f δ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 2 * (f - δ)
  | ⟨1, _⟩ => 2 * f
  | ⟨2, _⟩ => 2 * (f + δ)

def bZ (f δ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => 2 * (f - δ) - 1
  | ⟨1, _⟩ => 2 * f - 1
  | ⟨2, _⟩ => 2 * (f + δ) - 1

def bK (f δ : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (2 * (f - δ) - 1) * (2 * (f - δ))
  | ⟨1, _⟩ => (2 * (f - δ) - 1) * (f + δ) + (2 * (f + δ) - 1) * (f - δ)
  | ⟨2, _⟩ => (2 * (f + δ) - 1) * (2 * (f + δ))

def bTarget (f δ : ℝ) (a : Fin 3 → Fin 3) (u : G2 4) : ℝ :=
  if u 3 = 0 then
    ∏ i : Fin 3, (if u i.castSucc ≠ 0 then bK f δ (a i) else bL f δ (a i))
  else
    (2 * f) ^ 4 * (∏ i : Fin 3, (if u i.castSucc ≠ 0 then bZ f δ (a i) else 1)) -
    (∏ i : Fin 3, (if u i.castSucc ≠ 0 then bK f δ (a i) else bL f δ (a i)))

def bLNum (fNum dNum : ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => 2 * (fNum - dNum)
  | ⟨1, _⟩ => 2 * fNum
  | ⟨2, _⟩ => 2 * (fNum + dNum)

def bZNum (fNum dNum den : ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => 2 * (fNum - dNum) - den
  | ⟨1, _⟩ => 2 * fNum - den
  | ⟨2, _⟩ => 2 * (fNum + dNum) - den

def bKNum (fNum dNum den : ℤ) : Fin 3 → ℤ
  | ⟨0, _⟩ => (2 * (fNum - dNum) - den) * (2 * (fNum - dNum))
  | ⟨1, _⟩ => (2 * (fNum - dNum) - den) * (fNum + dNum) + (2 * (fNum + dNum) - den) * (fNum - dNum)
  | ⟨2, _⟩ => (2 * (fNum + dNum) - den) * (2 * (fNum + dNum))

def bTargetNum (fNum dNum den : ℤ) (a : Fin 3 → Fin 3) (u : G2 4) : ℤ :=
  let k0 := if u 0 ≠ 0 then bKNum fNum dNum den (a 0) else den * bLNum fNum dNum (a 0)
  let k1 := if u 1 ≠ 0 then bKNum fNum dNum den (a 1) else den * bLNum fNum dNum (a 1)
  let k2 := if u 2 ≠ 0 then bKNum fNum dNum den (a 2) else den * bLNum fNum dNum (a 2)
  if u 3 = 0 then
    den * (k0 * k1 * k2)
  else
    let z0 := if u 0 ≠ 0 then bZNum fNum dNum den (a 0) else den
    let z1 := if u 1 ≠ 0 then bZNum fNum dNum den (a 1) else den
    let z2 := if u 2 ≠ 0 then bZNum fNum dNum den (a 2) else den
    (2 * fNum) ^ 4 * (z0 * z1 * z2) - den * (k0 * k1 * k2)

lemma bTargetNum_div_eq (fNum dNum den : ℤ) (hden : (den : ℝ) ≠ 0)
    (a : Fin 3 → Fin 3) (u : G2 4) :
    (bTargetNum fNum dNum den a u : ℝ) / (den : ℝ) ^ 7 =
      bTarget ((fNum : ℝ) / (den : ℝ)) ((dNum : ℝ) / (den : ℝ)) a u := by
  have hbEq : bTargetNum fNum dNum den a u =
      if u 3 = 0 then
        den * ∏ i : Fin 3, (if u i.castSucc ≠ 0 then bKNum fNum dNum den (a i) else den * bLNum fNum dNum (a i))
      else
        (2 * fNum) ^ 4 * (∏ i : Fin 3, (if u i.castSucc ≠ 0 then bZNum fNum dNum den (a i) else den)) -
        den * (∏ i : Fin 3, (if u i.castSucc ≠ 0 then bKNum fNum dNum den (a i) else den * bLNum fNum dNum (a i))) := by
    simp only [bTargetNum, Fin.prod_univ_three]
    rfl
  rw [hbEq]
  have hL : ∀ k : Fin 3, (bLNum fNum dNum k : ℝ) / (den : ℝ) =
      bL ((fNum : ℝ) / (den : ℝ)) ((dNum : ℝ) / (den : ℝ)) k := fun k => by
    fin_cases k <;> simp only [bLNum, bL, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat] <;>
      field_simp [hden]
  have hZ : ∀ k : Fin 3, (bZNum fNum dNum den k : ℝ) / (den : ℝ) =
      bZ ((fNum : ℝ) / (den : ℝ)) ((dNum : ℝ) / (den : ℝ)) k := fun k => by
    fin_cases k <;> simp only [bZNum, bZ, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat] <;>
      field_simp [hden]
  have hK : ∀ k : Fin 3, (bKNum fNum dNum den k : ℝ) / (den : ℝ) ^ 2 =
      bK ((fNum : ℝ) / (den : ℝ)) ((dNum : ℝ) / (den : ℝ)) k := fun k => by
    fin_cases k <;> simp only [bKNum, bK, Int.cast_mul, Int.cast_sub, Int.cast_add, Int.cast_ofNat] <;>
      field_simp [hden]
  have hKL_prod :
      ((den : ℝ) * ∏ i : Fin 3,
          ((if u i.castSucc ≠ 0 then bKNum fNum dNum den (a i) else den * bLNum fNum dNum (a i) : ℤ) : ℝ)) /
        (den : ℝ) ^ 7 =
      ∏ i : Fin 3, (if u i.castSucc ≠ 0 then bK ((fNum : ℝ) / (den : ℝ)) ((dNum : ℝ) / (den : ℝ)) (a i)
        else bL ((fNum : ℝ) / (den : ℝ)) ((dNum : ℝ) / (den : ℝ)) (a i)) := by
    have hpow : (den : ℝ) ^ 7 = (den : ℝ) * ∏ _i : Fin 3, (den : ℝ) ^ 2 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    rw [hpow, mul_div_mul_left _ _ hden, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    split_ifs
    · exact hK (a i)
    · rw [Int.cast_mul, ← hL (a i)]; field_simp [hden]
  have hZ_prod :
      ((2 * (fNum : ℝ)) ^ 4 * ∏ i : Fin 3,
          ((if u i.castSucc ≠ 0 then bZNum fNum dNum den (a i) else den : ℤ) : ℝ)) /
        (den : ℝ) ^ 7 =
      (2 * ((fNum : ℝ) / (den : ℝ))) ^ 4 *
        ∏ i : Fin 3, (if u i.castSucc ≠ 0 then bZ ((fNum : ℝ) / (den : ℝ)) ((dNum : ℝ) / (den : ℝ)) (a i) else 1) := by
    have hpow : (den : ℝ) ^ 7 = (den : ℝ) ^ 4 * ∏ _i : Fin 3, (den : ℝ) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
    rw [hpow, mul_div_mul_comm, ← Finset.prod_div_distrib]
    congr 1
    · field_simp [hden]
    · refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs
      · exact hZ (a i)
      · exact div_self hden
  unfold bTarget
  split_ifs
  · simpa [Int.cast_mul, Int.cast_prod] using hKL_prod
  · rw [Int.cast_sub, sub_div, Int.cast_mul, Int.cast_pow, Int.cast_mul, Int.cast_ofNat,
      Int.cast_prod, Int.cast_mul, Int.cast_prod, hZ_prod, hKL_prod]

private def liftPerm3 (τ : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 4) where
  toFun i := if h : i.val < 3 then (τ ⟨i.val, h⟩).castSucc else 3
  invFun i := if h : i.val < 3 then (τ.symm ⟨i.val, h⟩).castSucc else 3
  left_inv i := by
    by_cases h : i.val < 3
    · simp only [h, ↓reduceDIte]
      have h2 : ((τ ⟨i.val, h⟩).castSucc : Fin 4).val < 3 := (τ ⟨i.val, h⟩).isLt
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.eta, Equiv.symm_apply_apply]
    · have h3 : i = 3 := Fin.ext (by omega)
      subst h3; simp
  right_inv i := by
    by_cases h : i.val < 3
    · simp only [h, ↓reduceDIte]
      have h2 : ((τ.symm ⟨i.val, h⟩).castSucc : Fin 4).val < 3 := (τ.symm ⟨i.val, h⟩).isLt
      simp only [h2, ↓reduceDIte]
      apply Fin.ext
      simp only [Fin.val_castSucc, Fin.eta, Equiv.apply_symm_apply]
    · have h3 : i = 3 := Fin.ext (by omega)
      subst h3; simp

private lemma liftPerm3_castSucc (τ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    liftPerm3 τ i.castSucc = (τ i).castSucc := by
  simp [liftPerm3, i.isLt]

private lemma liftPerm3_three (τ : Equiv.Perm (Fin 3)) :
    liftPerm3 τ 3 = 3 := by
  simp [liftPerm3]

private lemma bTarget_perm3 (f δ : ℝ) (a : Fin 3 → Fin 3) (τ : Equiv.Perm (Fin 3))
    (U : Finset (Fin 4)) :
    bTarget f δ (a ∘ τ) (indVec (U.map (liftPerm3 τ).symm.toEmbedding)) =
      bTarget f δ a (indVec U) := by
  have hmem3 : (3 : Fin 4) ∈ U.map (liftPerm3 τ).symm.toEmbedding ↔ (3 : Fin 4) ∈ U := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, hx3⟩
      have : x = 3 := by
        have := congr_arg (liftPerm3 τ) hx3
        simpa [liftPerm3_three] using this
      rwa [← this]
    · intro h3
      exact ⟨3, h3, by rw [Equiv.coe_toEmbedding, Equiv.symm_apply_eq, liftPerm3_three]⟩
  have hmem_i : ∀ i : Fin 3,
      i.castSucc ∈ U.map (liftPerm3 τ).symm.toEmbedding ↔ (τ i).castSucc ∈ U := fun i => by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨x, hx, hxi⟩
      have : x = (τ i).castSucc := by
        have := congr_arg (liftPerm3 τ) hxi
        simpa [liftPerm3_castSucc] using this
      rwa [← this]
    · intro h
      exact ⟨(τ i).castSucc, h, by rw [Equiv.coe_toEmbedding, Equiv.symm_apply_eq, liftPerm3_castSucc]⟩
  have hprod_KL :
      ∏ i : Fin 3, (if indVec (U.map (liftPerm3 τ).symm.toEmbedding) i.castSucc ≠ 0
        then bK f δ (a (τ i)) else bL f δ (a (τ i))) =
      ∏ j : Fin 3, (if indVec U j.castSucc ≠ 0 then bK f δ (a j) else bL f δ (a j)) := by
    refine Fintype.prod_equiv τ _ _ fun i => ?_
    simp only [indVec, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not, hmem_i]
  have hprod_Z :
      ∏ i : Fin 3, (if indVec (U.map (liftPerm3 τ).symm.toEmbedding) i.castSucc ≠ 0
        then bZ f δ (a (τ i)) else 1) =
      ∏ j : Fin 3, (if indVec U j.castSucc ≠ 0 then bZ f δ (a j) else 1) := by
    refine Fintype.prod_equiv τ _ _ fun i => ?_
    simp only [indVec, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, Decidable.not_not, hmem_i]
  unfold bTarget
  simp only [Function.comp_apply]
  have h3eq : (indVec (U.map (liftPerm3 τ).symm.toEmbedding) 3 = 0) ↔ (indVec U 3 = 0) := by
    simp only [indVec, ite_eq_right_iff, one_ne_zero, imp_false, hmem3]
  by_cases h3 : indVec U 3 = 0
  · simp only [h3, h3eq.mpr h3, ↓reduceIte, hprod_KL]
  · simp only [h3, mt h3eq.mp h3, ↓reduceIte, hprod_KL, hprod_Z]

private lemma exists_sortPerm3 (a : Fin 3 → Fin 3) :
    ∃ τ : Equiv.Perm (Fin 3), a (τ 0) ≤ a (τ 1) ∧ a (τ 1) ≤ a (τ 2) := by
  let p01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let p02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2
  let p12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  by_cases h01 : a 0 ≤ a 1
  · by_cases h12 : a 1 ≤ a 2
    · exact ⟨Equiv.refl _, h01, h12⟩
    · by_cases h02 : a 0 ≤ a 2
      · refine ⟨p12, ?_, ?_⟩
        · rw [show p12 0 = 0 by decide, show p12 1 = 2 by decide]; exact h02
        · rw [show p12 1 = 2 by decide, show p12 2 = 1 by decide]; exact le_of_not_ge h12
      · refine ⟨p01 * p02, ?_, ?_⟩
        · rw [show (p01 * p02) 0 = 2 by decide, show (p01 * p02) 1 = 0 by decide]; exact le_of_not_ge h02
        · rw [show (p01 * p02) 1 = 0 by decide, show (p01 * p02) 2 = 1 by decide]; exact h01
  · have h10 : a 1 ≤ a 0 := le_of_not_ge h01
    by_cases h02 : a 0 ≤ a 2
    · refine ⟨p01, ?_, ?_⟩
      · rw [show p01 0 = 1 by decide, show p01 1 = 0 by decide]; exact h10
      · rw [show p01 1 = 0 by decide, show p01 2 = 2 by decide]; exact h02
    · have h20 : a 2 ≤ a 0 := le_of_not_ge h02
      by_cases h12 : a 1 ≤ a 2
      · refine ⟨p02 * p01, ?_, ?_⟩
        · rw [show (p02 * p01) 0 = 1 by decide, show (p02 * p01) 1 = 2 by decide]; exact h12
        · rw [show (p02 * p01) 1 = 2 by decide, show (p02 * p01) 2 = 0 by decide]; exact h20
      · refine ⟨p02, ?_, ?_⟩
        · rw [show p02 0 = 2 by decide, show p02 1 = 1 by decide]; exact le_of_not_ge h12
        · rw [show p02 1 = 1 by decide, show p02 2 = 0 by decide]; exact h10

private def bern2 (u : ℝ) : Fin 3 → ℝ
  | ⟨0, _⟩ => (1 - u) ^ 2
  | ⟨1, _⟩ => 2 * u * (1 - u)
  | ⟨2, _⟩ => u ^ 2

private lemma bern2_nonneg {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (k : Fin 3) :
    0 ≤ bern2 u k := by
  fin_cases k
  · exact sq_nonneg _
  · dsimp only [bern2]; nlinarith
  · exact sq_nonneg _

private lemma bern2_sum_one (u : ℝ) : ∑ k : Fin 3, bern2 u k = 1 := by
  rw [Fin.sum_univ_three]; simp only [bern2]; ring

private lemma bern2_sum_Z (f δ F : ℝ) (hδ : 0 < δ) :
    let u := (F - (f - δ)) / (2 * δ)
    ∑ k : Fin 3, bern2 u k * bZ f δ k = 2 * F - 1 := by
  intro u
  rw [Fin.sum_univ_three]
  simp only [bern2, bZ, u]
  have hne : (2 * δ : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma bern2_sum_L (f δ F : ℝ) (hδ : 0 < δ) :
    let u := (F - (f - δ)) / (2 * δ)
    ∑ k : Fin 3, bern2 u k * bL f δ k = 2 * F := by
  intro u
  rw [Fin.sum_univ_three]
  simp only [bern2, bL, u]
  have hne : (2 * δ : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  ring

private lemma bern2_sum_K (f δ F : ℝ) (hδ : 0 < δ) :
    let u := (F - (f - δ)) / (2 * δ)
    ∑ k : Fin 3, bern2 u k * bK f δ k = (2 * F - 1) * (2 * F) := by
  intro u
  rw [Fin.sum_univ_three]
  simp only [bern2, bK, u]
  have hne : (2 * δ : ℝ) ≠ 0 := by linarith
  field_simp [hne]
  ring

/-- Degree-2 tensor Bernstein surface theorem: if all 10 sorted Bernstein representatives
admit exact nonnegative rank-5 Gram-factor mixtures, then every point on the 3D surface
`F_4 = (2 f)^4 / (2 (2 F_1)(2 F_2)(2 F_3))` over `[f - δ, f + δ]^3` has `IsSchmidtNumberLe 5`. -/
theorem bernstein_surface_isSchmidtNumberLe_five (f δ : ℝ)
    (hδ : 0 < δ) (hlo : 0 < f - δ)
    (hSorted : ∀ a0 a1 a2 : Fin 3, a0 ≤ a1 → a1 ≤ a2 → HasGramFactorMix (bTarget f δ (fn3 a0 a1 a2)))
    (F : Fin 4 → ℝ)
    (hF : ∀ i : Fin 3, f - δ ≤ F i.castSucc ∧ F i.castSucc ≤ f + δ)
    (hF3 : F 3 = (2 * f) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))) :
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) := by
  have hAll : ∀ a : Fin 3 → Fin 3, HasGramFactorMix (bTarget f δ a) := by
    intro a
    obtain ⟨τ, h01, h12⟩ := exists_sortPerm3 a
    have hfn : fn3 (a (τ 0)) (a (τ 1)) (a (τ 2)) = a ∘ τ := by
      ext i; fin_cases i <;> rfl
    obtain ⟨w, X, hw, hD, hwalsh⟩ := hSorted (a (τ 0)) (a (τ 1)) (a (τ 2)) h01 h12
    rw [hfn] at hwalsh
    refine ⟨w, fun j => permFactor (liftPerm3 τ) (X j), hw, fun j => ?_, fun U => ?_⟩
    · rw [permFactor_frob_sq]; exact hD j
    · simp_rw [gramFactor_perm_walshMoment]
      rw [hwalsh (U.map (liftPerm3 τ).symm.toEmbedding), bTarget_perm3]
  choose wA XA hwA hDA hwalshA using hAll
  let u : Fin 3 → ℝ := fun i => (F i.castSucc - (f - δ)) / (2 * δ)
  have hu0 : ∀ i : Fin 3, 0 ≤ u i := fun i => div_nonneg (by linarith [(hF i).1]) (by linarith)
  have hu1 : ∀ i : Fin 3, u i ≤ 1 := fun i => (div_le_one (by linarith)).mpr (by linarith [(hF i).2])
  have hFi_pos : ∀ i : Fin 3, 0 < 2 * F i.castSucc := fun i => by linarith [(hF i).1]
  let P3 : ℝ := ∏ i : Fin 3, (2 * F i.castSucc)
  have hP3_pos : 0 < P3 := Finset.prod_pos fun i _ => hFi_pos i
  have hP3_eq : P3 = (2 * F 0) * (2 * F 1) * (2 * F 2) := by
    dsimp only [P3]; rw [Fin.prod_univ_three]; rfl
  let W : (Fin 3 → Fin 3) → ℝ := fun a => (∏ i : Fin 3, bern2 (u i) (a i)) / P3
  have hW_nn : ∀ a : Fin 3 → Fin 3, 0 ≤ W a := fun a =>
    div_nonneg (Finset.prod_nonneg fun i _ => bern2_nonneg (hu0 i) (hu1 i) (a i)) (le_of_lt hP3_pos)
  let eIdx : Fin (Fintype.card ((Fin 3 → Fin 3) × G2 4)) ≃ (Fin 3 → Fin 3) × G2 4 :=
    (Fintype.equivFin ((Fin 3 → Fin 3) × G2 4)).symm
  refine gramFactor_mixture_isSchmidtNumberLe_five F
    (fun idx => W (eIdx idx).1 * wA (eIdx idx).1 (eIdx idx).2)
    (fun idx => XA (eIdx idx).1 (eIdx idx).2)
    (fun idx => mul_nonneg (hW_nn _) (hwA _ _))
    (fun idx => hDA _ _)
    (fun U => ?_)
  rw [Fintype.sum_equiv eIdx _ (fun p => (W p.1 * wA p.1 p.2) * gramWalshMoment (XA p.1 p.2 * (XA p.1 p.2)ᵀ) U)
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ a : Fin 3 → Fin 3,
      ∑ j : G2 4, (W a * wA a j) * gramWalshMoment (XA a j * (XA a j)ᵀ) U =
        W a * bTarget f δ a (indVec U) := fun a => by
    rw [← hwalshA a U, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hinner]
  have hKL_sum :
      ∑ a : Fin 3 → Fin 3,
        (∏ i : Fin 3, bern2 (u i) (a i)) *
        (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bK f δ (a i) else bL f δ (a i))) =
      P3 * ∏ i : Fin 3, (if i.castSucc ∈ U then (2 * F i.castSucc - 1) else 1) := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin 3) (k : Fin 3) =>
      bern2 (u i) k * (if indVec U i.castSucc ≠ 0 then bK f δ k else bL f δ k))]
    dsimp only [P3]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.castSucc ∈ U
    · have hne : indVec U i.castSucc ≠ 0 := by simp [indVec, hi]
      simp only [eq_true hne, eq_true hi, ↓reduceIte]
      have hK := bern2_sum_K f δ (F i.castSucc) hδ
      dsimp only [u]; linarith
    · have hzero : ¬ indVec U i.castSucc ≠ 0 := by simp [indVec, hi]
      simp only [eq_false hzero, eq_false hi, ↓reduceIte, mul_one]
      exact bern2_sum_L f δ (F i.castSucc) hδ
  have hZ_sum :
      ∑ a : Fin 3 → Fin 3,
        (∏ i : Fin 3, bern2 (u i) (a i)) *
        (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bZ f δ (a i) else 1)) =
      ∏ i : Fin 3, (if i.castSucc ∈ U then (2 * F i.castSucc - 1) else 1) := by
    simp_rw [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum (fun (i : Fin 3) (k : Fin 3) =>
      bern2 (u i) k * (if indVec U i.castSucc ≠ 0 then bZ f δ k else 1))]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.castSucc ∈ U
    · have hne : indVec U i.castSucc ≠ 0 := by simp [indVec, hi]
      simp only [eq_true hne, eq_true hi, ↓reduceIte]
      exact bern2_sum_Z f δ (F i.castSucc) hδ
    · have hzero : ¬ indVec U i.castSucc ≠ 0 := by simp [indVec, hi]
      simp only [eq_false hzero, eq_false hi, ↓reduceIte, mul_one]
      exact bern2_sum_one (u i)
  have hprod3_eq :
      ∏ i : Fin 3, (if i.castSucc ∈ U then (2 * F i.castSucc - 1) else 1) =
      ∏ i ∈ U.erase 3, (2 * F i - 1) := by
    rw [← Finset.prod_filter]
    refine Finset.prod_bij (fun i _ => i.castSucc) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last i, hi⟩
    · intro i1 _ i2 _ h; exact Fin.castSucc_injective 3 h
    · intro j hj
      rw [Finset.mem_erase] at hj
      have hlt : j.val < 3 := by have := j.isLt; have := Fin.val_ne_of_ne hj.1; omega
      refine ⟨⟨j.val, hlt⟩, ?_, Fin.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      convert hj.2 using 1
      exact Fin.ext rfl
    · intro _ _; rfl
  have hP3_ne : P3 ≠ 0 := ne_of_gt hP3_pos
  unfold bTarget
  by_cases h3 : (3 : Fin 4) ∈ U
  · have h3ne : indVec U 3 ≠ 0 := by simp [indVec, h3]
    simp only [h3ne, ↓reduceIte]
    have hsum_split :
        ∑ a : Fin 3 → Fin 3, W a *
          ((2 * f) ^ 4 * (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bZ f δ (a i) else 1)) -
           (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bK f δ (a i) else bL f δ (a i)))) =
        ((2 * f) ^ 4 / P3) *
          (∑ a : Fin 3 → Fin 3, (∏ i : Fin 3, bern2 (u i) (a i)) *
            (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bZ f δ (a i) else 1))) -
        (1 / P3) *
          (∑ a : Fin 3 → Fin 3, (∏ i : Fin 3, bern2 (u i) (a i)) *
            (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bK f δ (a i) else bL f δ (a i)))) := by
      simp only [W, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsum_split, hZ_sum, hKL_sum, hprod3_eq, ← Finset.mul_prod_erase U _ h3]
    have h2F3 : 2 * F 3 - 1 = (2 * f) ^ 4 / P3 - 1 := by
      rw [hF3, hP3_eq]; field_simp [show (2 * F 0) * (2 * F 1) * (2 * F 2) ≠ 0 by rwa [← hP3_eq]]
    rw [h2F3]
    field_simp [hP3_ne]
  · have h3z : indVec U 3 = 0 := by simp [indVec, h3]
    simp only [h3z, ↓reduceIte]
    have hsum_pull :
        ∑ a : Fin 3 → Fin 3, W a *
          (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bK f δ (a i) else bL f δ (a i))) =
        (1 / P3) *
          (∑ a : Fin 3 → Fin 3, (∏ i : Fin 3, bern2 (u i) (a i)) *
            (∏ i : Fin 3, (if indVec U i.castSucc ≠ 0 then bK f δ (a i) else bL f δ (a i)))) := by
      simp only [W, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => by ring
    rw [hsum_pull, hKL_sum, hprod3_eq, Finset.erase_eq_of_notMem h3]
    field_simp [hP3_ne]

/-! ### Part 4: Arbitrary-Site Local Pauli Depolarization & Master Region Theorem -/

private def pauli2 : Fin 4 → Matrix (ZMod 2) (ZMod 2) ℂ
  | ⟨0, _⟩ => fun a b => if a = b then 1 else 0
  | ⟨1, _⟩ => fun a b => if a ≠ b then 1 else 0
  | ⟨2, _⟩ => fun a b => if a = b then (if a = 0 then 1 else -1) else 0
  | ⟨3, _⟩ => fun a b => if a ≠ b then (if a = 0 then 1 else -1) else 0

private lemma single_qubit_pauli_depol (F : ℝ) (a1 b1 a2 b2 : ZMod 2) :
    (∑ g : Fin 4, ∑ r : ZMod 2, ∑ s : ZMod 2,
      ((1 / 2 : ℂ) * pauli2 g b1 r) * isoStateZ 2 F (a1, r) (a2, s) *
      star ((1 / 2 : ℂ) * pauli2 g b2 s)) =
    isoStateZ 2 (1 / 4) (a1, b1) (a2, b2) := by
  rw [Fin.sum_univ_four]
  simp_rw [sum_zmod2']
  rcases zmod2_cases a1 with rfl | rfl <;>
    rcases zmod2_cases b1 with rfl | rfl <;>
    rcases zmod2_cases a2 with rfl | rfl <;>
    rcases zmod2_cases b2 with rfl | rfl
  all_goals simp [pauli2, isoStateZ]
  all_goals ring

/-- Local depolarization on an arbitrary site `i0 : Fin n` lowers `F' i0` down to `F i0`
(`1/4 ≤ F i0 ≤ F' i0`) without increasing `IsSchmidtNumberLe k`. -/
theorem prodIsoState_depolarize_site {n k : ℕ} (i0 : Fin n)
    (F : Fin n → ℝ) (F0' : ℝ)
    (hF0_lo : (1 / 4 : ℝ) ≤ F i0)
    (hF0_le : F i0 ≤ F0')
    (hsn : IsSchmidtNumberLe k (prodIsoState (fun _ : Fin n => 2) (Function.update F i0 F0'))) :
    IsSchmidtNumberLe k (prodIsoState (fun _ : Fin n => 2) F) := by
  let F' : Fin n → ℝ := Function.update F i0 F0'
  by_cases hEq : F0' = 1 / 4
  · have hF0_eq : F i0 = 1 / 4 := le_antisymm (by linarith) hF0_lo
    have hFF' : F = F' := by
      ext i
      by_cases hi : i = i0
      · subst hi; simp [F', hEq, hF0_eq]
      · simp [F', hi]
    rwa [hFF']
  · have hden_pos : 0 < F0' - 1 / 4 := by
      have : (1 / 4 : ℝ) ≤ F0' := le_trans hF0_lo hF0_le
      exact lt_of_le_of_ne (by linarith) (fun h => hEq (by linarith))
    let B : Fin 4 → Matrix (G2 n) (G2 n) ℂ := fun g x y =>
      if ∀ i : Fin n, i ≠ i0 → x i = y i then (1 / 2 : ℂ) * pauli2 g (x i0) (y i0) else 0
    have hkraus : krausMap (fun g : Fin 4 => kronOp (1 : Matrix (G2 n) (G2 n) ℂ) (B g))
        (prodIsoState (fun _ : Fin n => 2) F') =
        prodIsoState (fun _ : Fin n => 2) (Function.update F' i0 (1 / 4)) := by
      ext ⟨pA, pB⟩ ⟨qA, qB⟩
      simp only [krausMap, Matrix.sum_apply, Matrix.mul_apply, kronOp, Matrix.one_apply,
        Matrix.conjTranspose_apply, Fintype.sum_prod_type]
      have hcollapse : ∀ g : Fin 4,
          (∑ xA : G2 n, ∑ xB : G2 n,
            (∑ yA : G2 n, ∑ yB : G2 n,
              ((if pA = yA then (1 : ℂ) else 0) * B g pB yB) *
                prodIsoState (fun _ : Fin n => 2) F' (yA, yB) (xA, xB)) *
            star ((if qA = xA then (1 : ℂ) else 0) * B g qB xB)) =
          ∑ r : ZMod 2, ∑ s : ZMod 2,
            ((1 / 2 : ℂ) * pauli2 g (pB i0) r) *
              prodIsoState (fun _ : Fin n => 2) F' (pA, Function.update pB i0 r)
                (qA, Function.update qB i0 s) *
              star ((1 / 2 : ℂ) * pauli2 g (qB i0) s) := by
        intro g
        rw [Finset.sum_eq_single qA]
        · simp only [↓reduceIte, one_mul]
          have hinner : ∀ xB : G2 n,
              (∑ yA : G2 n, ∑ yB : G2 n,
                ((if pA = yA then (1 : ℂ) else 0) * B g pB yB) *
                  prodIsoState (fun _ : Fin n => 2) F' (yA, yB) (qA, xB)) =
              ∑ r : ZMod 2, ((1 / 2 : ℂ) * pauli2 g (pB i0) r) *
                prodIsoState (fun _ : Fin n => 2) F' (pA, Function.update pB i0 r) (qA, xB) := by
            intro xB
            rw [Finset.sum_eq_single pA]
            · simp only [↓reduceIte, one_mul]
              let S_pB : Finset (G2 n) := Finset.univ.image (fun r : ZMod 2 => Function.update pB i0 r)
              have hzero : ∀ yB : G2 n, yB ∉ S_pB →
                  B g pB yB * prodIsoState (fun _ : Fin n => 2) F' (pA, yB) (qA, xB) = 0 := by
                intro yB hyB
                have hnot : ¬ (∀ i : Fin n, i ≠ i0 → pB i = yB i) := by
                  intro hall
                  apply hyB
                  refine Finset.mem_image.mpr ⟨yB i0, Finset.mem_univ _, ?_⟩
                  ext i
                  by_cases hi : i = i0
                  · subst hi; simp
                  · simp [hi, hall i hi]
                simp [B, hnot]
              rw [← Finset.sum_subset (Finset.subset_univ S_pB) (fun yB _ hyB => hzero yB hyB)]
              rw [Finset.sum_image (fun r1 _ r2 _ h => by simpa using congr_fun h i0)]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hcond : ∀ i : Fin n, i ≠ i0 → pB i = Function.update pB i0 r i :=
                fun i hi => (Function.update_of_ne hi r pB).symm
              dsimp only [B]
              split_ifs
              · simp only [Function.update_self]
              · contradiction
            · intro yA _ hyA; simp [Ne.symm hyA]
            · intro h; exact absurd (Finset.mem_univ pA) h
          simp_rw [hinner]
          let S_qB : Finset (G2 n) := Finset.univ.image (fun s : ZMod 2 => Function.update qB i0 s)
          have hzero : ∀ xB : G2 n, xB ∉ S_qB →
              (∑ r : ZMod 2, ((1 / 2 : ℂ) * pauli2 g (pB i0) r) *
                prodIsoState (fun _ : Fin n => 2) F' (pA, Function.update pB i0 r) (qA, xB)) *
              star (B g qB xB) = 0 := by
            intro xB hxB
            have hnot : ¬ (∀ i : Fin n, i ≠ i0 → qB i = xB i) := by
              intro hall
              apply hxB
              refine Finset.mem_image.mpr ⟨xB i0, Finset.mem_univ _, ?_⟩
              ext i
              by_cases hi : i = i0
              · subst hi; simp
              · simp [hi, hall i hi]
            simp [B, hnot]
          rw [← Finset.sum_subset (Finset.subset_univ S_qB) (fun xB _ hxB => hzero xB hxB)]
          rw [Finset.sum_image (fun s1 _ s2 _ h => by simpa using congr_fun h i0)]
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          have hcond : ∀ i : Fin n, i ≠ i0 → qB i = Function.update qB i0 s i :=
            fun i hi => (Function.update_of_ne hi s qB).symm
          dsimp only [B]
          split_ifs
          · simp only [Function.update_self]
          · contradiction
        · intro xA _ hxA; simp [Ne.symm hxA]
        · intro h; exact absurd (Finset.mem_univ qA) h
      simp_rw [hcollapse]
      let rest : ℂ := ∏ i ∈ Finset.univ.erase i0,
        isoStateZ 2 (F' i) (pA i, pB i) (qA i, qB i)
      have hfactor : ∀ r s : ZMod 2,
          prodIsoState (fun _ : Fin n => 2) F' (pA, Function.update pB i0 r)
            (qA, Function.update qB i0 s) =
          isoStateZ 2 (F' i0) (pA i0, r) (qA i0, s) * rest := fun r s => by
        unfold prodIsoState
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
        simp only [Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
        simp [hne]
      simp_rw [hfactor]
      have hpull : (∑ g : Fin 4, ∑ r : ZMod 2, ∑ s : ZMod 2,
          ((1 / 2 : ℂ) * pauli2 g (pB i0) r) *
            (isoStateZ 2 (F' i0) (pA i0, r) (qA i0, s) * rest) *
            star ((1 / 2 : ℂ) * pauli2 g (qB i0) s)) =
          (∑ g : Fin 4, ∑ r : ZMod 2, ∑ s : ZMod 2,
            ((1 / 2 : ℂ) * pauli2 g (pB i0) r) *
              isoStateZ 2 (F' i0) (pA i0, r) (qA i0, s) *
              star ((1 / 2 : ℂ) * pauli2 g (qB i0) s)) * rest := by
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun r _ =>
          Finset.sum_congr rfl fun s _ => by ring
      rw [hpull, single_qubit_pauli_depol]
      unfold prodIsoState
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      simp only [Function.update_self]
      congr 1
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
      simp [hne]
    have hsn_depol : IsSchmidtNumberLe k (prodIsoState (fun _ : Fin n => 2) (Function.update F' i0 (1 / 4))) := by
      rw [← hkraus]
      exact isSchmidtNumberLe_sep_kraus (fun _ : Fin 4 => (1 : Matrix (G2 n) (G2 n) ℂ)) B hsn
    let t : ℝ := (F i0 - 1 / 4) / (F0' - 1 / 4)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden_pos)
    have ht1 : 0 ≤ 1 - t := by
      have : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      linarith
    have hconv : prodIsoState (fun _ : Fin n => 2) F =
        ((t : ℝ) : ℂ) • prodIsoState (fun _ : Fin n => 2) F' +
        (((1 - t : ℝ) : ℂ)) • prodIsoState (fun _ : Fin n => 2) (Function.update F' i0 (1 / 4)) := by
      ext ⟨pA, pB⟩ ⟨qA, qB⟩
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, prodIsoState]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest1 : ∏ i ∈ Finset.univ.erase i0, isoStateZ 2 (F' i) (pA i, pB i) (qA i, qB i) =
          ∏ i ∈ Finset.univ.erase i0, isoStateZ 2 (F i) (pA i, pB i) (qA i, qB i) :=
        Finset.prod_congr rfl fun i hi => by simp [F', Finset.ne_of_mem_erase hi]
      have hrest2 : ∏ i ∈ Finset.univ.erase i0,
            isoStateZ 2 (Function.update F' i0 (1 / 4) i) (pA i, pB i) (qA i, qB i) =
          ∏ i ∈ Finset.univ.erase i0, isoStateZ 2 (F i) (pA i, pB i) (qA i, qB i) :=
        Finset.prod_congr rfl fun i hi => by simp [F', Finset.ne_of_mem_erase hi]
      rw [hrest1, hrest2]
      have hF0_lin : t * F0' + (1 - t) * (1 / 4 : ℝ) = F i0 := by
        have hden_ne : F0' - 1 / 4 ≠ 0 := ne_of_gt hden_pos
        have hlin : t * (F0' - 1 / 4) = F i0 - 1 / 4 := div_mul_cancel₀ _ hden_ne
        linarith
      have hsite0 : isoStateZ 2 (F i0) (pA i0, pB i0) (qA i0, qB i0) =
          ((t : ℝ) : ℂ) * isoStateZ 2 (F' i0) (pA i0, pB i0) (qA i0, qB i0) +
          (((1 - t : ℝ) : ℂ)) * isoStateZ 2 (Function.update F' i0 (1 / 4) i0) (pA i0, pB i0) (qA i0, qB i0) := by
        simp only [F', Function.update_self, isoStateZ]
        rw [← hF0_lin]
        push_cast
        ring
      rw [hsite0]; ring
    rw [hconv]
    exact isSchmidtNumberLe_convex ht0 ht1 hsn hsn_depol

/-- Master region theorem for `rank-five-four-copy-heterogeneous-surfaces`:
for any `(f, δ)` with all 10 sorted Bernstein representatives certified,
1. Every `F` with `F_0, F_1, F_2 ∈ [f - δ, f + δ]` and `1/4 ≤ F_3 ≤ F_4^*` has `SN ≤ 5`.
2. Whenever `∏ (2 F_i) > 4` (with `F_i ∈ [0, 1]`), `¬ IsSchmidtNumberLe 4`, so `SN = 5`.
3. In particular, every point on the surface `F_3 = F_4^*` satisfies `1/4 ≤ F_4^* ≤ 1` and
   has exact Schmidt number 5 (`IsSchmidtNumberLe 5 ∧ ¬ IsSchmidtNumberLe 4`). -/
theorem hetSurface_region_theorem (f δ : ℝ)
    (hδ : 0 < δ) (hlo : (1 / 2 : ℝ) < f - δ) (hhi : f + δ ≤ 1)
    (hC_gt4 : (4 : ℝ) < (2 * f) ^ 4)
    (hF4_lo : (1 / 4 : ℝ) ≤ (2 * f) ^ 4 / (2 * (2 * (f + δ)) ^ 3))
    (hF4_hi : (2 * f) ^ 4 / (2 * (2 * (f - δ)) ^ 3) ≤ 1)
    (hSorted : ∀ a0 a1 a2 : Fin 3, a0 ≤ a1 → a1 ≤ a2 → HasGramFactorMix (bTarget f δ (fn3 a0 a1 a2))) :
    ∀ F : Fin 4 → ℝ,
      (∀ i : Fin 3, f - δ ≤ F i.castSucc ∧ F i.castSucc ≤ f + δ) →
      let F4_star : ℝ := (2 * f) ^ 4 / (2 * (2 * F 0) * (2 * F 1) * (2 * F 2))
      ((1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1) ∧
      ((1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        (4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F))) ∧
      (F 3 = F4_star →
        IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F)) := by
  intro F hF F4_star
  have hF0_lo : f - δ ≤ F 0 := (hF 0).1
  have hF1_lo : f - δ ≤ F 1 := (hF 1).1
  have hF2_lo : f - δ ≤ F 2 := (hF 2).1
  have hF0_hi : F 0 ≤ f + δ := (hF 0).2
  have hF1_hi : F 1 ≤ f + δ := (hF 1).2
  have hF2_hi : F 2 ≤ f + δ := (hF 2).2
  have hP_lo : (2 * (f - δ)) ^ 3 ≤ (2 * F 0) * (2 * F 1) * (2 * F 2) := by
    have ha : 0 < 2 * (f - δ) := by linarith
    have h0 : 2 * (f - δ) ≤ 2 * F 0 := by linarith
    have h1 : 2 * (f - δ) ≤ 2 * F 1 := by linarith
    have h2 : 2 * (f - δ) ≤ 2 * F 2 := by linarith
    have h01 : (2 * (f - δ)) ^ 2 ≤ (2 * F 0) * (2 * F 1) := by nlinarith
    have h012 : (2 * (f - δ)) ^ 3 ≤ ((2 * F 0) * (2 * F 1)) * (2 * F 2) := by nlinarith
    linarith
  have hP_hi : (2 * F 0) * (2 * F 1) * (2 * F 2) ≤ (2 * (f + δ)) ^ 3 := by
    have ha : 0 < 2 * F 0 := by linarith
    have hb : 0 < 2 * F 1 := by linarith
    have hc : 0 < 2 * F 2 := by linarith
    have h0 : 2 * F 0 ≤ 2 * (f + δ) := by linarith
    have h1 : 2 * F 1 ≤ 2 * (f + δ) := by linarith
    have h2 : 2 * F 2 ≤ 2 * (f + δ) := by linarith
    have h01 : (2 * F 0) * (2 * F 1) ≤ (2 * (f + δ)) ^ 2 := by nlinarith
    have h012 : ((2 * F 0) * (2 * F 1)) * (2 * F 2) ≤ (2 * (f + δ)) ^ 3 := by nlinarith
    linarith
  have hP_pos : 0 < (2 * F 0) * (2 * F 1) * (2 * F 2) := by
    have : 0 < (2 * (f - δ)) ^ 3 := pow_pos (by linarith) 3
    linarith
  have hF4_bounds : (1 / 4 : ℝ) ≤ F4_star ∧ F4_star ≤ 1 := by
    constructor
    · refine le_trans hF4_lo ?_
      dsimp only [F4_star]
      have hden_le : 2 * (2 * F 0) * (2 * F 1) * (2 * F 2) ≤ 2 * (2 * (f + δ)) ^ 3 := by linarith
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hden_le
    · refine le_trans ?_ hF4_hi
      dsimp only [F4_star]
      have hden_ge : 2 * (2 * (f - δ)) ^ 3 ≤ 2 * (2 * F 0) * (2 * F 1) * (2 * F 2) := by linarith
      have hden_pos : 0 < 2 * (2 * (f - δ)) ^ 3 := by
        have : 0 < (2 * (f - δ)) ^ 3 := pow_pos (by linarith) 3
        linarith
      exact div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
  have hSurf_sn5 : IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin 4 => 2) (Function.update F 3 F4_star)) := by
    refine bernstein_surface_isSchmidtNumberLe_five f δ hδ (by linarith) hSorted
      (Function.update F 3 F4_star) ?_ ?_
    · intro i
      have hne : i.castSucc ≠ (3 : Fin 4) := Fin.castSucc_ne_last i
      simpa [hne] using hF i
    · simp only [Function.update_self]
      have h0 : Function.update F 3 F4_star 0 = F 0 := Function.update_of_ne (by decide) _ _
      have h1 : Function.update F 3 F4_star 1 = F 1 := Function.update_of_ne (by decide) _ _
      have h2 : Function.update F 3 F4_star 2 = F 2 := Function.update_of_ne (by decide) _ _
      rw [h0, h1, h2]
  have hnot4_of_prod : (1 / 4 : ℝ) ≤ F 3 → F 3 ≤ F4_star →
      4 < ∏ i : Fin 4, (2 * F i) → ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin 4 => 2) F) := by
    intro h3lo h3hi hgt4 h4
    have hF01 : ∀ i : Fin 4, 0 ≤ F i ∧ F i ≤ 1 := fun i => by
      fin_cases i
      · change 0 ≤ F 0 ∧ F 0 ≤ 1; exact ⟨by linarith, by linarith⟩
      · change 0 ≤ F 1 ∧ F 1 ≤ 1; exact ⟨by linarith, by linarith⟩
      · change 0 ≤ F 2 ∧ F 2 ≤ 1; exact ⟨by linarith, by linarith⟩
      · change 0 ≤ F 3 ∧ F 3 ≤ 1; exact ⟨by linarith, by linarith [hF4_bounds.2]⟩
    have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin 4 => 2)
      (fun _ => le_rfl) F hF01).1 4 h4
    have hlb' : ∏ i : Fin 4, max (1 : ℝ) (2 * F i) ≤ 4 := by simpa using hlb
    have hprod_le : ∏ i : Fin 4, (2 * F i) ≤ ∏ i : Fin 4, max (1 : ℝ) (2 * F i) := by
      rw [Fin.prod_univ_four, Fin.prod_univ_four]
      have h0 : 0 ≤ 2 * F 0 := by linarith [(hF01 0).1]
      have h1 : 0 ≤ 2 * F 1 := by linarith [(hF01 1).1]
      have h2 : 0 ≤ 2 * F 2 := by linarith [(hF01 2).1]
      have h3 : 0 ≤ 2 * F 3 := by linarith [(hF01 3).1]
      have m0 : 2 * F 0 ≤ max 1 (2 * F 0) := le_max_right _ _
      have m1 : 2 * F 1 ≤ max 1 (2 * F 1) := le_max_right _ _
      have m2 : 2 * F 2 ≤ max 1 (2 * F 2) := le_max_right _ _
      have m3 : 2 * F 3 ≤ max 1 (2 * F 3) := le_max_right _ _
      have p01 : (2 * F 0) * (2 * F 1) ≤ max 1 (2 * F 0) * max 1 (2 * F 1) :=
        mul_le_mul m0 m1 h1 (le_trans h0 m0)
      have p012 : (2 * F 0) * (2 * F 1) * (2 * F 2) ≤ max 1 (2 * F 0) * max 1 (2 * F 1) * max 1 (2 * F 2) :=
        mul_le_mul p01 m2 h2 (le_trans (mul_nonneg h0 h1) p01)
      exact mul_le_mul p012 m3 h3 (le_trans (mul_nonneg (mul_nonneg h0 h1) h2) p012)
    linarith
  refine ⟨hF4_bounds, ?_, ?_⟩
  · intro h3lo h3hi
    exact ⟨prodIsoState_depolarize_site (3 : Fin 4) F F4_star h3lo h3hi hSurf_sn5,
      hnot4_of_prod h3lo h3hi⟩
  · intro h3eq
    have hprod_eq : ∏ i : Fin 4, (2 * F i) = (2 * f) ^ 4 := by
      rw [Fin.prod_univ_four, h3eq]
      dsimp only [F4_star]
      have h0ne : F 0 ≠ 0 := by linarith
      have h1ne : F 1 ≠ 0 := by linarith
      have h2ne : F 2 ≠ 0 := by linarith
      field_simp [h0ne, h1ne, h2ne]
    exact ⟨prodIsoState_depolarize_site (3 : Fin 4) F F4_star (by linarith [hF4_bounds.1]) (by linarith) hSurf_sn5,
      hnot4_of_prod (by linarith [hF4_bounds.1]) (by linarith) (by linarith)⟩

end IsotropicZeroErrorSchmidt.HetSurfCore
