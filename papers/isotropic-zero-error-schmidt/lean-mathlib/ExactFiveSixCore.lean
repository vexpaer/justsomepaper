import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore
import GramFactorCertCore

/-!
# Exact Rank-5 Bell-Threshold Core for `n = 5, 6` (`rank-five-exact-five-six`)

Shared Lean 4.36.0 + Mathlib infrastructure for `papers/isotropic-zero-error-schmidt/rank-five-exact-five-six`:
1. Symmetric `5 × 5` integer adjugate matrix `Mat5`, fast `projMomentsTree` using pre-multiplied
   `Y = A X` (`5` integer multiplications per entry), and exact soundness (`projMomentsTree_D_eq`,
   `projMomentsTree_walsh_eq`).
2. `checkGramAdj`: pure-integer kernel check certifying `d > 0`, `Aᵀ = A`, and `(Xᵀ X) A = d I`,
   together with `exists_sqrt_of_checkGramAdj` (via real spectral decomposition) proving
   `∃ S, S * Sᵀ = A`, so `P = X A Xᵀ = (X S) (X S)ᵀ` is an exact rank-5 real Gram factor.
3. `exactProjector_surface_isSchmidtNumberLe_five`: surface Neumann certificate on the
   `(2^n - 1) × (2^n - 1)` submatrix (embedded via the `allOnes` identity padding trick so all
   `GramFactorCertCore` tree checkers apply verbatim), recovering the omitted full-mask row
   from `∑ U, R_U(P) = 5` and `∏ i, (2 F_i) = 5`.
4. `prodIsoState_depolarize_site0`: single-site local Pauli depolarization reducing `F' 0`
   down to `F 0` (`1/4 ≤ F 0 ≤ F' 0`) without increasing `IsSchmidtNumberLe k`.
5. `exactEndpoint_box_criterion`: unconditional master theorem proving:
   - `sSup { F ∈ [0, 1] | IsSchmidtNumberLe 5 (prodIsoState (fun _ => 2) (fun _ => F)) } = f_n`
   - `IsSchmidtNumberLe 5 (prodIsoState (fun _ => 2) (fun _ => f_n))` and `¬ IsSchmidtNumberLe 4 ...`
   - For all `|F_i - f_n| ≤ 10^{-16}`:
     `(IsSchmidtNumberLe 5 ... ∧ ¬ IsSchmidtNumberLe 4 ...) ↔ ∏ i, (2 * F i) ≤ 5`
     and `¬ HasFactorWidthLe 5 (coherenceKernel (fun _ => 2) (fun i => 2 * F i - 1))`.
-/

namespace IsotropicZeroErrorSchmidt.ExactFiveSixCore

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore
  IsotropicZeroErrorSchmidt.GramFactorCertCore

/-! ### Part 1: `5 × 5` Integer Matrices, `projMomentsTree`, and Spectral Square Root -/

/-- A `5 × 5` integer matrix stored as 5 `Vec5` rows. -/
structure Mat5 where
  r0 : Vec5
  r1 : Vec5
  r2 : Vec5
  r3 : Vec5
  r4 : Vec5
  deriving DecidableEq, Repr

/-- Index a `Mat5` row by `Fin 5`. -/
def Mat5.row (A : Mat5) : Fin 5 → Vec5
  | ⟨0, _⟩ => A.r0
  | ⟨1, _⟩ => A.r1
  | ⟨2, _⟩ => A.r2
  | ⟨3, _⟩ => A.r3
  | ⟨4, _⟩ => A.r4

/-- Evaluate a `Mat5` as a real `5 × 5` matrix. -/
def evalMat5 (A : Mat5) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j => ((A.row i).get j : ℝ)

/-- Multiply a `Mat5` by a `Vec5` in `ℤ`. -/
def Vec5.matMul (A : Mat5) (v : Vec5) : Vec5 :=
  ⟨Vec5.dot A.r0 v, Vec5.dot A.r1 v, Vec5.dot A.r2 v, Vec5.dot A.r3 v, Vec5.dot A.r4 v⟩

lemma Vec5.matMul_get (A : Mat5) (v : Vec5) (i : Fin 5) :
    ((Vec5.matMul A v).get i : ℝ) = ∑ j : Fin 5, evalMat5 A i j * (v.get j : ℝ) := by
  fin_cases i <;>
    simp [Vec5.matMul, Vec5.get, Mat5.row, evalMat5, Vec5.dot_eq_sum]

lemma Vec5.dot_matMul_eq (A : Mat5) (hSym : (evalMat5 A)ᵀ = evalMat5 A) (u v : Vec5) :
    (Vec5.dot (Vec5.matMul A u) v : ℝ) =
      ∑ i : Fin 5, (∑ j : Fin 5, (u.get j : ℝ) * evalMat5 A j i) * (v.get i : ℝ) := by
  rw [Vec5.dot_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Vec5.matMul_get]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hij : evalMat5 A i j = evalMat5 A j i := by
    have := congr_fun (congr_fun hSym j) i
    simpa [Matrix.transpose_apply] using this
  rw [hij, mul_comm]

/-- Compute `(Xᵀ * X) i j` in `ℤ` directly from a `BinTree Vec5 n`. -/
def gramTree5 : {n : ℕ} → BinTree Vec5 n → Fin 5 → Fin 5 → ℤ
  | 0, .leaf v, i, j => v.get i * v.get j
  | _ + 1, .node l r, i, j => gramTree5 l i j + gramTree5 r i j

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
      left_inv := fun x => by ext i; refine Fin.cases ?_ ?_ i <;> simp
      right_inv := fun p => by ext <;> simp }
  rw [Fintype.sum_equiv e f (fun p => f (Fin.cons p.1 p.2)) (fun x => by
    dsimp only [e, Equiv.coe_fn_mk]
    congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp)]
  rw [Fintype.sum_prod_type, sum_zmod2']

lemma gramTree5_eq : {n : ℕ} → (X : BinTree Vec5 n) → (i j : Fin 5) →
    (gramTree5 X i j : ℝ) = ((evalVec5 X)ᵀ * evalVec5 X) i j
  | 0, .leaf v, i, j => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    simp only [gramTree5, evalVec5, Matrix.mul_apply, Matrix.transpose_apply, hu,
      Finset.sum_singleton, evalTree, Int.cast_mul]
  | _ + 1, .node l r, i, j => by
    simp only [gramTree5, Int.cast_add, gramTree5_eq l i j, gramTree5_eq r i j]
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    rw [sum_G2_succ']
    simp only [evalVec5, evalTree, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, one_ne_zero]

/-- Pure-integer Boolean check certifying `d > 0`, `Aᵀ = A`, and `(Xᵀ X) A = d I`. -/
def checkGramAdj {n : ℕ} (X : BinTree Vec5 n) (A : Mat5) (d : ℤ) : Bool :=
  decide (0 < d) &&
  (List.finRange 5).all fun i =>
    (List.finRange 5).all fun j =>
      decide ((A.row i).get j = (A.row j).get i) &&
      decide (∑ k : Fin 5, gramTree5 X i k * (A.row k).get j = if i = j then d else 0)

lemma checkGramAdj_sound {n : ℕ} (X : BinTree Vec5 n) (A : Mat5) (d : ℤ)
    (h : checkGramAdj X A d = true) :
    (0 : ℝ) < (d : ℝ) ∧
    (evalMat5 A)ᵀ = evalMat5 A ∧
    ((evalVec5 X)ᵀ * evalVec5 X) * evalMat5 A = (d : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ) := by
  unfold checkGramAdj at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_true_left] at h
  rcases h with ⟨hd, hmat⟩
  refine ⟨by exact_mod_cast hd, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, evalMat5]
    exact_mod_cast (hmat j i).1
  · ext i j
    have hij := (hmat i j).2
    have hijR : (∑ k : Fin 5, (gramTree5 X i k : ℝ) * ((A.row k).get j : ℝ)) =
        if i = j then (d : ℝ) else 0 := by
      have hcast : ((∑ k : Fin 5, gramTree5 X i k * (A.row k).get j : ℤ) : ℝ) =
          ((if i = j then d else 0 : ℤ) : ℝ) := by exact_mod_cast hij
      simpa [Int.cast_sum, Int.cast_mul, apply_ite] using hcast
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [← hijR]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gramTree5_eq X i k]; rfl

/-- If `checkGramAdj X A d = true`, then `evalMat5 A` is symmetric positive semidefinite
and admits a real square root `S : Matrix (Fin 5) (Fin 5) ℝ` with `S * Sᵀ = evalMat5 A`. -/
theorem exists_sqrt_of_checkGramAdj {n : ℕ} (X : BinTree Vec5 n) (A : Mat5) (d : ℤ)
    (h : checkGramAdj X A d = true) :
    ∃ S : Matrix (Fin 5) (Fin 5) ℝ, S * Sᵀ = evalMat5 A := by
  rcases checkGramAdj_sound X A d h with ⟨hd, hSym, hGA⟩
  have hHerm : (evalMat5 A).IsHermitian := by
    change (evalMat5 A)ᴴ = evalMat5 A
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hSym
  let U : Matrix (Fin 5) (Fin 5) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin 5) (Fin 5) ℝ)
  have hU_left : Uᵀ * U = 1 := by
    have hU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at hU
  have hspec : evalMat5 A = U * Matrix.diagonal hHerm.eigenvalues * Uᵀ := by
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Function.comp_def] using hHerm.spectral_theorem
  have heig_nn : ∀ k : Fin 5, 0 ≤ hHerm.eigenvalues k := by
    intro k
    let v : Fin 5 → ℝ := fun i => U i k
    have hdiag : dotProduct v (evalMat5 A *ᵥ v) = hHerm.eigenvalues k := by
      have h1 : (Uᵀ * evalMat5 A * U) k k = hHerm.eigenvalues k := by
        conv_lhs => rw [hspec]
        have hassoc : Uᵀ * (U * Matrix.diagonal hHerm.eigenvalues * Uᵀ) * U =
            (Uᵀ * U) * Matrix.diagonal hHerm.eigenvalues * (Uᵀ * U) := by
          simp only [Matrix.mul_assoc]
        rw [hassoc, hU_left, Matrix.one_mul, Matrix.mul_one, Matrix.diagonal_apply_eq]
      rw [← h1]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, v]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hAGA : evalMat5 A * ((evalVec5 X)ᵀ * evalVec5 X) * evalMat5 A = (d : ℝ) • evalMat5 A := by
      have h1 : (evalMat5 A)ᵀ * ((evalVec5 X)ᵀ * evalVec5 X * evalMat5 A) =
          (evalMat5 A)ᵀ * ((d : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) := by rw [hGA]
      rw [hSym, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_assoc] at h1
      simpa [Matrix.mul_assoc] using h1
    have hquad : (d : ℝ) * dotProduct v (evalMat5 A *ᵥ v) =
        ∑ a : G2 n, ((evalVec5 X).mulVec ((evalMat5 A).mulVec v) a) ^ 2 := by
      have hlhs : (d : ℝ) * dotProduct v (evalMat5 A *ᵥ v) =
          dotProduct v (((d : ℝ) • evalMat5 A).mulVec v) := by
        simp only [dotProduct, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [hlhs, ← hAGA]
      have hmv : (evalMat5 A * ((evalVec5 X)ᵀ * evalVec5 X) * evalMat5 A).mulVec v =
          (evalMat5 A)ᵀ.mulVec ((evalVec5 X)ᵀ.mulVec ((evalVec5 X).mulVec ((evalMat5 A).mulVec v))) := by
        rw [hSym]
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hmv, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp only [dotProduct, sq]
    have hsq_nn : 0 ≤ ∑ a : G2 n, ((evalVec5 X).mulVec ((evalMat5 A).mulVec v) a) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hdiag] at hquad
    nlinarith
  refine ⟨U * Matrix.diagonal (fun k => Real.sqrt (hHerm.eigenvalues k)), ?_⟩
  rw [Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hsq : Matrix.diagonal (fun k => Real.sqrt (hHerm.eigenvalues k) * Real.sqrt (hHerm.eigenvalues k)) =
      Matrix.diagonal hHerm.eigenvalues := by
    congr 1; ext k; exact Real.mul_self_sqrt (heig_nn k)
  rw [hsq, ← Matrix.mul_assoc]
  exact hspec.symm

/-- Strict kernel-level continuation forcing a `Vec5` value to constructor normal form once. -/
def withVec5 {α : Type*} (v : Vec5) (k : Vec5 → α) : α :=
  match v with
  | ⟨a, b, c, d, e⟩ =>
    withInt a fun a' =>
    withInt b fun b' =>
    withInt c fun c' =>
    withInt d fun d' =>
    withInt e fun e' =>
      k ⟨a', b', c', d', e'⟩

lemma withVec5_eq {α : Type*} (v : Vec5) (k : Vec5 → α) : withVec5 v k = k v := by
  rcases v with ⟨a, b, c, d, e⟩
  simp only [withVec5, withInt_eq]

/-- Strict kernel-level continuation forcing all leaves of a `BinTree Vec5 n` to normal form once. -/
def withTreeV {α : Type*} : {n : ℕ} → BinTree Vec5 n → (BinTree Vec5 n → α) → α
  | 0, .leaf v, k => withVec5 v fun v' => k (.leaf v')
  | _ + 1, .node l r, k => withTreeV l fun l' => withTreeV r fun r' => k (.node l' r')

lemma withTreeV_eq {α : Type*} : {n : ℕ} → (t : BinTree Vec5 n) → (k : BinTree Vec5 n → α) →
    withTreeV t k = k t
  | 0, .leaf v, k => withVec5_eq v _
  | _ + 1, .node l r, k => by
    simp only [withTreeV]
    rw [withTreeV_eq l, withTreeV_eq r]

/-- Single `bs`-summand of `projWeightTree`, using pre-multiplied `Y = mapTree (Vec5.matMul A) X`. -/
def projWeightTerm {n : ℕ} (Y X : BinTree Vec5 n) (bs : Bits n) : BinTree ℤ n :=
  orCollapse bs (mapTree sqInt (fwhtTree (zipTree Vec5.dot (swapTree bs Y) X)))

/-- Unnormalized Pauli-support weight tree of `P = X A Xᵀ`. -/
def projWeightTree {n : ℕ} (X : BinTree Vec5 n) (A : Mat5) : BinTree ℤ n :=
  withTreeV (mapTree (Vec5.matMul A) X) (fun Y => sumOverBits (projWeightTerm Y X))

/-- Exact unnormalized Walsh-moment tree of `P = X A Xᵀ`. -/
def projMomentsTree {n : ℕ} (X : BinTree Vec5 n) (A : Mat5) : BinTree ℤ n :=
  withTree (projWeightTree X A) fwhtTree

private lemma sumTree_sumOverBits' {n : ℕ} :
    {m : ℕ} → (f : Bits m → BinTree ℤ n) →
      (sumTree (sumOverBits f) : ℝ) = ∑ x : G2 m, (sumTree (f (bitsOfG2 x)) : ℝ)
  | 0, f => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]; rfl
  | _ + 1, f => by
    rw [sum_G2_succ']
    simp only [sumOverBits, sumTree_zipAdd, Int.cast_add, bitsOfG2, Fin.cons_zero, Fin.cons_succ,
      ne_eq, not_true_eq_false, decide_false, one_ne_zero, not_false_eq_true, decide_true]
    rw [sumTree_sumOverBits', sumTree_sumOverBits']

private lemma evalTree_fwht_sumOverBits' {n : ℕ} (z : G2 n) :
    {m : ℕ} → (f : Bits m → BinTree ℤ n) →
      ((evalTree (fwhtTree (sumOverBits f)) z : ℤ) : ℝ) =
        ∑ x : G2 m, ((evalTree (fwhtTree (f (bitsOfG2 x))) z : ℤ) : ℝ)
  | 0, f => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]; rfl
  | _ + 1, f => by
    rw [sum_G2_succ']
    simp only [sumOverBits, fwhtTree_zipAdd, evalTree_zipTree, Int.cast_add, bitsOfG2,
      Fin.cons_zero, Fin.cons_succ, ne_eq, not_true_eq_false, decide_false,
      one_ne_zero, not_false_eq_true, decide_true]
    rw [evalTree_fwht_sumOverBits' z, evalTree_fwht_sumOverBits' z]

private lemma evalMat_triple_apply {n : ℕ} (X : BinTree Vec5 n) (A : Mat5) (a b : G2 n) :
    (evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ) a b =
      ∑ i : Fin 5, (∑ j : Fin 5, ((evalTree X a).get j : ℝ) * evalMat5 A j i) *
        ((evalTree X b).get i : ℝ) := by
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Matrix.transpose_apply]
  rfl

set_option maxHeartbeats 400000 in
/-- Exact denominator identity for `projMomentsTree X A` at `0`. -/
theorem projMomentsTree_D_eq {n : ℕ} (X : BinTree Vec5 n) (A : Mat5)
    (hSym : (evalMat5 A)ᵀ = evalMat5 A) :
    ((evalTree (projMomentsTree X A) 0 : ℤ) : ℝ) =
      (2 : ℝ) ^ n * ∑ a : G2 n, ∑ b : G2 n, (evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ) a b ^ 2 := by
  unfold projMomentsTree projWeightTree
  rw [withTree_eq, evalTree_fwhtTree_zero, withTreeV_eq, sumTree_sumOverBits']
  let P : Matrix (G2 n) (G2 n) ℝ := evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ
  change (∑ x : G2 n, (sumTree (projWeightTerm (mapTree (Vec5.matMul A) X) X (bitsOfG2 x)) : ℝ)) =
      (2 : ℝ) ^ n * ∑ a : G2 n, ∑ b : G2 n, P a b ^ 2
  have hterm : ∀ x : G2 n,
      (sumTree (projWeightTerm (mapTree (Vec5.matMul A) X) X (bitsOfG2 x)) : ℝ) =
      (2 : ℝ) ^ n * ∑ a : G2 n, P (a + x) a ^ 2 := by
    intro x
    unfold projWeightTerm
    rw [mapTree_sqInt, sumTree_orCollapse, sumTree_sq_fwhtTree,
      Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
    congr 1
    rw [sumTree_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalTree_mapTree, evalTree_zipTree, evalTree_swapTree, evalBits_bitsOfG2,
      Int.cast_mul, evalTree_mapTree, Vec5.dot_matMul_eq A hSym, ← evalMat_triple_apply, sq]
  simp_rw [hterm]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let eAdd : G2 n ≃ G2 n := Equiv.addLeft a
  have hsub := Fintype.sum_equiv eAdd
    (fun x : G2 n => P (a + x) a ^ 2)
    (fun b : G2 n => P b a ^ 2) (fun _ => rfl)
  rw [hsub]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsymm : P b a = P a b := by
    have hT : Pᵀ = P := by
      dsimp only [P]
      rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hSym,
        Matrix.mul_assoc]
    have := congr_fun (congr_fun hT a) b
    simpa [Matrix.transpose_apply] using this
  rw [hsymm]

/-- Exact Walsh-moment identity for `projMomentsTree X A`. -/
theorem projMomentsTree_walsh_eq {n : ℕ} (X : BinTree Vec5 n) (A : Mat5)
    (hSym : (evalMat5 A)ᵀ = evalMat5 A) (U : Finset (Fin n))
    (hD : ((evalTree (projMomentsTree X A) 0 : ℤ) : ℝ) ≠ 0) :
    gramWalshMoment (evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ) U =
      ((evalTree (projMomentsTree X A) (indVec U) : ℤ) : ℝ) /
        ((evalTree (projMomentsTree X A) 0 : ℤ) : ℝ) := by
  have hnum : ((evalTree (projMomentsTree X A) (indVec U) : ℤ) : ℝ) =
      ∑ x : G2 n, ∑ z : G2 n,
        ((-1 : ℝ) ^ (U ∩ pauliSupp x z).card) *
        (∑ a : G2 n, pauliSign a z * (evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ) (a + x) a) ^ 2 := by
    unfold projMomentsTree projWeightTree
    rw [withTree_eq, withTreeV_eq, evalTree_fwht_sumOverBits']
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [projWeightTerm]
    rw [mapTree_sqInt, evalTree_fwht_orCollapse, evalBits_bitsOfG2]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [evalTree_mapTree]
    push_cast
    rw [evalTree_fwhtTree, sq]
    have hsum : (∑ a : G2 n, pauliSign a z *
        ((evalTree (zipTree Vec5.dot (swapTree (bitsOfG2 x) (mapTree (Vec5.matMul A) X)) X) a : ℤ) : ℝ)) =
        ∑ a : G2 n, pauliSign a z * (evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ) (a + x) a := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [evalTree_zipTree, evalTree_swapTree, evalBits_bitsOfG2,
        evalTree_mapTree, Vec5.dot_matMul_eq A hSym, ← evalMat_triple_apply]
    rw [hsum]
  unfold gramWalshMoment
  rw [hnum, projMomentsTree_D_eq X A hSym]
  have hD' : (2 : ℝ) ^ n * ∑ a : G2 n, ∑ b : G2 n,
      (evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ) a b ^ 2 ≠ 0 := by
    rwa [← projMomentsTree_D_eq X A hSym]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hF : ∑ a : G2 n, ∑ b : G2 n, (evalVec5 X * evalMat5 A * (evalVec5 X)ᵀ) a b ^ 2 ≠ 0 :=
    right_ne_zero_of_mul hD'
  field_simp [h2n, hF]

/-! ### Part 2: Exact Surface Neumann Certificate (All-Ones Identity Padding) -/

/-- The all-ones vector in `G2 n`, corresponding to the full mask `Finset.univ`. -/
def allOnes (n : ℕ) : G2 n := fun _ => 1

lemma indVec_univ (n : ℕ) : indVec (Finset.univ : Finset (Fin n)) = allOnes n := by
  ext i; simp [indVec, allOnes]

/-- Replace the rightmost leaf (`allOnes n`) of a `BinTree α n` with `v` by pure structural recursion. -/
def setRightmost {α : Type*} (v : α) : {n : ℕ} → BinTree α n → BinTree α n
  | 0, .leaf _ => .leaf v
  | _ + 1, .node l r => .node l (setRightmost v r)

/-- Perfect binary tree of depth `n` with `1` at `allOnes n` and `0` elsewhere. -/
def unitRightmost : (n : ℕ) → BinTree ℤ n
  | 0 => .leaf 1
  | n + 1 => .node (zeroTree n) (unitRightmost n)

private lemma evalTree_zeroTree_aux : {n : ℕ} → (u : G2 n) → evalTree (zeroTree n) u = 0
  | 0, _ => rfl
  | _ + 1, u => by
    simp only [zeroTree, evalTree]
    split_ifs <;> exact evalTree_zeroTree_aux _

lemma evalTree_setRightmost {α : Type*} (v : α) :
    {n : ℕ} → (t : BinTree α n) → (u : G2 n) →
      evalTree (setRightmost v t) u = if u = allOnes n then v else evalTree t u
  | 0, .leaf _, u => by
    have hu : u = allOnes 0 := by ext i; exact i.elim0
    simp [setRightmost, evalTree, hu]
  | n + 1, .node l r, u => by
    simp only [setRightmost, evalTree]
    by_cases h0 : u 0 = 0
    · have hne : u ≠ allOnes (n + 1) := fun h => by
        have := congr_fun h 0
        simp [allOnes, h0] at this
      simp [h0, hne]
    · have h1 : u 0 = 1 := by
        rcases zmod2_cases (u 0) with h | h
        · exact absurd h h0
        · exact h
      have hiff : (u = allOnes (n + 1)) ↔ (fun i : Fin n => u i.succ) = allOnes n := by
        constructor
        · intro h; ext i; simpa [allOnes] using congr_fun h i.succ
        · intro h; ext i; refine Fin.cases ?_ ?_ i
          · simpa [allOnes] using h1
          · intro j; simpa [allOnes] using congr_fun h j
      simp only [h0, ↓reduceIte, evalTree_setRightmost v r (fun i => u i.succ), hiff]

lemma evalTree_unitRightmost :
    (n : ℕ) → (u : G2 n) →
      evalTree (unitRightmost n) u = if u = allOnes n then 1 else 0
  | 0, u => by
    have hu : u = allOnes 0 := by ext i; exact i.elim0
    simp [unitRightmost, evalTree, hu]
  | n + 1, u => by
    simp only [unitRightmost, evalTree]
    by_cases h0 : u 0 = 0
    · have hne : u ≠ allOnes (n + 1) := fun h => by
        have := congr_fun h 0
        simp [allOnes, h0] at this
      simp [h0, hne, evalTree_zeroTree_aux]
    · have h1 : u 0 = 1 := by
        rcases zmod2_cases (u 0) with h | h
        · exact absurd h h0
        · exact h
      have hiff : (u = allOnes (n + 1)) ↔ (fun i : Fin n => u i.succ) = allOnes n := by
        constructor
        · intro h; ext i; simpa [allOnes] using congr_fun h i.succ
        · intro h; ext i; refine Fin.cases ?_ ?_ i
          · simpa [allOnes] using h1
          · intro j; simpa [allOnes] using congr_fun h j
      simp only [h0, ↓reduceIte, evalTree_unitRightmost n (fun i => u i.succ), hiff]

lemma suppOfG2_allOnes (n : ℕ) : suppOfG2 (allOnes n) = Finset.univ := by
  ext i; simp [suppOfG2, allOnes]

private lemma checkRowErr_sound' {n : ℕ} (M_V Q_err eMax : ℕ) (vRow : BinTree ℤ n)
    (hMV : 0 < M_V) (hQ : 0 < Q_err) :
    {m : ℕ} → (rowIdx : Bits m) → (isDiag : Bool) →
      (cCols : BinTree (BinTree ℤ n) m) → (cDens : BinTree ℤ m) →
      (∀ j : G2 m, 0 < evalTree cDens j) →
      checkRowErr M_V Q_err eMax vRow rowIdx isDiag cCols cDens = true →
      ∑ j : G2 m,
        |(if isDiag && decide (evalBits rowIdx = j) then (1 : ℝ) else 0) -
          (dotTree vRow (evalTree cCols j) : ℝ) / ((M_V : ℝ) * ((evalTree cDens j : ℤ) : ℝ))| ≤
        ((2 ^ m * eMax : ℕ) : ℝ) / (Q_err : ℝ)
  | 0, .nil, isDiag, .leaf cCol, .leaf cDen, hDen, hchk => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]
    have hEq : evalBits Bits.nil = (Fin.elim0 : G2 0) := rfl
    simp only [hEq, decide_true, Bool.and_true, evalTree, pow_zero, one_mul]
    exact checkCellErr_sound M_V Q_err eMax isDiag cDen (dotTree vRow cCol) hMV hQ (hDen Fin.elim0) hchk
  | m + 1, .cons b bs, isDiag, .node cl cr, .node dl dr, hDen, hchk => by
    simp only [checkRowErr, Bool.and_eq_true] at hchk
    rw [sum_G2_succ']
    simp only [evalTree, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, one_ne_zero]
    have hDenL : ∀ j : G2 m, 0 < evalTree dl j := fun j => by
      simpa [evalTree] using hDen (Fin.cons 0 j)
    have hDenR : ∀ j : G2 m, 0 < evalTree dr j := fun j => by
      simpa [evalTree] using hDen (Fin.cons 1 j)
    have hL := checkRowErr_sound' M_V Q_err eMax vRow hMV hQ bs (isDiag && !b) cl dl hDenL hchk.1
    have hR := checkRowErr_sound' M_V Q_err eMax vRow hMV hQ bs (isDiag && b) cr dr hDenR hchk.2
    have hConsEq : ∀ (x y : ZMod 2) (u v : G2 m),
        ((Fin.cons x u : G2 (m + 1)) = Fin.cons y v) ↔ (x = y ∧ u = v) := fun x y u v => by
      constructor
      · intro h
        refine ⟨by simpa using congr_fun h 0, ?_⟩
        ext i; simpa using congr_fun h i.succ
      · rintro ⟨rfl, rfl⟩; rfl
    have hL' : ∀ j : G2 m,
        (isDiag && decide (evalBits (Bits.cons b bs) = Fin.cons 0 j)) =
        ((isDiag && !b) && decide (evalBits bs = j)) := fun j => by
      simp only [evalBits, hConsEq]
      cases b <;> cases isDiag <;> simp
    have hR' : ∀ j : G2 m,
        (isDiag && decide (evalBits (Bits.cons b bs) = Fin.cons 1 j)) =
        ((isDiag && b) && decide (evalBits bs = j)) := fun j => by
      simp only [evalBits, hConsEq]
      cases b <;> cases isDiag <;> simp
    simp_rw [hL', hR']
    have hsum : ((2 ^ m * eMax : ℕ) : ℝ) / (Q_err : ℝ) + ((2 ^ m * eMax : ℕ) : ℝ) / (Q_err : ℝ) =
        ((2 ^ (m + 1) * eMax : ℕ) : ℝ) / (Q_err : ℝ) := by
      rw [pow_succ]; push_cast; ring
    linarith

private lemma checkRowsErr_sound' {n : ℕ} (M_V Q_err eMax : ℕ)
    (cCols : BinTree (BinTree ℤ n) n) (cDens : BinTree ℤ n) :
    {m : ℕ} → (pfx : Bits m → Bits n) → (vRows : BinTree (BinTree ℤ n) m) →
      checkRowsErr M_V Q_err eMax cCols cDens pfx vRows = true →
      ∀ i : G2 m, checkRowErr M_V Q_err eMax (evalTree vRows i) (pfx (bitsOfG2 i)) true cCols cDens = true
  | 0, pfx, .leaf vRow, h, i => by
    have hi : bitsOfG2 i = .nil := rfl
    rw [hi]; simpa [checkRowsErr, evalTree] using h
  | _ + 1, pfx, .node l r, h, i => by
    simp only [checkRowsErr, Bool.and_eq_true] at h
    simp only [evalTree, bitsOfG2]
    rcases zmod2_cases (i 0) with hi | hi
    · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
      exact checkRowsErr_sound' M_V Q_err eMax cCols cDens _ l h.1 (fun k => i k.succ)
    · simp only [hi, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      exact checkRowsErr_sound' M_V Q_err eMax cCols cDens _ r h.2 (fun k => i k.succ)

private lemma checkRowsAbs_sound' {n : ℕ} (K_V_num : ℕ) :
    {m : ℕ} → (vRows : BinTree (BinTree ℤ n) m) →
      checkRowsAbs K_V_num vRows = true →
      ∀ i : G2 m, absSumTree (evalTree vRows i) ≤ K_V_num
  | 0, .leaf vRow, h, _ => by
    simp only [checkRowsAbs, decide_eq_true_eq] at h; exact h
  | _ + 1, .node l r, h, i => by
    simp only [checkRowsAbs, Bool.and_eq_true] at h
    simp only [evalTree]
    split_ifs
    · exact checkRowsAbs_sound' K_V_num l h.1 _
    · exact checkRowsAbs_sound' K_V_num r h.2 _

/-- Master surface theorem: certifies `IsSchmidtNumberLe 5 (prodIsoState (fun _ => 2) F)`
for every `F : Fin n → ℝ` on the exact Bell surface `∏ i, (2 * F i) = 5` inside `[f - ε, f + ε]^n`,
using `m` rank-5 orthogonal projectors `P_k = X_k A_k X_kᵀ` with `∑ U, R_U(P_k) = 5`. -/
theorem exactProjector_surface_isSchmidtNumberLe_five {n m : ℕ} (hn : 0 < n)
    (f ε r_base_bound w_min : ℝ)
    (hε : 0 ≤ ε) (hrb : 0 ≤ r_base_bound)
    (hf_lo : 0 ≤ f - ε) (hf_hi : f + ε ≤ 1)
    (X : Fin m → BinTree Vec5 n)
    (A : Fin m → Mat5)
    (d : Fin m → ℤ)
    (hAdj : ∀ k : Fin m, checkGramAdj (X k) (A k) (d k) = true)
    (M : Fin m → BinTree ℤ n)
    (hM : ∀ k : Fin m, projMomentsTree (X k) (A k) = M k)
    (hD_pos : ∀ k : Fin m, 0 < evalTree (M k) 0)
    (hBellSum : ∀ k : Fin m, sumTree (M k) = 5 * evalTree (M k) 0)
    (w_base : Fin m → ℝ)
    (hw_min : ∀ k : Fin m, w_min ≤ w_base k)
    (h_base_match : ∀ c : Fin n,
      |(∑ k : Fin m, w_base k *
          (((cardSumsTree (M k)).getD c.val 0 : ℝ) /
            ((n.choose c.val : ℝ) * ((evalTree (M k) 0 : ℤ) : ℝ)))) -
        (2 * f - 1) ^ c.val| ≤ r_base_bound)
    (pivK : BinTree (Fin m) n)
    (pivP : BinTree (Equiv.Perm (Fin n)) n)
    (h_piv_inj : ∀ j1 j2 : G2 n, j1 ≠ allOnes n → j2 ≠ allOnes n →
      (evalTree pivK j1, evalTree pivP j1) = (evalTree pivK j2, evalTree pivP j2) → j1 = j2)
    (cCols : BinTree (BinTree ℤ n) n)
    (cDens : BinTree ℤ n)
    (hcCols : ∀ j u : G2 n,
      evalTree (evalTree cCols j) u =
        if j = allOnes n then (if u = allOnes n then 1 else 0)
        else (if u = allOnes n then 0 else evalTree (M (evalTree pivK j)) (permG2 (evalTree pivP j) u)))
    (hcDens : ∀ j : G2 n,
      evalTree cDens j = if j = allOnes n then 1 else evalTree (M (evalTree pivK j)) 0)
    (V_tree : BinTree (BinTree ℤ n) n)
    (M_V Q_err eMax K_V_num : ℕ)
    (hMV : 0 < M_V) (hQ : 0 < Q_err)
    (heMax : 2 * (2 ^ n * eMax) ≤ Q_err)
    (h_err : checkRowsErr M_V Q_err eMax cCols cDens id V_tree = true)
    (h_V : checkRowsAbs K_V_num V_tree = true)
    (h_margin : 2 * ((K_V_num : ℝ) / (M_V : ℝ)) * (2 * (n : ℝ) * ε + r_base_bound) ≤
      w_min / (n.factorial : ℝ))
    (F : Fin n → ℝ) (hF : ∀ i : Fin n, |F i - f| ≤ ε)
    (hSurf : ∏ i : Fin n, (2 * F i) = 5) :
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F) := by
  -- Extract real square root `S k` of `evalMat5 (A k)` so `Y k = evalVec5 (X k) * S k` satisfies `Y k * (Y k)ᵀ = P_k`.
  have hS_ex : ∀ k : Fin m, ∃ S : Matrix (Fin 5) (Fin 5) ℝ, S * Sᵀ = evalMat5 (A k) := fun k =>
    exists_sqrt_of_checkGramAdj (X k) (A k) (d k) (hAdj k)
  choose S hS using hS_ex
  let Y : Fin m → Matrix (G2 n) (Fin 5) ℝ := fun k => evalVec5 (X k) * S k
  have hYYT : ∀ k : Fin m, Y k * (Y k)ᵀ = evalVec5 (X k) * evalMat5 (A k) * (evalVec5 (X k))ᵀ := fun k => by
    dsimp only [Y]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (S k), hS k, ← Matrix.mul_assoc]
  have hSym : ∀ k : Fin m, (evalMat5 (A k))ᵀ = evalMat5 (A k) := fun k =>
    (checkGramAdj_sound (X k) (A k) (d k) (hAdj k)).2.1
  let C : Matrix (G2 n) (G2 n) ℝ := fun u j =>
    ((evalTree (evalTree cCols j) u : ℤ) : ℝ) / ((evalTree cDens j : ℤ) : ℝ)
  let V : Matrix (G2 n) (G2 n) ℝ := fun i k =>
    ((evalTree (evalTree V_tree i) k : ℤ) : ℝ) / (M_V : ℝ)
  have hDens_pos : ∀ j : G2 n, 0 < evalTree cDens j := fun j => by
    rw [hcDens j]
    split_ifs
    · norm_num
    · exact hD_pos (evalTree pivK j)
  have hMV_pos : (0 : ℝ) < (M_V : ℝ) := by exact_mod_cast hMV
  have hQ_pos : (0 : ℝ) < (Q_err : ℝ) := by exact_mod_cast hQ
  have h_V_bound : ∀ i : G2 n, ∑ k : G2 n, |V i k| ≤ (K_V_num : ℝ) / (M_V : ℝ) := by
    intro i
    have hrow := checkRowsAbs_sound' K_V_num V_tree h_V i
    have hsum : ∑ k : G2 n, |V i k| = (absSumTree (evalTree V_tree i) : ℝ) / (M_V : ℝ) := by
      rw [absSumTree_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [V, abs_div, abs_of_pos hMV_pos]
    rw [hsum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrow) (le_of_lt hMV_pos)
  have h_err_bound : ∀ i : G2 n, ∑ j : G2 n, |(1 - V * C) i j| ≤ 1 / 2 := by
    intro i
    have hrow_chk := checkRowsErr_sound' M_V Q_err eMax cCols cDens id V_tree h_err i
    have hrow_le : ((2 ^ n * eMax : ℕ) : ℝ) / (Q_err : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 2)]
      have hnat : ((2 * (2 ^ n * eMax) : ℕ) : ℝ) ≤ (Q_err : ℝ) := by exact_mod_cast heMax
      push_cast at hnat ⊢
      linarith
    have hcell : ∀ j : G2 n,
        (1 - V * C) i j =
        (if true && decide (evalBits (bitsOfG2 i) = j) then (1 : ℝ) else 0) -
          (dotTree (evalTree V_tree i) (evalTree cCols j) : ℝ) /
            ((M_V : ℝ) * ((evalTree cDens j : ℤ) : ℝ)) := by
      intro j
      simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, evalBits_bitsOfG2,
        Bool.true_and, decide_eq_true_eq]
      congr 1
      rw [dotTree_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [V, C]; ring
    simp_rw [hcell]
    exact le_trans
      (checkRowErr_sound' M_V Q_err eMax (evalTree V_tree i) hMV hQ (bitsOfG2 i) true cCols cDens hDens_pos hrow_chk)
      hrow_le
  let baseMom : Finset (Fin n) → ℝ := fun U =>
    ∑ k : Fin m, w_base k *
      (((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
        gramWalshMoment (permFactor σ (Y k) * (permFactor σ (Y k))ᵀ) U)
  let r : G2 n → ℝ := fun u =>
    if u = allOnes n then 0 else (∏ i ∈ suppOfG2 u, (2 * F i - 1)) - baseMom (suppOfG2 u)
  have hbase_eq : ∀ U : Finset (Fin n),
      baseMom U = ∑ k : Fin m, w_base k *
        (((cardSumsTree (M k)).getD U.card 0 : ℝ) /
          ((n.choose U.card : ℝ) * ((evalTree (M k) 0 : ℤ) : ℝ))) := by
    intro U
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [perm_avg_walshMoment_eq]
    have hD_ne : ((evalTree (projMomentsTree (X k) (A k)) 0 : ℤ) : ℝ) ≠ 0 := by
      rw [hM k]; exact ne_of_gt (by exact_mod_cast hD_pos k)
    have hwalsh_k : ∀ V : Finset (Fin n),
        gramWalshMoment (Y k * (Y k)ᵀ) V =
        ((evalTree (M k) (indVec V) : ℤ) : ℝ) / ((evalTree (M k) 0 : ℤ) : ℝ) := fun V => by
      rw [hYYT k, projMomentsTree_walsh_eq (X k) (A k) (hSym k) V hD_ne, hM k]
    simp_rw [hwalsh_k, ← Finset.sum_div, ← cardSumsTree_eq (M k) U.card]
    ring
  have hr_bound : ∀ u : G2 n, |r u| ≤ 2 * (n : ℝ) * ε + r_base_bound := by
    intro u
    by_cases hu : u = allOnes n
    · simp only [r, hu, ↓reduceIte, abs_zero]
      exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hε) hrb
    · simp only [r, hu, ↓reduceIte]
      let U := suppOfG2 u
      have hU_ne_univ : U ≠ Finset.univ := fun h => by
        apply hu
        rw [← indVec_suppOfG2 u]
        change indVec U = allOnes n
        rw [h, indVec_univ]
      have hUcard : U.card < n := by
        have hlt : U ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hU_ne_univ
        simpa [Fintype.card_fin] using Finset.card_lt_card hlt
      have h1 := cube_walsh_lipschitz F f ε hε hf_lo hf_hi hF U
      have h2 := h_base_match ⟨U.card, hUcard⟩
      rw [← hbase_eq U] at h2
      have hsplit : (∏ i ∈ U, (2 * F i - 1)) - baseMom U =
          ((∏ i ∈ U, (2 * F i - 1)) - (2 * f - 1) ^ U.card) +
          ((2 * f - 1) ^ U.card - baseMom U) := by ring
      rw [hsplit]
      have h2' : |(2 * f - 1) ^ U.card - baseMom U| ≤ r_base_bound := by rwa [abs_sub_comm]
      linarith [abs_add_le ((∏ i ∈ U, (2 * F i - 1)) - (2 * f - 1) ^ U.card)
        ((2 * f - 1) ^ U.card - baseMom U)]
  obtain ⟨δ, hCδ, hδ_bound⟩ := neumann_inv_perturbation C V
    ((K_V_num : ℝ) / (M_V : ℝ)) (2 * (n : ℝ) * ε + r_base_bound)
    (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMV_pos))
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hε) hrb)
    h_err_bound h_V_bound r hr_bound
  have hδ_allOnes : δ (allOnes n) = 0 := by
    have hrow := congr_fun hCδ (allOnes n)
    simp only [Matrix.mulVec, dotProduct, r, ↓reduceIte] at hrow
    have hsum : ∑ j : G2 n, C (allOnes n) j * δ j = δ (allOnes n) := by
      rw [Finset.sum_eq_single (allOnes n)]
      · simp [C, hcCols, hcDens]
      · intro j _ hj
        simp [C, hcCols, hj]
      · intro h; exact absurd (Finset.mem_univ _) h
    linarith
  let eIdx : Fin (Fintype.card (Fin m × Equiv.Perm (Fin n))) ≃ Fin m × Equiv.Perm (Fin n) :=
    (Fintype.equivFin (Fin m × Equiv.Perm (Fin n))).symm
  let wPair : Fin m × Equiv.Perm (Fin n) → ℝ := fun p =>
    w_base p.1 / (n.factorial : ℝ) +
      ∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0
  let XPair : Fin m × Equiv.Perm (Fin n) → Matrix (G2 n) (Fin 5) ℝ := fun p =>
    permFactor p.2 (Y p.1)
  have hwPair_nonneg : ∀ p : Fin m × Equiv.Perm (Fin n), 0 ≤ wPair p := by
    intro p
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hbase_ge : w_min / (n.factorial : ℝ) ≤ w_base p.1 / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (hw_min p.1) (le_of_lt hfac_pos)
    by_cases hex : ∃ j : G2 n, j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p
    · rcases hex with ⟨j₀, hj₀_ne, hj₀⟩
      have hsum : (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) =
          δ j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀_ne, hj₀]
        · intro j _ hne
          have hnot : ¬ (j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p) := fun h =>
            hne (h_piv_inj j j₀ h.1 hj₀_ne (h.2.trans hj₀.symm))
          simp [hnot]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      dsimp only [wPair]
      rw [hsum]
      have hlo := (abs_le.mp (hδ_bound j₀)).1
      linarith
    · have hsum : (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hnot : ¬ (j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p) := fun h => hex ⟨j, h⟩
          simp [hnot]
      dsimp only [wPair]
      rw [hsum, add_zero]
      have hK_nn : 0 ≤ 2 * ((K_V_num : ℝ) / (M_V : ℝ)) * (2 * (n : ℝ) * ε + r_base_bound) :=
        mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMV_pos)))
          (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hε) hrb)
      linarith
  have hDPair_pos : ∀ p : Fin m × Equiv.Perm (Fin n),
      0 < ∑ a : G2 n, ∑ b : G2 n, (XPair p * (XPair p)ᵀ) a b ^ 2 := by
    intro p
    let eG : G2 n ≃ G2 n :=
      { toFun := fun a i => a (p.2 i)
        invFun := fun a i => a (p.2.symm i)
        left_inv := fun a => by ext i; dsimp only; rw [Equiv.apply_symm_apply]
        right_inv := fun a => by ext i; dsimp only; rw [Equiv.symm_apply_apply] }
    have hP : ∀ a b : G2 n, (XPair p * (XPair p)ᵀ) a b =
        (Y p.1 * (Y p.1)ᵀ) (eG a) (eG b) := fun a b => by
      simp [XPair, Matrix.mul_apply, permFactor, eG]
    simp_rw [hP]
    rw [Fintype.sum_equiv eG _ (fun a => ∑ b : G2 n, (Y p.1 * (Y p.1)ᵀ) a (eG b) ^ 2) (fun _ => rfl)]
    have heq : (∑ a : G2 n, ∑ b : G2 n, (Y p.1 * (Y p.1)ᵀ) a (eG b) ^ 2) =
        ∑ a : G2 n, ∑ b : G2 n, (Y p.1 * (Y p.1)ᵀ) a b ^ 2 :=
      Finset.sum_congr rfl fun a _ =>
        Fintype.sum_equiv eG _ (fun b => (Y p.1 * (Y p.1)ᵀ) a b ^ 2) (fun _ => rfl)
    rw [heq, hYYT p.1]
    have hD2 : (0 : ℝ) < ((evalTree (projMomentsTree (X p.1) (A p.1)) 0 : ℤ) : ℝ) := by
      rw [hM p.1]; exact_mod_cast hD_pos p.1
    rw [projMomentsTree_D_eq (X p.1) (A p.1) (hSym p.1)] at hD2
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    exact pos_of_mul_pos_right hD2 (le_of_lt h2n_pos)
  have hwalsh_ne_univ : ∀ U : Finset (Fin n), U ≠ Finset.univ →
      ∑ p : Fin m × Equiv.Perm (Fin n),
        wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U =
      ∏ i ∈ U, (2 * F i - 1) := by
    intro U hU_ne
    have hind_ne : indVec U ≠ allOnes n := fun h => by
      apply hU_ne
      rw [← suppOfG2_indVec U, h, suppOfG2_allOnes]
    have hsplit : ∑ p : Fin m × Equiv.Perm (Fin n),
        wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U =
      (∑ p : Fin m × Equiv.Perm (Fin n),
        (w_base p.1 / (n.factorial : ℝ)) * gramWalshMoment (XPair p * (XPair p)ᵀ) U) +
      (∑ p : Fin m × Equiv.Perm (Fin n),
        (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
          gramWalshMoment (XPair p * (XPair p)ᵀ) U) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => by dsimp only [wPair]; ring
    rw [hsplit]
    have hpart1 : (∑ p : Fin m × Equiv.Perm (Fin n),
        (w_base p.1 / (n.factorial : ℝ)) * gramWalshMoment (XPair p * (XPair p)ᵀ) U) =
        baseMom U := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp only [XPair]
      rw [← Finset.mul_sum]
      ring
    have hpart2 : (∑ p : Fin m × Equiv.Perm (Fin n),
        (∑ j : G2 n, if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
          gramWalshMoment (XPair p * (XPair p)ᵀ) U) =
        (C.mulVec δ) (indVec U) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = allOnes n
      · subst hj
        have hzero : ∀ p : Fin m × Equiv.Perm (Fin n),
            (if allOnes n ≠ allOnes n ∧ (evalTree pivK (allOnes n), evalTree pivP (allOnes n)) = p
              then δ (allOnes n) else 0) * gramWalshMoment (XPair p * (XPair p)ᵀ) U = 0 := by
          intro p; simp
        simp_rw [hzero, Finset.sum_const_zero, hδ_allOnes, mul_zero]
      · have hite : ∀ p : Fin m × Equiv.Perm (Fin n),
            (if j ≠ allOnes n ∧ (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
              gramWalshMoment (XPair p * (XPair p)ᵀ) U =
            if (evalTree pivK j, evalTree pivP j) = p then
              δ j * gramWalshMoment (XPair (evalTree pivK j, evalTree pivP j) *
                (XPair (evalTree pivK j, evalTree pivP j))ᵀ) U
            else 0 := fun p => by
          simp only [hj, ne_eq, not_false_eq_true, true_and]
          split_ifs with h
          · rw [h]
          · simp
        rw [Finset.sum_congr rfl (fun p _ => hite p), Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hCentry : C (indVec U) j =
            gramWalshMoment (XPair (evalTree pivK j, evalTree pivP j) *
              (XPair (evalTree pivK j, evalTree pivP j))ᵀ) U := by
          dsimp only [XPair, C]
          rw [gramFactor_perm_walshMoment, hYYT]
          have hD_ne : ((evalTree (projMomentsTree (X (evalTree pivK j)) (A (evalTree pivK j))) 0 : ℤ) : ℝ) ≠ 0 := by
            rw [hM]; exact ne_of_gt (by exact_mod_cast hD_pos _)
          rw [projMomentsTree_walsh_eq _ _ (hSym _) _ hD_ne, hM, indVec_map_symm, hcCols, hcDens]
          simp [hj, hind_ne]
        rw [hCentry, mul_comm]
    rw [hpart1, hpart2, hCδ]
    dsimp only [r]
    simp only [hind_ne, ↓reduceIte, suppOfG2_indVec]
    ring
  -- Recover the full-mask equation `U = Finset.univ` from `∑ U, R_U(P) = 5` and `∏ (2 F_i) = 5`.
  have hwalsh_pair : ∀ U : Finset (Fin n),
      ∑ p : Fin m × Equiv.Perm (Fin n),
        wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U =
      ∏ i ∈ U, (2 * F i - 1) := by
    intro U
    by_cases hU : U = Finset.univ
    · subst hU
      have hempty_ne : (∅ : Finset (Fin n)) ≠ Finset.univ := by
        intro h
        have hcard : (0 : ℕ) = n := by
          have := congrArg Finset.card h
          simpa [Fintype.card_fin] using this
        omega
      have hw_sum : ∑ p : Fin m × Equiv.Perm (Fin n), wPair p = 1 := by
        have h0 := hwalsh_ne_univ ∅ hempty_ne
        have hmom0 : ∀ p : Fin m × Equiv.Perm (Fin n),
            gramWalshMoment (XPair p * (XPair p)ᵀ) ∅ = 1 := fun p => by
          dsimp only [XPair]
          rw [gramFactor_perm_walshMoment, Finset.map_empty, hYYT p.1]
          have hD_ne : ((evalTree (projMomentsTree (X p.1) (A p.1)) 0 : ℤ) : ℝ) ≠ 0 := by
            rw [hM p.1]; exact ne_of_gt (by exact_mod_cast hD_pos p.1)
          rw [projMomentsTree_walsh_eq _ _ (hSym p.1) ∅ hD_ne, indVec_empty, div_self hD_ne]
        simp_rw [hmom0, mul_one, Finset.prod_empty] at h0
        exact h0
      have hp_sum : ∀ p : Fin m × Equiv.Perm (Fin n),
          ∑ V : Finset (Fin n), gramWalshMoment (XPair p * (XPair p)ᵀ) V = 5 := by
        intro p
        have hperm : ∑ V : Finset (Fin n), gramWalshMoment (XPair p * (XPair p)ᵀ) V =
            ∑ V : Finset (Fin n), gramWalshMoment (Y p.1 * (Y p.1)ᵀ) V := by
          dsimp only [XPair]
          simp_rw [gramFactor_perm_walshMoment]
          let eF : Finset (Fin n) ≃ Finset (Fin n) :=
            { toFun := fun V => V.map p.2.symm.toEmbedding
              invFun := fun V => V.map p.2.toEmbedding
              left_inv := fun V => by ext i; simp
              right_inv := fun V => by ext i; simp }
          exact Fintype.sum_equiv eF _ _ (fun _ => rfl)
        rw [hperm]
        have hD_ne : ((evalTree (projMomentsTree (X p.1) (A p.1)) 0 : ℤ) : ℝ) ≠ 0 := by
          rw [hM p.1]; exact ne_of_gt (by exact_mod_cast hD_pos p.1)
        have hM_ne : ((evalTree (M p.1) 0 : ℤ) : ℝ) ≠ 0 := by rwa [← hM p.1]
        have hwalsh_p : ∀ V : Finset (Fin n),
            gramWalshMoment (Y p.1 * (Y p.1)ᵀ) V =
            ((evalTree (M p.1) (indVec V) : ℤ) : ℝ) / ((evalTree (M p.1) 0 : ℤ) : ℝ) := fun V => by
          rw [hYYT p.1, projMomentsTree_walsh_eq _ _ (hSym p.1) V hD_ne, hM p.1]
        simp_rw [hwalsh_p, ← Finset.sum_div]
        let eInd : Finset (Fin n) ≃ G2 n :=
          { toFun := indVec
            invFun := suppOfG2
            left_inv := suppOfG2_indVec
            right_inv := indVec_suppOfG2 }
        have hsum_ind : ∑ i : Finset (Fin n), ((evalTree (M p.1) (indVec i) : ℤ) : ℝ) =
            ∑ u : G2 n, ((evalTree (M p.1) u : ℤ) : ℝ) :=
          Fintype.sum_equiv eInd _ _ (fun _ => rfl)
        rw [hsum_ind, ← sumTree_eq (M p.1)]
        have h5 : (sumTree (M p.1) : ℝ) = 5 * ((evalTree (M p.1) 0 : ℤ) : ℝ) := by
          exact_mod_cast hBellSum p.1
        rw [h5, mul_div_cancel_right₀ _ hM_ne]
      have htotal_lhs : ∑ V : Finset (Fin n),
          ∑ p : Fin m × Equiv.Perm (Fin n),
            wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) V = 5 := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hp_sum, ← Finset.sum_mul, hw_sum, one_mul]
      have htotal_rhs : ∑ V : Finset (Fin n), ∏ i ∈ V, (2 * F i - 1) = 5 := by
        have hprod := Finset.prod_one_add (s := (Finset.univ : Finset (Fin n)))
          (f := fun i => 2 * F i - 1)
        have h1 : ∏ i : Fin n, (1 + (2 * F i - 1)) = ∏ i : Fin n, (2 * F i) :=
          Finset.prod_congr rfl fun i _ => by ring
        rw [h1, hSurf, Finset.powerset_univ] at hprod
        exact hprod.symm
      have hsplit_lhs : ∑ V : Finset (Fin n),
          ∑ p : Fin m × Equiv.Perm (Fin n),
            wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) V =
          (∑ p : Fin m × Equiv.Perm (Fin n),
            wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) Finset.univ) +
          ∑ V ∈ Finset.univ.erase Finset.univ,
            ∑ p : Fin m × Equiv.Perm (Fin n),
              wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) V :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      have hsplit_rhs : ∑ V : Finset (Fin n), ∏ i ∈ V, (2 * F i - 1) =
          (∏ i ∈ (Finset.univ : Finset (Fin n)), (2 * F i - 1)) +
          ∑ V ∈ Finset.univ.erase Finset.univ, ∏ i ∈ V, (2 * F i - 1) :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
      have herase_eq :
          ∑ V ∈ Finset.univ.erase Finset.univ,
            ∑ p : Fin m × Equiv.Perm (Fin n),
              wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) V =
          ∑ V ∈ Finset.univ.erase Finset.univ, ∏ i ∈ V, (2 * F i - 1) :=
        Finset.sum_congr rfl fun V hV => hwalsh_ne_univ V (Finset.ne_of_mem_erase hV)
      linarith
    · exact hwalsh_ne_univ U hU
  refine gramFactor_mixture_isSchmidtNumberLe_five F (fun idx => wPair (eIdx idx))
    (fun idx => XPair (eIdx idx))
    (fun idx => hwPair_nonneg (eIdx idx))
    (fun idx => hDPair_pos (eIdx idx))
    (fun U => ?_)
  rw [Fintype.sum_equiv eIdx _ (fun p => wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U)
    (fun _ => rfl)]
  exact hwalsh_pair U

/-! ### Part 3: Local Pauli Depolarization on Site `0` & Master Endpoint/Box Criterion -/

/-- The 4 real-orthogonal single-qubit Pauli operators (`I, X, Z, XZ`) on `ZMod 2`. -/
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

/-- Local depolarization on site `0` reduces `F' 0` down to `F 0` (`1/4 ≤ F 0 ≤ F' 0`)
without increasing `IsSchmidtNumberLe k`. -/
theorem prodIsoState_depolarize_site0 {n k : ℕ} (hn : 0 < n)
    (F : Fin n → ℝ) (F0' : ℝ)
    (hF0_lo : (1 / 4 : ℝ) ≤ F ⟨0, hn⟩)
    (hF0_le : F ⟨0, hn⟩ ≤ F0')
    (hsn : IsSchmidtNumberLe k (prodIsoState (fun _ : Fin n => 2) (Function.update F ⟨0, hn⟩ F0'))) :
    IsSchmidtNumberLe k (prodIsoState (fun _ : Fin n => 2) F) := by
  let i0 : Fin n := ⟨0, hn⟩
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
    -- 1. Depolarize site `i0` to `1/4` via 4 separable local Pauli Kraus operators on Bob's qubit `i0`.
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
              rw [Finset.sum_image (fun r1 _ r2 _ h => by
                simpa using congr_fun h i0)]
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
          rw [Finset.sum_image (fun s1 _ s2 _ h => by
            simpa using congr_fun h i0)]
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
      -- Factor out the product over `i ∈ Finset.univ.erase i0`.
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
    -- 2. Convex combination between `F'` and `Function.update F' i0 (1/4)` gives `F`.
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

private lemma finset_prod_le_prod_of_nonneg' {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hf0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hfg : f a ≤ g a := h1 a (Finset.mem_insert_self a s)
    have hp0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hpg : ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i :=
      ih (fun i hi => h0 i (Finset.mem_insert_of_mem hi))
         (fun i hi => h1 i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul hfg hpg hp0 (le_trans hf0 hfg)

/-- Unconditional master endpoint + local criterion theorem for `rank-five-exact-five-six`:
certifies `F_{n,5} = f_n`, `SN(ρ(f_n)^{⊗ n}) = 5`, the exact unequal-fidelity criterion
`SN(⊗ ρ(F_i)) = 5 ↔ ∏ (2 F_i) ≤ 5` throughout `|F_i - f_n| ≤ δ`, and `fw > 5`. -/
theorem exactEndpoint_box_criterion {n : ℕ} (hn : 0 < n)
    (f δ ε r_old : ℝ)
    (hfn_pow : (2 * f) ^ n = 5)
    (hδ_pos : 0 ≤ δ) (hδ_le_ε : δ ≤ ε)
    (hf_lo : (1 / 2 : ℝ) < f - ε) (hf_hi : f + ε ≤ 1)
    (h_sn4_lb : (4 : ℝ) < (2 * (f - δ)) ^ n)
    (h_raise_ub : (5 : ℝ) / (2 * (2 * (f - δ)) ^ (n - 1)) ≤ f + ε)
    (h_surf : ∀ F : Fin n → ℝ, (∀ i : Fin n, |F i - f| ≤ ε) →
      (∏ i : Fin n, (2 * F i) = 5) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F))
    (hr_old0 : 0 ≤ r_old) (hr_old_le : r_old ≤ 2 * (f - δ) - 1)
    (h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin n => 2) (fun _ => r_old))) :
    sSup { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧ IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) (fun _ => x)) } = f ∧
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) (fun _ => f)) ∧
    ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin n => 2) (fun _ => f)) ∧
    (∀ F : Fin n → ℝ, (∀ i : Fin n, |F i - f| ≤ δ) →
      ((IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F) ∧
        ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin n => 2) F)) ↔
        ∏ i : Fin n, (2 * F i) ≤ 5) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin n => 2) (fun i => 2 * F i - 1))) := by
  have hε_pos : 0 ≤ ε := le_trans hδ_pos hδ_le_ε
  have hf_mem : f ∈ { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) (fun _ => x)) } := by
    refine ⟨by linarith, by linarith, ?_⟩
    exact h_surf (fun _ => f) (fun _ => by simp [hε_pos]) (by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]; exact hfn_pow)
  have hf_sn5 : IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) (fun _ => f)) := hf_mem.2.2
  have hf_not4 : ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin n => 2) (fun _ => f)) := by
    intro h4
    have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin n => 2)
      (fun _ => le_rfl) (fun _ => f) (fun _ => ⟨by linarith, by linarith⟩)).1 4 h4
    have hlb' : (2 * f) ^ n ≤ 4 := by
      have hconst : (∏ _i : Fin n, max (1 : ℝ) (2 * f)) = (2 * f) ^ n := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, max_eq_right (by linarith)]
      simpa [hconst] using hlb
    linarith [hfn_pow]
  have hsSup_eq : sSup { x : ℝ | 0 ≤ x ∧ x ≤ 1 ∧
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) (fun _ => x)) } = f := by
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨f, hf_mem⟩ ?_
      rintro x ⟨hx0, hx1, hx5⟩
      have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin n => 2)
        (fun _ => le_rfl) (fun _ => x) (fun _ => ⟨hx0, hx1⟩)).1 5 hx5
      have hpow_le : (2 * x) ^ n ≤ (2 * f) ^ n := by
        rw [hfn_pow]
        have hconst : (2 * x) ^ n = ∏ _i : Fin n, (2 * x) := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hconst]
        exact le_trans (finset_prod_le_prod_of_nonneg' Finset.univ (fun _ => 2 * x)
          (fun _ => max (1 : ℝ) (2 * x)) (fun _ _ => by linarith) (fun _ _ => le_max_right _ _))
          (by simpa using hlb)
      by_contra hgt
      push Not at hgt
      have hlt : (2 * f) ^ n < (2 * x) ^ n :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
      linarith
    · refine le_csSup ?_ hf_mem
      exact ⟨1, fun x hx => hx.2.1⟩
  refine ⟨hsSup_eq, hf_sn5, hf_not4, ?_⟩
  intro F hF
  have hF01 : ∀ i : Fin n, 0 ≤ F i ∧ F i ≤ 1 := fun i => by
    have hi := abs_le.mp (hF i); exact ⟨by linarith, by linarith⟩
  have hF_gt_half : ∀ i : Fin n, (1 / 2 : ℝ) < F i := fun i => by
    have hi := abs_le.mp (hF i); linarith
  have hnot4 : ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin n => 2) F) := by
    intro h4
    have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin n => 2)
      (fun _ => le_rfl) F hF01).1 4 h4
    have hlb' : ∏ i : Fin n, max (1 : ℝ) (2 * F i) ≤ 4 := by simpa using hlb
    have hprod_ge : (2 * (f - δ)) ^ n ≤ ∏ i : Fin n, max (1 : ℝ) (2 * F i) := by
      have hconst : (2 * (f - δ)) ^ n = ∏ _i : Fin n, (2 * (f - δ)) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      exact finset_prod_le_prod_of_nonneg' Finset.univ (fun _ => 2 * (f - δ))
        (fun i => max 1 (2 * F i)) (fun _ _ => by linarith)
        (fun i _ => le_trans (by linarith [(abs_le.mp (hF i)).1]) (le_max_right 1 (2 * F i)))
    linarith
  have hfw : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin n => 2) (fun i => 2 * F i - 1)) := by
    intro hfw5
    have hmono := coherenceKernel_dephasing_mono_fw (fun _ : Fin n => r_old)
      (fun i => 2 * F i - 1) (fun _ => hr_old0)
      (fun i => by have hi := (abs_le.mp (hF i)).1; linarith) hfw5
    exact h_fw_old hmono
  refine ⟨⟨?_, ?_⟩, hfw⟩
  · rintro ⟨h5, _⟩
    have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin n => 2)
      (fun _ => le_rfl) F hF01).1 5 h5
    have hlb' : ∏ i : Fin n, max (1 : ℝ) (2 * F i) ≤ 5 := by simpa using hlb
    have hprod_eq : ∏ i : Fin n, max (1 : ℝ) (2 * F i) = ∏ i : Fin n, (2 * F i) :=
      Finset.prod_congr rfl fun i _ => max_eq_right (by linarith [hF_gt_half i])
    linarith
  · intro hprod_le
    refine ⟨?_, hnot4⟩
    let i0 : Fin n := ⟨0, hn⟩
    let P_rest : ℝ := ∏ i ∈ Finset.univ.erase i0, (2 * F i)
    have hPrest_pos : 0 < P_rest :=
      Finset.prod_pos fun i _ => by linarith [hF_gt_half i]
    have hPrest_ge : (2 * (f - δ)) ^ (n - 1) ≤ P_rest := by
      have hcard : (Finset.univ.erase i0).card = n - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
      rw [← hcard, ← Finset.prod_const]
      exact finset_prod_le_prod_of_nonneg' (Finset.univ.erase i0) (fun _ => 2 * (f - δ))
        (fun i => 2 * F i) (fun _ _ => by linarith)
        (fun i _ => by linarith [(abs_le.mp (hF i)).1])
    let F0' : ℝ := 5 / (2 * P_rest)
    have hF0_le_F0' : F i0 ≤ F0' := by
      rw [le_div_iff₀ (by positivity)]
      have hsplit : ∏ i : Fin n, (2 * F i) = (2 * F i0) * P_rest := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      linarith
    have hF0'_le : F0' ≤ f + ε := by
      have hfd_pos : 0 < 2 * (f - δ) := by linarith
      have h1 : 5 / (2 * P_rest) ≤ 5 / (2 * (2 * (f - δ)) ^ (n - 1)) := by
        apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
        linarith
      exact le_trans h1 h_raise_ub
    have hF0'_ge : f - ε ≤ F0' := by
      have hi0 := (abs_le.mp (hF i0)).1
      linarith
    let F' : Fin n → ℝ := Function.update F i0 F0'
    have hF'_box : ∀ i : Fin n, |F' i - f| ≤ ε := fun i => by
      by_cases hi : i = i0
      · subst hi
        simp only [F', Function.update_self]
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      · simp only [F', Function.update_of_ne hi]
        exact le_trans (hF i) hδ_le_ε
    have hF'_surf : ∏ i : Fin n, (2 * F' i) = 5 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
      have hrest_eq : ∏ i ∈ Finset.univ.erase i0, (2 * F' i) = P_rest :=
        Finset.prod_congr rfl fun i hi => by simp [F', Finset.ne_of_mem_erase hi]
      rw [hrest_eq]
      simp only [F', Function.update_self, F0']
      field_simp [ne_of_gt hPrest_pos]
    have hsn_F' : IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F') :=
      h_surf F' hF'_box hF'_surf
    exact prodIsoState_depolarize_site0 hn F F0' (by linarith [hF_gt_half i0]) hF0_le_F0' hsn_F'

end IsotropicZeroErrorSchmidt.ExactFiveSixCore
