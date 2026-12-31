import Mathlib
import KrausChannel
import LOCCSchmidt
import LOCCOperationalBridge
import MonotoneTransportCost
import GramFactorTwirlCore

/-!
# Binary-Tree Kernel Reflection & Box-Perturbation Core for Rank-5 Gram Factors

Shared Lean 4.36.0 + Mathlib infrastructure building on `GramFactorTwirlCore`:
1. Perfect binary tree `BinTree α n` representation of functions on `G2 n = (ZMod 2)^n`
   with pure-integer structural-recursion `swapTree`, `fwhtTree`, `orCollapse`,
   `gramMomentsTree`, `cardSumsTree`, `dotTree`, `absSumTree`, and `rowErrTree`
   (zero `native_decide`, zero `List`/`Array` indexing overhead in the kernel).
2. Exact soundness theorems `gramMomentsTree_D_eq`, `gramMomentsTree_walsh_eq`,
   and `cardSumsTree_eq` connecting pure integer tree arithmetic to `gramWalshMoment`.
3. `perm_avg_walshMoment_eq`: exact `S_n` permutation-orbit averaging identity over
   subsets of fixed cardinality.
4. `gramFactor_box_isSchmidtNumberLe_five` and `gramFactor_box_exact_five_and_fw_gt_five`:
   one-call master box theorems certifying exact Schmidt number 5 and `HasFactorWidthLe 5`
   obstruction across an entire `ℓ_∞` fidelity box `[f - ε, f + ε]^n`.
-/

namespace IsotropicZeroErrorSchmidt.GramFactorCertCore

open Matrix BigOperators IsotropicZeroErrorSchmidt.KrausChannel
  IsotropicZeroErrorSchmidt.LOCCSchmidt IsotropicZeroErrorSchmidt.LOCCOperationalBridge
  IsotropicZeroErrorSchmidt.MonotoneTransportCost
  IsotropicZeroErrorSchmidt.GramFactorTwirlCore

/-! ### Part 1: Rank-5 Integer Vectors, Bitstrings & Perfect Binary Trees -/

/-- A 5-entry integer row of a rank-5 Gram factor `X : G2 n → Fin 5 → ℤ`. -/
structure Vec5 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  deriving DecidableEq, Repr

/-- Index a `Vec5` by `Fin 5`. -/
def Vec5.get (v : Vec5) : Fin 5 → ℤ
  | ⟨0, _⟩ => v.c0
  | ⟨1, _⟩ => v.c1
  | ⟨2, _⟩ => v.c2
  | ⟨3, _⟩ => v.c3
  | ⟨4, _⟩ => v.c4

/-- Integer dot product of two `Vec5` rows. -/
def Vec5.dot (a b : Vec5) : ℤ :=
  a.c0 * b.c0 + a.c1 * b.c1 + a.c2 * b.c2 + a.c3 * b.c3 + a.c4 * b.c4

lemma Vec5.dot_eq_sum (a b : Vec5) :
    (Vec5.dot a b : ℝ) = ∑ j : Fin 5, (a.get j : ℝ) * (b.get j : ℝ) := by
  rw [Fin.sum_univ_five]
  simp [Vec5.dot, Vec5.get]

/-- Length-indexed Boolean bitstring (MSB-first, index `0` at head). -/
inductive Bits : ℕ → Type
  | nil : Bits 0
  | cons : Bool → {n : ℕ} → Bits n → Bits (n + 1)
  deriving DecidableEq

/-- Perfect binary tree of depth `n` storing `2^n` leaves of type `α`. -/
inductive BinTree (α : Type*) : ℕ → Type _
  | leaf : α → BinTree α 0
  | node : {n : ℕ} → BinTree α n → BinTree α n → BinTree α (n + 1)
  deriving DecidableEq

/-- Decode `Bits n` to `G2 n = Fin n → ZMod 2`. -/
def evalBits : {n : ℕ} → Bits n → G2 n
  | 0, .nil => Fin.elim0
  | _ + 1, .cons b bs => Fin.cons (if b then 1 else 0) (evalBits bs)

/-- Encode `G2 n` to `Bits n`. -/
def bitsOfG2 : {n : ℕ} → G2 n → Bits n
  | 0, _ => .nil
  | _ + 1, x => .cons (decide (x 0 ≠ 0)) (bitsOfG2 (fun i => x i.succ))

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert

private lemma sum_zmod2 {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ x : ZMod 2, f x = f 0 + f 1 := by
  have h : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

lemma evalBits_bitsOfG2 : {n : ℕ} → (x : G2 n) → evalBits (bitsOfG2 x) = x
  | 0, x => by ext i; exact i.elim0
  | n + 1, x => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [bitsOfG2, evalBits, Fin.cons_zero]
      rcases zmod2_eq_zero_or_one (x 0) with h | h <;> simp [h]
    · intro j
      simp only [bitsOfG2, evalBits, Fin.cons_succ]
      exact congr_fun (evalBits_bitsOfG2 (fun k => x k.succ)) j

/-- Evaluate a `BinTree α n` at `x : G2 n` (MSB-first: `x 0 = 0` goes left). -/
def evalTree {α : Type*} : {n : ℕ} → BinTree α n → G2 n → α
  | 0, .leaf v, _ => v
  | _ + 1, .node l r, x =>
      if x 0 = 0 then evalTree l (fun i => x i.succ)
      else evalTree r (fun i => x i.succ)

/-- Real rank-5 Gram factor matrix `G2 n × Fin 5 → ℝ` represented by a `BinTree Vec5 n`. -/
def evalVec5 {n : ℕ} (X : BinTree Vec5 n) : Matrix (G2 n) (Fin 5) ℝ :=
  fun a j => ((evalTree X a).get j : ℝ)

/-- Indicator vector `indVec U : G2 n` of a subset `U : Finset (Fin n)`. -/
def indVec {n : ℕ} (U : Finset (Fin n)) : G2 n :=
  fun i => if i ∈ U then 1 else 0

/-- Subset support `suppOfG2 u : Finset (Fin n)` inverse to `indVec`. -/
def suppOfG2 {n : ℕ} (u : G2 n) : Finset (Fin n) :=
  Finset.univ.filter fun i => u i ≠ 0

lemma indVec_suppOfG2 {n : ℕ} (u : G2 n) : indVec (suppOfG2 u) = u := by
  ext i
  simp only [indVec, suppOfG2, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases zmod2_eq_zero_or_one (u i) with h | h <;> simp [h]

lemma suppOfG2_indVec {n : ℕ} (U : Finset (Fin n)) : suppOfG2 (indVec U) = U := by
  ext i
  by_cases h : i ∈ U <;> simp [suppOfG2, indVec, h]

lemma indVec_empty {n : ℕ} : indVec (∅ : Finset (Fin n)) = 0 := by
  ext i; simp [indVec]

/-- Permute coordinates of `u : G2 n` by `σ : Equiv.Perm (Fin n)`. -/
def permG2 {n : ℕ} (σ : Equiv.Perm (Fin n)) (u : G2 n) : G2 n :=
  fun i => u (σ i)

lemma indVec_map_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) (U : Finset (Fin n)) :
    indVec (U.map σ.symm.toEmbedding) = permG2 σ (indVec U) := by
  ext i
  simp only [indVec, permG2, Finset.mem_map, Equiv.coe_toEmbedding]
  have hiff : (∃ a ∈ U, σ.symm a = i) ↔ σ i ∈ U := by
    constructor
    · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h; exact ⟨σ i, h, σ.symm_apply_apply i⟩
  by_cases h : σ i ∈ U
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

/-! ### Part 2: Pure-Integer Tree Primitives & Exact Soundness -/

def zeroTree : (n : ℕ) → BinTree ℤ n
  | 0 => .leaf 0
  | n + 1 => .node (zeroTree n) (zeroTree n)

def mapTree {α β : Type*} (f : α → β) : {n : ℕ} → BinTree α n → BinTree β n
  | 0, .leaf v => .leaf (f v)
  | _ + 1, .node l r => .node (mapTree f l) (mapTree f r)

def zipTree {α β γ : Type*} (f : α → β → γ) :
    {n : ℕ} → BinTree α n → BinTree β n → BinTree γ n
  | 0, .leaf a, .leaf b => .leaf (f a b)
  | _ + 1, .node l1 r1, .node l2 r2 => .node (zipTree f l1 l2) (zipTree f r1 r2)

def sumTree : {n : ℕ} → BinTree ℤ n → ℤ
  | 0, .leaf v => v
  | _ + 1, .node l r => sumTree l + sumTree r

def dotTree : {n : ℕ} → BinTree ℤ n → BinTree ℤ n → ℤ
  | 0, .leaf a, .leaf b => a * b
  | _ + 1, .node l1 r1, .node l2 r2 => dotTree l1 l2 + dotTree r1 r2

def absSumTree : {n : ℕ} → BinTree ℤ n → ℕ
  | 0, .leaf v => v.natAbs
  | _ + 1, .node l r => absSumTree l + absSumTree r

def buildTree {α : Type*} : (n : ℕ) → (G2 n → α) → BinTree α n
  | 0, f => .leaf (f Fin.elim0)
  | n + 1, f => .node
      (buildTree n (fun x => f (Fin.cons 0 x)))
      (buildTree n (fun x => f (Fin.cons 1 x)))

def treeToList {α : Type*} : {n : ℕ} → BinTree α n → List α
  | 0, .leaf v => [v]
  | _ + 1, .node l r => treeToList l ++ treeToList r

lemma evalTree_zeroTree : {n : ℕ} → (x : G2 n) → evalTree (zeroTree n) x = 0
  | 0, _ => rfl
  | n + 1, x => by
    simp only [zeroTree, evalTree]
    split_ifs <;> exact evalTree_zeroTree _

lemma evalTree_mapTree {α β : Type*} (f : α → β) :
    {n : ℕ} → (t : BinTree α n) → (x : G2 n) → evalTree (mapTree f t) x = f (evalTree t x)
  | 0, .leaf _, _ => rfl
  | _ + 1, .node l r, x => by
    simp only [mapTree, evalTree]
    split_ifs
    · exact evalTree_mapTree f l _
    · exact evalTree_mapTree f r _

lemma evalTree_zipTree {α β γ : Type*} (f : α → β → γ) :
    {n : ℕ} → (t1 : BinTree α n) → (t2 : BinTree β n) → (x : G2 n) →
      evalTree (zipTree f t1 t2) x = f (evalTree t1 x) (evalTree t2 x)
  | 0, .leaf _, .leaf _, _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2, x => by
    simp only [zipTree, evalTree]
    split_ifs
    · exact evalTree_zipTree f l1 l2 _
    · exact evalTree_zipTree f r1 r2 _

lemma evalTree_buildTree {α : Type*} :
    {n : ℕ} → (f : G2 n → α) → (x : G2 n) → evalTree (buildTree n f) x = f x
  | 0, f, x => by
    have hx : x = Fin.elim0 := by ext i; exact i.elim0
    subst hx; rfl
  | n + 1, f, x => by
    simp only [buildTree, evalTree]
    rcases zmod2_eq_zero_or_one (x 0) with h0 | h0
    · simp only [h0, ↓reduceIte, evalTree_buildTree]
      congr 1
      ext i; refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; simp
    · simp only [h0, one_ne_zero, ↓reduceIte, evalTree_buildTree]
      congr 1
      ext i; refine Fin.cases ?_ ?_ i
      · simp [h0]
      · intro j; simp

lemma mem_treeToList {α : Type*} :
    {n : ℕ} → (t : BinTree α n) → (x : G2 n) → evalTree t x ∈ treeToList t
  | 0, .leaf v, _ => by simp [evalTree, treeToList]
  | _ + 1, .node l r, x => by
    simp only [evalTree, treeToList, List.mem_append]
    split_ifs
    · exact Or.inl (mem_treeToList l _)
    · exact Or.inr (mem_treeToList r _)

/-- If the flattened leaf list of `t` has no duplicates, then `evalTree t` is injective. -/
theorem treeToList_nodup_injective {α : Type*} :
    {n : ℕ} → {t : BinTree α n} → (treeToList t).Nodup → Function.Injective (evalTree t)
  | 0, .leaf _, _, x, y, _ => by ext i; exact i.elim0
  | _ + 1, .node l r, hnd, x, y, hxy => by
    simp only [treeToList, List.nodup_append] at hnd
    rcases hnd with ⟨hl, hr, hdisj⟩
    simp only [evalTree] at hxy
    rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;>
      rcases zmod2_eq_zero_or_one (y 0) with hy | hy
    · simp only [hx, hy, ↓reduceIte] at hxy
      have htail := treeToList_nodup_injective hl hxy
      ext i; refine Fin.cases (by rw [hx, hy]) (fun j => congr_fun htail j) i
    · simp only [hx, hy, one_ne_zero, ↓reduceIte] at hxy
      exact absurd hxy (hdisj _ (mem_treeToList l _) _ (mem_treeToList r _))
    · simp only [hx, hy, one_ne_zero, ↓reduceIte] at hxy
      exact absurd hxy.symm (hdisj _ (mem_treeToList l _) _ (mem_treeToList r _))
    · simp only [hx, hy, one_ne_zero, ↓reduceIte] at hxy
      have htail := treeToList_nodup_injective hr hxy
      ext i; refine Fin.cases (by rw [hx, hy]) (fun j => congr_fun htail j) i

private lemma sum_G2_succ {n : ℕ} {M : Type*} [AddCommMonoid M] (f : G2 (n + 1) → M) :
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
  rw [Fintype.sum_prod_type, sum_zmod2]

lemma sumTree_eq : {n : ℕ} → (t : BinTree ℤ n) →
    (sumTree t : ℝ) = ∑ x : G2 n, ((evalTree t x : ℤ) : ℝ)
  | 0, .leaf v => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]; rfl
  | _ + 1, .node l r => by
    rw [sum_G2_succ]
    simp only [sumTree, Int.cast_add, evalTree, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, one_ne_zero]
    rw [sumTree_eq l, sumTree_eq r]

lemma dotTree_eq : {n : ℕ} → (a b : BinTree ℤ n) →
    (dotTree a b : ℝ) = ∑ x : G2 n, ((evalTree a x : ℤ) : ℝ) * ((evalTree b x : ℤ) : ℝ)
  | 0, .leaf a, .leaf b => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]; simp [dotTree, evalTree]
  | _ + 1, .node l1 r1, .node l2 r2 => by
    rw [sum_G2_succ]
    simp only [dotTree, Int.cast_add, evalTree, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, one_ne_zero]
    rw [dotTree_eq l1 l2, dotTree_eq r1 r2]

lemma absSumTree_eq : {n : ℕ} → (t : BinTree ℤ n) →
    (absSumTree t : ℝ) = ∑ x : G2 n, |((evalTree t x : ℤ) : ℝ)|
  | 0, .leaf v => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]
    simp [absSumTree, evalTree, Int.cast_abs]
  | _ + 1, .node l r => by
    rw [sum_G2_succ]
    simp only [absSumTree, Nat.cast_add, evalTree, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, one_ne_zero]
    rw [absSumTree_eq l, absSumTree_eq r]

lemma sumTree_zipAdd : {n : ℕ} → (a b : BinTree ℤ n) →
    sumTree (zipTree (· + ·) a b) = sumTree a + sumTree b
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2 => by
    simp only [zipTree, sumTree, sumTree_zipAdd]
    ring

lemma sumTree_zeroTree : (n : ℕ) → sumTree (zeroTree n) = 0
  | 0 => rfl
  | n + 1 => by simp [zeroTree, sumTree, sumTree_zeroTree n]

/-! ### Part 3: XOR-Swap, Fast Walsh-Hadamard Transform, OR-Collapse & Gram Moments -/

def swapTree {α : Type*} : {n : ℕ} → Bits n → BinTree α n → BinTree α n
  | 0, .nil, t => t
  | _ + 1, .cons false bs, .node l r => .node (swapTree bs l) (swapTree bs r)
  | _ + 1, .cons true bs, .node l r => .node (swapTree bs r) (swapTree bs l)

lemma evalTree_swapTree {α : Type*} :
    {n : ℕ} → (bs : Bits n) → (t : BinTree α n) → (a : G2 n) →
      evalTree (swapTree bs t) a = evalTree t (a + evalBits bs)
  | 0, .nil, .leaf _, _ => rfl
  | _ + 1, .cons b bs, .node l r, a => by
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    cases b <;> rcases zmod2_eq_zero_or_one (a 0) with ha | ha
    · simp only [swapTree, evalTree, Pi.add_apply, evalBits, Bool.false_eq_true, ↓reduceIte,
        Fin.cons_zero, Fin.cons_succ, ha, add_zero]
      exact evalTree_swapTree bs l _
    · simp only [swapTree, evalTree, Pi.add_apply, evalBits, Bool.false_eq_true, ↓reduceIte,
        Fin.cons_zero, Fin.cons_succ, ha, add_zero, one_ne_zero]
      exact evalTree_swapTree bs r _
    · simp only [swapTree, evalTree, Pi.add_apply, evalBits, ↓reduceIte,
        Fin.cons_zero, Fin.cons_succ, ha, zero_add, one_ne_zero]
      exact evalTree_swapTree bs r _
    · simp only [swapTree, evalTree, Pi.add_apply, evalBits, ↓reduceIte,
        Fin.cons_zero, Fin.cons_succ, ha, h11, one_ne_zero]
      exact evalTree_swapTree bs l _

/-- Strict kernel-level continuation forcing an `ℤ` value to constructor normal form once. -/
def withInt {α : Type*} (z : ℤ) (k : ℤ → α) : α :=
  match z with
  | .ofNat n => k (.ofNat n)
  | .negSucc n => k (.negSucc n)

lemma withInt_eq {α : Type*} (z : ℤ) (k : ℤ → α) : withInt z k = k z := by
  cases z <;> rfl

/-- Strict kernel-level continuation forcing all leaves of a `BinTree ℤ n` to normal form once. -/
def withTree {α : Type*} : {n : ℕ} → BinTree ℤ n → (BinTree ℤ n → α) → α
  | 0, .leaf v, k => withInt v fun v' => k (.leaf v')
  | _ + 1, .node l r, k => withTree l fun l' => withTree r fun r' => k (.node l' r')

lemma withTree_eq {α : Type*} : {n : ℕ} → (t : BinTree ℤ n) → (k : BinTree ℤ n → α) →
    withTree t k = k t
  | 0, .leaf v, k => withInt_eq v _
  | _ + 1, .node l r, k => by
    simp only [withTree]
    rw [withTree_eq l, withTree_eq r]

/-- Strict single-evaluation integer square (avoids call-by-name duplication of `v` in `v * v`). -/
def sqInt : ℤ → ℤ
  | .ofNat k => .ofNat (k * k)
  | .negSucc k => .ofNat ((k + 1) * (k + 1))

lemma sqInt_eq (v : ℤ) : sqInt v = v * v := by
  cases v with
  | ofNat k => rfl
  | negSucc k =>
    change ((k + 1) * (k + 1) : ℤ) = (-(k + 1 : ℤ)) * (-(k + 1 : ℤ))
    ring

lemma mapTree_sqInt : {n : ℕ} → (t : BinTree ℤ n) → mapTree sqInt t = mapTree (fun v => v * v) t
  | 0, .leaf v => by simp [mapTree, sqInt_eq]
  | _ + 1, .node l r => by simp only [mapTree, mapTree_sqInt l, mapTree_sqInt r]

/-- Pure-integer Fast Walsh-Hadamard Transform on `BinTree ℤ n` with strict `withTree` sharing. -/
def fwhtTree : {n : ℕ} → BinTree ℤ n → BinTree ℤ n
  | 0, .leaf v => .leaf v
  | _ + 1, .node l r =>
      withTree (fwhtTree l) fun fl =>
      withTree (fwhtTree r) fun fr =>
        .node (zipTree (· + ·) fl fr) (zipTree (· - ·) fl fr)

lemma fwhtTree_zeroTree : (n : ℕ) → fwhtTree (zeroTree n) = zeroTree n
  | 0 => rfl
  | n + 1 => by
    simp only [zeroTree, fwhtTree, withTree_eq, fwhtTree_zeroTree n]
    have hadd : ∀ m, zipTree (· + ·) (zeroTree m) (zeroTree m) = zeroTree m := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => simp [zeroTree, zipTree, ih]
    have hsub : ∀ m, zipTree (· - ·) (zeroTree m) (zeroTree m) = zeroTree m := by
      intro m; induction m with
      | zero => rfl
      | succ k ih => simp [zeroTree, zipTree, ih]
    rw [hadd, hsub]

lemma fwhtTree_zipAdd : {n : ℕ} → (a b : BinTree ℤ n) →
    fwhtTree (zipTree (· + ·) a b) = zipTree (· + ·) (fwhtTree a) (fwhtTree b)
  | 0, .leaf _, .leaf _ => rfl
  | _ + 1, .node l1 r1, .node l2 r2 => by
    simp only [zipTree, fwhtTree, withTree_eq, fwhtTree_zipAdd]
    have h1 : ∀ {m} (x1 y1 x2 y2 : BinTree ℤ m),
        zipTree (· + ·) (zipTree (· + ·) x1 x2) (zipTree (· + ·) y1 y2) =
        zipTree (· + ·) (zipTree (· + ·) x1 y1) (zipTree (· + ·) x2 y2) := by
      intro m x1 y1 x2 y2; induction m with
      | zero => cases x1; cases y1; cases x2; cases y2; simp [zipTree]; ring
      | succ k ih => cases x1; cases y1; cases x2; cases y2; simp [zipTree, ih]
    have h2 : ∀ {m} (x1 y1 x2 y2 : BinTree ℤ m),
        zipTree (· - ·) (zipTree (· + ·) x1 x2) (zipTree (· + ·) y1 y2) =
        zipTree (· + ·) (zipTree (· - ·) x1 y1) (zipTree (· - ·) x2 y2) := by
      intro m x1 y1 x2 y2; induction m with
      | zero => cases x1; cases y1; cases x2; cases y2; simp [zipTree]; ring
      | succ k ih => cases x1; cases y1; cases x2; cases y2; simp [zipTree, ih]
    rw [h1, h2]

lemma evalTree_fwhtTree_zero : {n : ℕ} → (t : BinTree ℤ n) →
    evalTree (fwhtTree t) 0 = sumTree t
  | 0, .leaf _ => rfl
  | n + 1, .node l r => by
    simp only [fwhtTree, withTree_eq, evalTree, Pi.zero_apply, ↓reduceIte, evalTree_zipTree, sumTree]
    have h0 : (fun _ : Fin n => (0 : ZMod 2)) = 0 := rfl
    rw [h0, evalTree_fwhtTree_zero l, evalTree_fwhtTree_zero r]

private lemma pauliSign_cons {n : ℕ} (a0 z0 : ZMod 2) (a z : G2 n) :
    pauliSign (Fin.cons a0 a) (Fin.cons z0 z) =
      (if z0 = 0 ∨ a0 = 0 then (1 : ℝ) else -1) * pauliSign a z := by
  unfold pauliSign
  rw [Fin.prod_univ_succ]
  simp

lemma evalTree_fwhtTree : {n : ℕ} → (t : BinTree ℤ n) → (z : G2 n) →
    ((evalTree (fwhtTree t) z : ℤ) : ℝ) = ∑ a : G2 n, pauliSign a z * ((evalTree t a : ℤ) : ℝ)
  | 0, .leaf v, z => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]
    simp [fwhtTree, evalTree, pauliSign]
  | _ + 1, .node l r, z => by
    have hz_eq : z = Fin.cons (z 0) (fun i => z i.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [sum_G2_succ]
    simp only [fwhtTree, withTree_eq, evalTree, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, one_ne_zero]
    rcases zmod2_eq_zero_or_one (z 0) with hz0 | hz0
    · simp only [hz0, ↓reduceIte, evalTree_zipTree, Int.cast_add]
      rw [evalTree_fwhtTree l _, evalTree_fwhtTree r _]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [hz_eq, hz0]
        rw [pauliSign_cons]; simp
      · refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [hz_eq, hz0]
        rw [pauliSign_cons]; simp
    · simp only [hz0, one_ne_zero, ↓reduceIte, evalTree_zipTree, Int.cast_sub]
      rw [evalTree_fwhtTree l _, evalTree_fwhtTree r _, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [hz_eq, hz0]
        rw [pauliSign_cons]; simp
      · refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [hz_eq, hz0]
        rw [pauliSign_cons]; simp

private lemma sumTree_sq_add_sub : {n : ℕ} → (a b : BinTree ℤ n) →
    sumTree (mapTree (fun v => v * v) (zipTree (· + ·) a b)) +
    sumTree (mapTree (fun v => v * v) (zipTree (· - ·) a b)) =
    2 * (sumTree (mapTree (fun v => v * v) a) + sumTree (mapTree (fun v => v * v) b))
  | 0, .leaf a, .leaf b => by simp [zipTree, mapTree, sumTree]; ring
  | _ + 1, .node l1 r1, .node l2 r2 => by
    simp only [zipTree, mapTree, sumTree]
    have hl := sumTree_sq_add_sub l1 l2
    have hr := sumTree_sq_add_sub r1 r2
    linarith

/-- Exact Parseval identity on `BinTree ℤ n`. -/
lemma sumTree_sq_fwhtTree : {n : ℕ} → (t : BinTree ℤ n) →
    sumTree (mapTree (fun v => v * v) (fwhtTree t)) =
      (2 : ℤ) ^ n * sumTree (mapTree (fun v => v * v) t)
  | 0, .leaf v => by simp [fwhtTree, mapTree, sumTree]
  | n + 1, .node l r => by
    simp only [fwhtTree, withTree_eq, mapTree, sumTree]
    rw [sumTree_sq_add_sub, sumTree_sq_fwhtTree l, sumTree_sq_fwhtTree r, pow_succ']
    ring

/-- Collapse a `z`-indexed tree `t` along bitwise-OR with `bs`. -/
def orCollapse : {n : ℕ} → Bits n → BinTree ℤ n → BinTree ℤ n
  | 0, .nil, .leaf v => .leaf v
  | _ + 1, .cons false bs, .node l r =>
      .node (orCollapse bs l) (orCollapse bs r)
  | _ + 1, .cons true bs, .node l r =>
      .node (zeroTree _) (orCollapse bs (zipTree (· + ·) l r))

lemma sumTree_orCollapse : {n : ℕ} → (bs : Bits n) → (t : BinTree ℤ n) →
    sumTree (orCollapse bs t) = sumTree t
  | 0, .nil, .leaf _ => rfl
  | _ + 1, .cons false bs, .node l r => by
    simp [orCollapse, sumTree, sumTree_orCollapse]
  | _ + 1, .cons true bs, .node l r => by
    simp [orCollapse, sumTree, sumTree_zeroTree, sumTree_orCollapse, sumTree_zipAdd]

private lemma card_inter_pauliSupp_cons {n : ℕ} (U : Finset (Fin (n + 1)))
    (x0 z0 : ZMod 2) (x z : G2 n) :
    (U ∩ pauliSupp (Fin.cons x0 x) (Fin.cons z0 z)).card =
      (if (0 : Fin (n + 1)) ∈ U ∧ (x0 ≠ 0 ∨ z0 ≠ 0) then 1 else 0) +
      ((Finset.univ.filter (fun i : Fin n => i.succ ∈ U)) ∩ pauliSupp x z).card := by
  let S := U ∩ pauliSupp (Fin.cons x0 x) (Fin.cons z0 z)
  let S' := (Finset.univ.filter (fun i : Fin n => i.succ ∈ U)) ∩ pauliSupp x z
  have hmap : S.erase 0 = S'.map ⟨Fin.succ, Fin.succ_injective n⟩ := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp
    · intro j
      simp [S, S', pauliSupp]
  have h0mem : (0 : Fin (n + 1)) ∈ S ↔ (0 : Fin (n + 1)) ∈ U ∧ (x0 ≠ 0 ∨ z0 ≠ 0) := by
    simp [S, pauliSupp]
  change S.card = (if (0 : Fin (n + 1)) ∈ U ∧ (x0 ≠ 0 ∨ z0 ≠ 0) then 1 else 0) + S'.card
  by_cases h0 : (0 : Fin (n + 1)) ∈ U ∧ (x0 ≠ 0 ∨ z0 ≠ 0)
  · have hmem : (0 : Fin (n + 1)) ∈ S := h0mem.mpr h0
    have hcard := Finset.card_erase_add_one hmem
    rw [hmap, Finset.card_map] at hcard
    simp [h0]
    omega
  · have hmem : (0 : Fin (n + 1)) ∉ S := mt h0mem.mp h0
    have herase : S.erase 0 = S := Finset.erase_eq_of_notMem hmem
    rw [herase] at hmap
    rw [hmap, Finset.card_map]; simp only [h0, ↓reduceIte, zero_add]

lemma evalTree_fwht_orCollapse : {n : ℕ} → (bs : Bits n) → (t : BinTree ℤ n) → (U : Finset (Fin n)) →
    ((evalTree (fwhtTree (orCollapse bs t)) (indVec U) : ℤ) : ℝ) =
      ∑ z : G2 n, (-1 : ℝ) ^ (U ∩ pauliSupp (evalBits bs) z).card * ((evalTree t z : ℤ) : ℝ)
  | 0, .nil, .leaf v, U => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    have hU : U = ∅ := by ext i; exact i.elim0
    subst hU
    rw [hu, Finset.sum_singleton]
    simp [orCollapse, fwhtTree, evalTree]
  | n + 1, .cons b bs, .node l r, U => by
    let U' : Finset (Fin n) := Finset.univ.filter fun i : Fin n => i.succ ∈ U
    have hind_succ : (fun i : Fin n => indVec U i.succ) = indVec U' := by
      ext i; simp [indVec, U']
    rw [sum_G2_succ]
    simp only [evalTree, Fin.cons_zero, Fin.cons_succ, ↓reduceIte, one_ne_zero]
    cases b
    · -- b = false
      simp only [orCollapse, fwhtTree, withTree_eq, evalTree, evalBits, Bool.false_eq_true, ↓reduceIte]
      have h0 : ∀ z : G2 n, (U ∩ pauliSupp (Fin.cons 0 (evalBits bs)) (Fin.cons 0 z)).card =
          (U' ∩ pauliSupp (evalBits bs) z).card := fun z => by
        rw [card_inter_pauliSupp_cons]; simp [U']
      have h1 : ∀ z : G2 n, (U ∩ pauliSupp (Fin.cons 0 (evalBits bs)) (Fin.cons 1 z)).card =
          (if (0 : Fin (n + 1)) ∈ U then 1 else 0) + (U' ∩ pauliSupp (evalBits bs) z).card := fun z => by
        rw [card_inter_pauliSupp_cons]; simp [U']
      simp_rw [h0, h1]
      by_cases hU0 : (0 : Fin (n + 1)) ∈ U
      · simp only [indVec, hU0, ↓reduceIte, one_ne_zero, evalTree_zipTree, Int.cast_sub]
        have hind' : (fun i : Fin n => if i.succ ∈ U then (1 : ZMod 2) else 0) = indVec U' := hind_succ
        rw [hind', evalTree_fwht_orCollapse bs l U', evalTree_fwht_orCollapse bs r U',
          sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [pow_add, pow_one]; ring
      · simp only [indVec, hU0, ↓reduceIte, evalTree_zipTree, Int.cast_add]
        have hind' : (fun i : Fin n => if i.succ ∈ U then (1 : ZMod 2) else 0) = indVec U' := hind_succ
        rw [hind', evalTree_fwht_orCollapse bs l U', evalTree_fwht_orCollapse bs r U']
        simp
    · -- b = true
      simp only [orCollapse, fwhtTree, withTree_eq, fwhtTree_zeroTree, evalTree, evalBits, ↓reduceIte]
      have h0 : ∀ z : G2 n, (U ∩ pauliSupp (Fin.cons 1 (evalBits bs)) (Fin.cons 0 z)).card =
          (if (0 : Fin (n + 1)) ∈ U then 1 else 0) + (U' ∩ pauliSupp (evalBits bs) z).card := fun z => by
        rw [card_inter_pauliSupp_cons]; simp [U']
      have h1 : ∀ z : G2 n, (U ∩ pauliSupp (Fin.cons 1 (evalBits bs)) (Fin.cons 1 z)).card =
          (if (0 : Fin (n + 1)) ∈ U then 1 else 0) + (U' ∩ pauliSupp (evalBits bs) z).card := fun z => by
        rw [card_inter_pauliSupp_cons]; simp [U']
      simp_rw [h0, h1]
      have hlr := evalTree_fwht_orCollapse bs (zipTree (· + ·) l r) U'
      simp_rw [evalTree_zipTree, Int.cast_add] at hlr
      by_cases hU0 : (0 : Fin (n + 1)) ∈ U
      · simp only [indVec, hU0, ↓reduceIte, one_ne_zero, evalTree_zipTree, evalTree_zeroTree,
          zero_sub, Int.cast_neg]
        have hind' : (fun i : Fin n => if i.succ ∈ U then (1 : ZMod 2) else 0) = indVec U' := hind_succ
        rw [hind', hlr, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [pow_add, pow_one]; ring
      · simp only [indVec, hU0, ↓reduceIte, evalTree_zipTree, evalTree_zeroTree, zero_add]
        have hind' : (fun i : Fin n => if i.succ ∈ U then (1 : ZMod 2) else 0) = indVec U' := hind_succ
        rw [hind', hlr, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        ring

/-- Structural recursion sum over all `Bits m` producing a `BinTree ℤ n`. -/
def sumOverBits {n : ℕ} : {m : ℕ} → (Bits m → BinTree ℤ n) → BinTree ℤ n
  | 0, f => f .nil
  | _ + 1, f => zipTree (· + ·)
      (sumOverBits (fun bs => f (.cons false bs)))
      (sumOverBits (fun bs => f (.cons true bs)))

private lemma sumTree_sumOverBits {n : ℕ} :
    {m : ℕ} → (f : Bits m → BinTree ℤ n) →
      (sumTree (sumOverBits f) : ℝ) = ∑ x : G2 m, (sumTree (f (bitsOfG2 x)) : ℝ)
  | 0, f => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]; rfl
  | _ + 1, f => by
    rw [sum_G2_succ]
    simp only [sumOverBits, sumTree_zipAdd, Int.cast_add, bitsOfG2, Fin.cons_zero, Fin.cons_succ,
      ne_eq, not_true_eq_false, decide_false, one_ne_zero, not_false_eq_true, decide_true]
    rw [sumTree_sumOverBits, sumTree_sumOverBits]

private lemma evalTree_fwht_sumOverBits {n : ℕ} (z : G2 n) :
    {m : ℕ} → (f : Bits m → BinTree ℤ n) →
      ((evalTree (fwhtTree (sumOverBits f)) z : ℤ) : ℝ) =
        ∑ x : G2 m, ((evalTree (fwhtTree (f (bitsOfG2 x))) z : ℤ) : ℝ)
  | 0, f => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]; rfl
  | _ + 1, f => by
    rw [sum_G2_succ]
    simp only [sumOverBits, fwhtTree_zipAdd, evalTree_zipTree, Int.cast_add, bitsOfG2,
      Fin.cons_zero, Fin.cons_succ, ne_eq, not_true_eq_false, decide_false,
      one_ne_zero, not_false_eq_true, decide_true]
    rw [evalTree_fwht_sumOverBits z, evalTree_fwht_sumOverBits z]

/-- Single `bs`-summand of `gramWeightTree X`. -/
def gramWeightTerm {n : ℕ} (X : BinTree Vec5 n) (bs : Bits n) : BinTree ℤ n :=
  orCollapse bs (mapTree sqInt (fwhtTree (zipTree Vec5.dot (swapTree bs X) X)))

/-- Unnormalized Pauli-support weight tree of a rank-5 integer Gram factor `X`. -/
def gramWeightTree {n : ℕ} (X : BinTree Vec5 n) : BinTree ℤ n :=
  sumOverBits (gramWeightTerm X)

/-- Exact unnormalized Walsh-moment tree of `X`:
leaf `0` is `2^n * ‖X Xᵀ‖_F^2`, and leaf `indVec U` is `2^n * ‖X Xᵀ‖_F^2 * R_U(X Xᵀ)`. -/
def gramMomentsTree {n : ℕ} (X : BinTree Vec5 n) : BinTree ℤ n :=
  withTree (gramWeightTree X) fwhtTree

/-- Exact denominator identity for `gramMomentsTree X` at `0`. -/
theorem gramMomentsTree_D_eq {n : ℕ} (X : BinTree Vec5 n) :
    ((evalTree (gramMomentsTree X) 0 : ℤ) : ℝ) =
      (2 : ℝ) ^ n * ∑ a : G2 n, ∑ b : G2 n, (evalVec5 X * (evalVec5 X)ᵀ) a b ^ 2 := by
  unfold gramMomentsTree
  rw [withTree_eq, evalTree_fwhtTree_zero, gramWeightTree, sumTree_sumOverBits]
  have hterm : ∀ x : G2 n,
      (sumTree (orCollapse (bitsOfG2 x)
        (mapTree (fun v => v * v) (fwhtTree (zipTree Vec5.dot (swapTree (bitsOfG2 x) X) X)))) : ℝ) =
      (2 : ℝ) ^ n * ∑ a : G2 n, (evalVec5 X * (evalVec5 X)ᵀ) (a + x) a ^ 2 := by
    intro x
    rw [sumTree_orCollapse, sumTree_sq_fwhtTree]
    push_cast
    congr 1
    rw [sumTree_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [evalTree_mapTree, evalTree_zipTree, evalTree_swapTree, evalBits_bitsOfG2]
    push_cast
    rw [Vec5.dot_eq_sum]
    have hP : (evalVec5 X * (evalVec5 X)ᵀ) (a + x) a =
        ∑ j : Fin 5, ((evalTree X (a + x)).get j : ℝ) * ((evalTree X a).get j : ℝ) := by
      simp [evalVec5, Matrix.mul_apply, Matrix.transpose_apply]
    rw [hP, sq]
  simp_rw [gramWeightTerm, mapTree_sqInt, hterm, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let eAdd : G2 n ≃ G2 n := Equiv.addLeft a
  have hsub := Fintype.sum_equiv eAdd
    (fun x : G2 n => (evalVec5 X * (evalVec5 X)ᵀ) (a + x) a ^ 2)
    (fun b : G2 n => (evalVec5 X * (evalVec5 X)ᵀ) b a ^ 2) (fun _ => rfl)
  rw [hsub]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hsymm : (evalVec5 X * (evalVec5 X)ᵀ) b a = (evalVec5 X * (evalVec5 X)ᵀ) a b := by
    simp [Matrix.mul_apply, Matrix.transpose_apply, mul_comm]
  rw [hsymm]

/-- Exact Walsh-moment identity for `gramMomentsTree X`. -/
theorem gramMomentsTree_walsh_eq {n : ℕ} (X : BinTree Vec5 n) (U : Finset (Fin n))
    (hD : ((evalTree (gramMomentsTree X) 0 : ℤ) : ℝ) ≠ 0) :
    gramWalshMoment (evalVec5 X * (evalVec5 X)ᵀ) U =
      ((evalTree (gramMomentsTree X) (indVec U) : ℤ) : ℝ) / ((evalTree (gramMomentsTree X) 0 : ℤ) : ℝ) := by
  have hnum : ((evalTree (gramMomentsTree X) (indVec U) : ℤ) : ℝ) =
      ∑ x : G2 n, ∑ z : G2 n,
        ((-1 : ℝ) ^ (U ∩ pauliSupp x z).card) *
        (∑ a : G2 n, pauliSign a z * (evalVec5 X * (evalVec5 X)ᵀ) (a + x) a) ^ 2 := by
    unfold gramMomentsTree gramWeightTree
    rw [withTree_eq, evalTree_fwht_sumOverBits]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [gramWeightTerm]
    rw [mapTree_sqInt, evalTree_fwht_orCollapse, evalBits_bitsOfG2]
    refine Finset.sum_congr rfl fun z _ => ?_
    congr 1
    rw [evalTree_mapTree]
    push_cast
    rw [evalTree_fwhtTree, sq]
    have hdiag : ∀ a : G2 n,
        ((evalTree (zipTree Vec5.dot (swapTree (bitsOfG2 x) X) X) a : ℤ) : ℝ) =
        (evalVec5 X * (evalVec5 X)ᵀ) (a + x) a := fun a => by
      rw [evalTree_zipTree, evalTree_swapTree, evalBits_bitsOfG2, Vec5.dot_eq_sum]
      simp [evalVec5, Matrix.mul_apply, Matrix.transpose_apply]
    simp_rw [hdiag]
  unfold gramWalshMoment
  rw [hnum, gramMomentsTree_D_eq]
  have hD' : (2 : ℝ) ^ n * ∑ a : G2 n, ∑ b : G2 n, (evalVec5 X * (evalVec5 X)ᵀ) a b ^ 2 ≠ 0 := by
    rwa [← gramMomentsTree_D_eq]
  have h2n : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hF : ∑ a : G2 n, ∑ b : G2 n, (evalVec5 X * (evalVec5 X)ᵀ) a b ^ 2 ≠ 0 :=
    right_ne_zero_of_mul hD'
  field_simp [h2n, hF]

/-! ### Part 4: Cardinality Sums & `S_n` Permutation Averaging -/

def addLists : List ℤ → List ℤ → List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: addLists xs ys

private lemma getD_addLists : (xs ys : List ℤ) → (k : ℕ) →
    (addLists xs ys).getD k 0 = xs.getD k 0 + ys.getD k 0
  | [], ys, k => by simp [addLists]
  | xs, [], k => by cases xs <;> simp [addLists]
  | x :: xs, y :: ys, 0 => by simp [addLists]
  | x :: xs, y :: ys, k + 1 => by
    simp only [addLists, List.getD_eq_getElem?_getD, List.getElem?_cons_succ]
    exact getD_addLists xs ys k

/-- Sums of `evalTree t (indVec U)` grouped by subset cardinality `c = 0, ..., n`. -/
def cardSumsTree : {n : ℕ} → BinTree ℤ n → List ℤ
  | 0, .leaf v => [v]
  | _ + 1, .node l r => addLists (cardSumsTree l) (0 :: cardSumsTree r)

/-- Exact soundness of `cardSumsTree`: entry `c` is the sum over all `c`-element subsets. -/
theorem cardSumsTree_eq : {n : ℕ} → (t : BinTree ℤ n) → (c : ℕ) →
    ((cardSumsTree t).getD c 0 : ℝ) =
      ∑ U ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun U => U.card = c),
        ((evalTree t (indVec U) : ℤ) : ℝ)
  | 0, .leaf v, c => by
    cases c with
    | zero =>
      have hf : (Finset.univ : Finset (Finset (Fin 0))).filter (fun U => U.card = 0) = {∅} := by
        ext U; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        rw [Finset.eq_empty_of_isEmpty U]; simp
      rw [hf, Finset.sum_singleton]; simp [cardSumsTree, evalTree]
    | succ c =>
      have hf : (Finset.univ : Finset (Finset (Fin 0))).filter (fun U => U.card = c + 1) = ∅ := by
        ext U; simp [Finset.eq_empty_of_isEmpty U]
      rw [hf, Finset.sum_empty]; simp [cardSumsTree]
  | n + 1, .node l r, c => by
    simp only [cardSumsTree, getD_addLists, Int.cast_add]
    let S := (Finset.univ : Finset (Finset (Fin (n + 1)))).filter (fun U => U.card = c)
    let S0 := S.filter (fun U => (0 : Fin (n + 1)) ∉ U)
    let S1 := S.filter (fun U => (0 : Fin (n + 1)) ∈ U)
    have hsplit : ∑ U ∈ S, ((evalTree (.node l r) (indVec U) : ℤ) : ℝ) =
        (∑ U ∈ S0, ((evalTree (.node l r) (indVec U) : ℤ) : ℝ)) +
        (∑ U ∈ S1, ((evalTree (.node l r) (indVec U) : ℤ) : ℝ)) := by
      exact (Finset.sum_filter_add_sum_filter_not S (fun U => (0 : Fin (n + 1)) ∈ U) _).symm.trans (add_comm _ _)
    rw [hsplit]
    let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
    have hS0 : ((cardSumsTree l).getD c 0 : ℝ) =
        ∑ U ∈ S0, ((evalTree (.node l r) (indVec U) : ℤ) : ℝ) := by
      rw [cardSumsTree_eq l c]
      refine Finset.sum_bij (fun V _ => V.map emb) ?_ ?_ ?_ ?_
      · intro V hV
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.card_map,
          Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        exact ⟨hV, fun ⟨i, _, hi⟩ => Fin.succ_ne_zero i hi⟩
      · intro V1 _ V2 _ h; exact Finset.map_injective emb h
      · intro U hU
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hU
        refine ⟨Finset.univ.filter (fun i : Fin n => i.succ ∈ U), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hmap : (Finset.univ.filter (fun i : Fin n => i.succ ∈ U)).map emb = U := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [emb, hU.2]
            · intro j; simp [emb]
          rw [← Finset.card_map emb, hmap, hU.1]
        · ext i; refine Fin.cases ?_ ?_ i
          · simp [emb, hU.2]
          · intro j; simp [emb]
      · intro V _
        have h0 : (0 : Fin (n + 1)) ∉ V.map emb := by
          simp [emb]
        simp only [evalTree, indVec, h0, ↓reduceIte]
        congr 2; ext i; simp [emb, indVec]
    have hS1 : (((0 :: cardSumsTree r).getD c 0 : ℤ) : ℝ) =
        ∑ U ∈ S1, ((evalTree (.node l r) (indVec U) : ℤ) : ℝ) := by
      cases c with
      | zero =>
        have hS1e : S1 = ∅ := by
          ext U; simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, not_and]
          intro hc h0; rw [Finset.card_eq_zero.mp hc] at h0; exact Finset.notMem_empty _ h0
        rw [hS1e, Finset.sum_empty]; simp
      | succ c' =>
        change ((cardSumsTree r).getD c' 0 : ℝ) = _
        rw [cardSumsTree_eq r c']
        refine Finset.sum_bij (fun V _ => insert 0 (V.map emb)) ?_ ?_ ?_ ?_
        · intro V hV
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hV
          have h0 : (0 : Fin (n + 1)) ∉ V.map emb := by simp [emb]
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ,
            Finset.card_insert_of_notMem h0, Finset.card_map, hV, Finset.mem_insert_self, and_self]
        · intro V1 _ V2 _ h
          have h01 : (0 : Fin (n + 1)) ∉ V1.map emb := by simp [emb]
          have h02 : (0 : Fin (n + 1)) ∉ V2.map emb := by simp [emb]
          have hmap : V1.map emb = V2.map emb := by
            have := congr_arg (fun s => Finset.erase s 0) h
            simpa [Finset.erase_insert h01, Finset.erase_insert h02] using this
          exact Finset.map_injective emb hmap
        · intro U hU
          simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hU
          let V := Finset.univ.filter (fun i : Fin n => i.succ ∈ U)
          have hmap : insert 0 (V.map emb) = U := by
            ext i; refine Fin.cases ?_ ?_ i
            · simp [hU.2]
            · intro j; simp [V, emb]
          have h0 : (0 : Fin (n + 1)) ∉ V.map emb := by simp [emb]
          refine ⟨V, ?_, hmap⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hcard := congr_arg Finset.card hmap
          rw [Finset.card_insert_of_notMem h0, Finset.card_map, hU.1] at hcard
          omega
        · intro V _
          simp only [evalTree, indVec, Finset.mem_insert_self, ↓reduceIte, one_ne_zero]
          congr 2; ext i; simp [emb, indVec]
    rw [hS0, hS1]

private lemma card_perm_map_eq {n : ℕ} (U V : Finset (Fin n)) (hcard : V.card = U.card) :
    ((Finset.univ : Finset (Equiv.Perm (Fin n))).filter
      (fun σ => U.map σ.symm.toEmbedding = V)).card =
      U.card.factorial * (n - U.card).factorial := by
  have hcompl : Vᶜ.card = Uᶜ.card := by
    rw [Finset.card_compl, Finset.card_compl, hcard]
  have eIn : {i : Fin n // i ∈ V} ≃ {i : Fin n // i ∈ U} :=
    Fintype.equivOfCardEq (by simp [Fintype.card_coe, hcard])
  have eOut : {i : Fin n // i ∉ V} ≃ {i : Fin n // i ∉ U} :=
    Fintype.equivOfCardEq (by
      have h1 : Fintype.card {i : Fin n // i ∉ V} = Vᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      have h2 : Fintype.card {i : Fin n // i ∉ U} = Uᶜ.card := by
        rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
      rw [h1, h2, hcompl])
  let τ : Equiv.Perm (Fin n) :=
    (Equiv.sumCompl (· ∈ V)).symm.trans ((Equiv.sumCongr eIn eOut).trans (Equiv.sumCompl (· ∈ U)))
  have hτ : ∀ i : Fin n, τ i ∈ U ↔ i ∈ V := fun i => by
    dsimp only [τ, Equiv.trans_apply]
    by_cases hi : i ∈ V
    · have h1 : (Equiv.sumCompl (· ∈ V)).symm i = Sum.inl ⟨i, hi⟩ := by
        apply (Equiv.sumCompl (· ∈ V)).injective; simp
      rw [h1]; simp [hi]
    · have h1 : (Equiv.sumCompl (· ∈ V)).symm i = Sum.inr ⟨i, hi⟩ := by
        apply (Equiv.sumCompl (· ∈ V)).injective; simp
      rw [h1]; simp [hi]; exact (eOut ⟨i, hi⟩).2
  have hiff : ∀ σ : Equiv.Perm (Fin n),
      U.map σ.symm.toEmbedding = V ↔ ∀ i : Fin n, σ i ∈ U ↔ i ∈ V := fun σ => by
    constructor
    · intro h i
      rw [← h, Finset.mem_map]
      constructor
      · intro hσ; exact ⟨σ i, hσ, σ.symm_apply_apply i⟩
      · rintro ⟨a, ha, rfl⟩; simpa using ha
    · intro h
      ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact (h (σ.symm a)).mp (by simpa using ha)
      · intro hi; exact ⟨σ i, (h i).mpr hi, σ.symm_apply_apply i⟩
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter
    (fun σ => U.map σ.symm.toEmbedding = V)
  let eProd : {σ : Equiv.Perm (Fin n) // σ ∈ S} ≃
      Equiv.Perm {i : Fin n // i ∈ U} × Equiv.Perm {i : Fin n // i ∉ U} :=
    { toFun := fun ⟨σ, hσ⟩ =>
        have hmem : ∀ i : Fin n, (σ * τ.symm) i ∈ U ↔ i ∈ U := fun i => by
          have hσ' := (hiff σ).mp (Finset.mem_filter.mp hσ).2
          simpa [Equiv.Perm.mul_apply] using (hσ' (τ.symm i)).trans ((hτ (τ.symm i)).symm.trans (by simp))
        ( { toFun := fun x => ⟨(σ * τ.symm) x.1, (hmem x.1).mpr x.2⟩
            invFun := fun x => ⟨(σ * τ.symm).symm x.1, by
              have := (hmem ((σ * τ.symm).symm x.1)).mp (by simp); exact this⟩
            left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
            right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply _ _) },
          { toFun := fun x => ⟨(σ * τ.symm) x.1, mt (hmem x.1).mp x.2⟩
            invFun := fun x => ⟨(σ * τ.symm).symm x.1, fun h => x.2 (by
              have := (hmem ((σ * τ.symm).symm x.1)).mpr h; simpa using this)⟩
            left_inv := fun x => Subtype.ext (Equiv.symm_apply_apply _ _)
            right_inv := fun x => Subtype.ext (Equiv.apply_symm_apply _ _) } )
      invFun := fun ⟨p1, p2⟩ =>
        let ρ : Equiv.Perm (Fin n) :=
          (Equiv.sumCompl (· ∈ U)).symm.trans ((Equiv.sumCongr p1 p2).trans (Equiv.sumCompl (· ∈ U)))
        ⟨ρ * τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (ρ * τ)).mpr fun i => by
          have hρ : ∀ j : Fin n, ρ j ∈ U ↔ j ∈ U := fun j => by
            dsimp only [ρ, Equiv.trans_apply]
            by_cases hj : j ∈ U
            · have h1 : (Equiv.sumCompl (· ∈ U)).symm j = Sum.inl ⟨j, hj⟩ := by
                apply (Equiv.sumCompl (· ∈ U)).injective; simp
              rw [h1]; simp [hj]
            · have h1 : (Equiv.sumCompl (· ∈ U)).symm j = Sum.inr ⟨j, hj⟩ := by
                apply (Equiv.sumCompl (· ∈ U)).injective; simp
              rw [h1]; simp [hj]; exact (p2 ⟨j, hj⟩).2
          exact (hρ (τ i)).trans (hτ i)⟩⟩
      left_inv := fun ⟨σ, hσ⟩ => by
        apply Subtype.ext; ext i
        have hσ' := (hiff σ).mp (Finset.mem_filter.mp hσ).2
        simp only [Equiv.Perm.mul_apply, Equiv.trans_apply]
        by_cases hi : τ i ∈ U
        · have h1 : (Equiv.sumCompl (· ∈ U)).symm (τ i) = Sum.inl ⟨τ i, hi⟩ := by
            apply (Equiv.sumCompl (· ∈ U)).injective; simp
          rw [h1]; simp
        · have h1 : (Equiv.sumCompl (· ∈ U)).symm (τ i) = Sum.inr ⟨τ i, hi⟩ := by
            apply (Equiv.sumCompl (· ∈ U)).injective; simp
          rw [h1]; simp
      right_inv := fun ⟨p1, p2⟩ => by
        refine Prod.ext (Equiv.ext fun ⟨i, hi⟩ => Subtype.ext ?_) (Equiv.ext fun ⟨i, hi⟩ => Subtype.ext ?_)
        · simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.trans_apply]
          have h1 : (Equiv.sumCompl (· ∈ U)).symm i = Sum.inl ⟨i, hi⟩ := by
            apply (Equiv.sumCompl (· ∈ U)).injective; simp
          rw [h1]; simp
        · simp only [Equiv.coe_fn_mk, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Equiv.trans_apply]
          have h1 : (Equiv.sumCompl (· ∈ U)).symm i = Sum.inr ⟨i, hi⟩ := by
            apply (Equiv.sumCompl (· ∈ U)).injective; simp
          rw [h1]; simp }
  have hcardS : S.card = Fintype.card (Equiv.Perm {i : Fin n // i ∈ U} × Equiv.Perm {i : Fin n // i ∉ U}) := by
    rw [← Fintype.card_coe]; exact Fintype.card_congr eProd
  rw [hcardS, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm, Fintype.card_coe]
  have hc2 : Fintype.card {i : Fin n // i ∉ U} = n - U.card := by
    have h1 : Fintype.card {i : Fin n // i ∉ U} = Uᶜ.card := by
      rw [← Fintype.card_coe]; exact Fintype.card_congr (Equiv.subtypeEquivRight fun i => by simp)
    rw [h1, Finset.card_compl, Fintype.card_fin]
  rw [hc2]

/-- Exact `S_n` permutation-orbit average of `gramWalshMoment` over all `σ : Equiv.Perm (Fin n)`. -/
theorem perm_avg_walshMoment_eq {n k : ℕ} (X : Matrix (G2 n) (Fin k) ℝ) (U : Finset (Fin n)) :
    ((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
      gramWalshMoment (permFactor σ X * (permFactor σ X)ᵀ) U =
    ((n.choose U.card : ℝ)⁻¹) *
      ∑ V ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun V => V.card = U.card),
        gramWalshMoment (X * Xᵀ) V := by
  simp_rw [gramFactor_perm_walshMoment]
  let S := (Finset.univ : Finset (Finset (Fin n))).filter (fun V => V.card = U.card)
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (Equiv.Perm (Fin n)))) (t := S)
    (g := fun σ => U.map σ.symm.toEmbedding)
    (fun σ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_map _⟩)
    (f := fun σ => gramWalshMoment (X * Xᵀ) (U.map σ.symm.toEmbedding))
  rw [← hfib]
  have hinner : ∀ V ∈ S,
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => U.map σ.symm.toEmbedding = V),
        gramWalshMoment (X * Xᵀ) (U.map σ.symm.toEmbedding) =
      ((U.card.factorial * (n - U.card).factorial : ℕ) : ℝ) * gramWalshMoment (X * Xᵀ) V := by
    intro V hV
    have hVcard : V.card = U.card := (Finset.mem_filter.mp hV).2
    rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
    rw [Finset.sum_const, nsmul_eq_mul, card_perm_map_eq U V hVcard]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← mul_assoc]
  congr 1
  have hle : U.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ U
  have hbin : n.choose U.card * (U.card.factorial * (n - U.card).factorial) = n.factorial := by
    simpa [mul_assoc] using Nat.choose_mul_factorial_mul_factorial hle
  have hbinR : (n.choose U.card : ℝ) * ((U.card.factorial * (n - U.card).factorial : ℕ) : ℝ) =
      (n.factorial : ℝ) := by exact_mod_cast hbin
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hch_ne : (n.choose U.card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hle)
  field_simp [hfac_ne, hch_ne]
  linarith [hbinR]

/-! ### Part 5: Pure-Integer Ceiling-Division Neumann Bounds & Master Box Theorems -/

/-- Ceiling division `⌈a / d⌉` for natural numbers (`d > 0`). -/
def ceilDivNat (a d : ℕ) : ℕ := (a + d - 1) / d

lemma le_mul_ceilDivNat (a d : ℕ) (hd : 0 < d) : a ≤ d * ceilDivNat a d := by
  unfold ceilDivNat
  have hmod : (a + d - 1) % d < d := Nat.mod_lt _ hd
  have hdiv : d * ((a + d - 1) / d) + (a + d - 1) % d = a + d - 1 := Nat.div_add_mod _ _
  omega

/-- Pure-integer ceiling bound on `Q_err * |(I - V C)_{i,j}|`. -/
def neumannCellCeil (M_V Q_err : ℕ) (isDiag : Bool) (cDen : ℤ) (dotVC : ℤ) : ℕ :=
  let d : ℤ := (M_V : ℤ) * cDen
  let res : ℤ := (if isDiag then d else 0) - dotVC
  ceilDivNat (Q_err * res.natAbs) d.toNat

lemma neumannCellCeil_bound (M_V Q_err : ℕ) (isDiag : Bool) (cDen dotVC : ℤ)
    (hMV : 0 < M_V) (hQ : 0 < Q_err) (hDen : 0 < cDen) :
    |(if isDiag then (1 : ℝ) else 0) - (dotVC : ℝ) / ((M_V : ℝ) * (cDen : ℝ))| ≤
      (neumannCellCeil M_V Q_err isDiag cDen dotVC : ℝ) / (Q_err : ℝ) := by
  set dZ : ℤ := (M_V : ℤ) * cDen
  set resZ : ℤ := (if isDiag then dZ else 0) - dotVC
  have hdZ_pos : 0 < dZ := mul_pos (by exact_mod_cast hMV) hDen
  have hdR_pos : (0 : ℝ) < (M_V : ℝ) * (cDen : ℝ) :=
    mul_pos (by exact_mod_cast hMV) (by exact_mod_cast hDen)
  have hQR_pos : (0 : ℝ) < (Q_err : ℝ) := by exact_mod_cast hQ
  have hdiff : (if isDiag then (1 : ℝ) else 0) - (dotVC : ℝ) / ((M_V : ℝ) * (cDen : ℝ)) =
      (resZ : ℝ) / ((M_V : ℝ) * (cDen : ℝ)) := by
    have hdR_ne : (M_V : ℝ) * (cDen : ℝ) ≠ 0 := ne_of_gt hdR_pos
    cases isDiag
    · simp only [resZ, dZ, Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_zero]; ring
    · simp only [resZ, dZ, ↓reduceIte, Int.cast_sub, Int.cast_mul, Int.cast_natCast]; field_simp [hdR_ne]
  rw [hdiff, abs_div, abs_of_pos hdR_pos, div_le_div_iff₀ hdR_pos hQR_pos]
  have hdNat_pos : 0 < dZ.toNat := by omega
  have hnat := le_mul_ceilDivNat (Q_err * resZ.natAbs) dZ.toNat hdNat_pos
  have hnatR : ((Q_err * resZ.natAbs : ℕ) : ℝ) ≤ ((dZ.toNat * ceilDivNat (Q_err * resZ.natAbs) dZ.toNat : ℕ) : ℝ) := by
    exact_mod_cast hnat
  have hd_cast : (dZ.toNat : ℝ) = (M_V : ℝ) * (cDen : ℝ) := by
    have h1 : (dZ.toNat : ℤ) = dZ := Int.toNat_of_nonneg (le_of_lt hdZ_pos)
    calc (dZ.toNat : ℝ) = ((dZ.toNat : ℤ) : ℝ) := (Int.cast_natCast dZ.toNat).symm
      _ = (dZ : ℝ) := by exact_mod_cast h1
      _ = (M_V : ℝ) * (cDen : ℝ) := by simp [dZ]
  have habs_cast : (resZ.natAbs : ℝ) = |(resZ : ℝ)| := by
    simp
  push_cast at hnatR
  rw [hd_cast, habs_cast] at hnatR
  change |(resZ : ℝ)| * (Q_err : ℝ) ≤ (ceilDivNat (Q_err * resZ.natAbs) dZ.toNat : ℝ) * ((M_V : ℝ) * (cDen : ℝ))
  linarith

/-- Sum of `neumannCellCeil` across all `2^m` columns for one row `vRow` at index `rowIdx`. -/
def rowErrTree {n : ℕ} (M_V Q_err : ℕ) (vRow : BinTree ℤ n) :
    {m : ℕ} → Bits m → Bool → BinTree (BinTree ℤ n) m → BinTree ℤ m → ℕ
  | 0, .nil, isDiag, .leaf cCol, .leaf cDen =>
      neumannCellCeil M_V Q_err isDiag cDen (dotTree vRow cCol)
  | _ + 1, .cons b bs, isDiag, .node cl cr, .node dl dr =>
      rowErrTree M_V Q_err vRow bs (isDiag && !b) cl dl +
      rowErrTree M_V Q_err vRow bs (isDiag && b) cr dr

private lemma rowErrTree_bound {n : ℕ} (M_V Q_err : ℕ) (vRow : BinTree ℤ n)
    (hMV : 0 < M_V) (hQ : 0 < Q_err) :
    {m : ℕ} → (rowIdx : Bits m) → (isDiag : Bool) →
      (cCols : BinTree (BinTree ℤ n) m) → (cDens : BinTree ℤ m) →
      (∀ j : G2 m, 0 < evalTree cDens j) →
      ∑ j : G2 m,
        |(if isDiag && decide (evalBits rowIdx = j) then (1 : ℝ) else 0) -
          (dotTree vRow (evalTree cCols j) : ℝ) / ((M_V : ℝ) * ((evalTree cDens j : ℤ) : ℝ))| ≤
        (rowErrTree M_V Q_err vRow rowIdx isDiag cCols cDens : ℝ) / (Q_err : ℝ)
  | 0, .nil, isDiag, .leaf cCol, .leaf cDen, hDen => by
    have hu : (Finset.univ : Finset (G2 0)) = {Fin.elim0} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]; exact Subsingleton.elim x Fin.elim0
    rw [hu, Finset.sum_singleton]
    have hEq : evalBits Bits.nil = (Fin.elim0 : G2 0) := rfl
    simp only [hEq, decide_true, Bool.and_true, rowErrTree, evalTree]
    exact neumannCellCeil_bound M_V Q_err isDiag cDen (dotTree vRow cCol) hMV hQ (hDen Fin.elim0)
  | m + 1, .cons b bs, isDiag, .node cl cr, .node dl dr, hDen => by
    rw [sum_G2_succ]
    simp only [rowErrTree, Nat.cast_add, add_div, evalTree, Fin.cons_zero, Fin.cons_succ,
      ↓reduceIte, one_ne_zero]
    have hDenL : ∀ j : G2 m, 0 < evalTree dl j := fun j => by
      simpa [evalTree] using hDen (Fin.cons 0 j)
    have hDenR : ∀ j : G2 m, 0 < evalTree dr j := fun j => by
      simpa [evalTree] using hDen (Fin.cons 1 j)
    have hL := rowErrTree_bound M_V Q_err vRow hMV hQ bs (isDiag && !b) cl dl hDenL
    have hR := rowErrTree_bound M_V Q_err vRow hMV hQ bs (isDiag && b) cr dr hDenR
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
    exact add_le_add hL hR

/-- Recursive Boolean checker for `2 * rowErrTree ≤ Q_err` across all rows in a subtree. -/
def checkRowsErr {n : ℕ} (M_V Q_err : ℕ) (cCols : BinTree (BinTree ℤ n) n) (cDens : BinTree ℤ n) :
    {m : ℕ} → (Bits m → Bits n) → BinTree (BinTree ℤ n) m → Bool
  | 0, mkIdx, .leaf vRow =>
      decide (2 * rowErrTree M_V Q_err vRow (mkIdx .nil) true cCols cDens ≤ Q_err)
  | _ + 1, mkIdx, .node l r =>
      checkRowsErr M_V Q_err cCols cDens (fun bs => mkIdx (.cons false bs)) l &&
      checkRowsErr M_V Q_err cCols cDens (fun bs => mkIdx (.cons true bs)) r

private lemma checkRowsErr_sound {n : ℕ} (M_V Q_err : ℕ)
    (cCols : BinTree (BinTree ℤ n) n) (cDens : BinTree ℤ n) :
    {m : ℕ} → (mkIdx : Bits m → Bits n) → (vRows : BinTree (BinTree ℤ n) m) →
      checkRowsErr M_V Q_err cCols cDens mkIdx vRows = true →
      ∀ i : G2 m, 2 * rowErrTree M_V Q_err (evalTree vRows i) (mkIdx (bitsOfG2 i)) true cCols cDens ≤ Q_err
  | 0, mkIdx, .leaf vRow, h, i => by
    simp only [checkRowsErr, decide_eq_true_eq] at h
    simpa [evalTree, bitsOfG2] using h
  | _ + 1, mkIdx, .node l r, h, i => by
    simp only [checkRowsErr, Bool.and_eq_true] at h
    simp only [evalTree, bitsOfG2]
    rcases zmod2_eq_zero_or_one (i 0) with hi | hi
    · simp only [hi, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
      exact checkRowsErr_sound M_V Q_err cCols cDens _ l h.1 (fun k => i k.succ)
    · simp only [hi, one_ne_zero, ↓reduceIte, ne_eq, not_false_eq_true, decide_true]
      exact checkRowsErr_sound M_V Q_err cCols cDens _ r h.2 (fun k => i k.succ)

/-- Recursive Boolean checker for `absSumTree vRow ≤ K_V_num` across all rows in a subtree. -/
def checkRowsAbs {n : ℕ} (K_V_num : ℕ) : {m : ℕ} → BinTree (BinTree ℤ n) m → Bool
  | 0, .leaf vRow => decide (absSumTree vRow ≤ K_V_num)
  | _ + 1, .node l r => checkRowsAbs K_V_num l && checkRowsAbs K_V_num r

private lemma checkRowsAbs_sound {n : ℕ} (K_V_num : ℕ) :
    {m : ℕ} → (vRows : BinTree (BinTree ℤ n) m) →
      checkRowsAbs K_V_num vRows = true →
      ∀ i : G2 m, absSumTree (evalTree vRows i) ≤ K_V_num
  | 0, .leaf vRow, h, _ => by
    simp only [checkRowsAbs, decide_eq_true_eq] at h; exact h
  | _ + 1, .node l r, h, i => by
    simp only [checkRowsAbs, Bool.and_eq_true] at h
    simp only [evalTree]
    split_ifs
    · exact checkRowsAbs_sound K_V_num l h.1 _
    · exact checkRowsAbs_sound K_V_num r h.2 _

/-- Master box theorem: certifies `IsSchmidtNumberLe 5 (prodIsoState (fun _ => 2) F)`
for every `F : Fin n → ℝ` in the `ℓ_∞` cube `[f - ε, f + ε]^n`, using a verified
integer Gram-factor moment tree, `S_n`-averaged base weights, and an integer Neumann
preconditioner `V_tree / M_V`. -/
theorem gramFactor_box_isSchmidtNumberLe_five {n m : ℕ}
    (f ε r_base_bound w_min : ℝ)
    (hε : 0 ≤ ε) (hrb : 0 ≤ r_base_bound)
    (hf_lo : 0 ≤ f - ε) (hf_hi : f + ε ≤ 1)
    (X : Fin m → BinTree Vec5 n)
    (M : Fin m → BinTree ℤ n)
    (hM : ∀ k : Fin m, gramMomentsTree (X k) = M k)
    (hD_pos : ∀ k : Fin m, 0 < evalTree (M k) 0)
    (w_base : Fin m → ℝ)
    (hw_min : ∀ k : Fin m, w_min ≤ w_base k)
    (h_base_match : ∀ c : Fin (n + 1),
      |(∑ k : Fin m, w_base k *
          (((cardSumsTree (M k)).getD c.val 0 : ℝ) /
            ((n.choose c.val : ℝ) * ((evalTree (M k) 0 : ℤ) : ℝ)))) -
        (2 * f - 1) ^ c.val| ≤ r_base_bound)
    (pivK : BinTree (Fin m) n)
    (pivP : BinTree (Equiv.Perm (Fin n)) n)
    (h_piv_inj : Function.Injective (fun j : G2 n => (evalTree pivK j, evalTree pivP j)))
    (cCols : BinTree (BinTree ℤ n) n)
    (cDens : BinTree ℤ n)
    (hcCols : ∀ j u : G2 n,
      evalTree (evalTree cCols j) u = evalTree (M (evalTree pivK j)) (permG2 (evalTree pivP j) u))
    (hcDens : ∀ j : G2 n, evalTree cDens j = evalTree (M (evalTree pivK j)) 0)
    (V_tree : BinTree (BinTree ℤ n) n)
    (M_V Q_err K_V_num : ℕ)
    (hMV : 0 < M_V) (hQ : 0 < Q_err)
    (h_err : checkRowsErr M_V Q_err cCols cDens id V_tree = true)
    (h_V : checkRowsAbs K_V_num V_tree = true)
    (h_margin : 2 * ((K_V_num : ℝ) / (M_V : ℝ)) * (2 * (n : ℝ) * ε + r_base_bound) ≤
      w_min / (n.factorial : ℝ))
    (F : Fin n → ℝ) (hF : ∀ i : Fin n, |F i - f| ≤ ε) :
    IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F) := by
  let C : Matrix (G2 n) (G2 n) ℝ := fun u j =>
    ((evalTree (evalTree cCols j) u : ℤ) : ℝ) / ((evalTree cDens j : ℤ) : ℝ)
  let V : Matrix (G2 n) (G2 n) ℝ := fun i k =>
    ((evalTree (evalTree V_tree i) k : ℤ) : ℝ) / (M_V : ℝ)
  have hDens_pos : ∀ j : G2 n, 0 < evalTree cDens j := fun j => by
    rw [hcDens j]; exact hD_pos (evalTree pivK j)
  have hMV_pos : (0 : ℝ) < (M_V : ℝ) := by exact_mod_cast hMV
  have hQ_pos : (0 : ℝ) < (Q_err : ℝ) := by exact_mod_cast hQ
  have h_V_bound : ∀ i : G2 n, ∑ k : G2 n, |V i k| ≤ (K_V_num : ℝ) / (M_V : ℝ) := by
    intro i
    have hrow := checkRowsAbs_sound K_V_num V_tree h_V i
    have hsum : ∑ k : G2 n, |V i k| = (absSumTree (evalTree V_tree i) : ℝ) / (M_V : ℝ) := by
      rw [absSumTree_eq, Finset.sum_div]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [V, abs_div, abs_of_pos hMV_pos]
    rw [hsum]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hrow) (le_of_lt hMV_pos)
  have h_err_bound : ∀ i : G2 n, ∑ j : G2 n, |(1 - V * C) i j| ≤ 1 / 2 := by
    intro i
    have hrow_nat := checkRowsErr_sound M_V Q_err cCols cDens id V_tree h_err i
    have hrow_le : (rowErrTree M_V Q_err (evalTree V_tree i) (bitsOfG2 i) true cCols cDens : ℝ) /
        (Q_err : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 2)]
      have : (2 * rowErrTree M_V Q_err (evalTree V_tree i) (bitsOfG2 i) true cCols cDens : ℝ) ≤ (Q_err : ℝ) := by
        exact_mod_cast hrow_nat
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
      (rowErrTree_bound M_V Q_err (evalTree V_tree i) hMV hQ (bitsOfG2 i) true cCols cDens hDens_pos)
      hrow_le
  let baseMom : Finset (Fin n) → ℝ := fun U =>
    ∑ k : Fin m, w_base k *
      (((n.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin n),
        gramWalshMoment (permFactor σ (evalVec5 (X k)) * (permFactor σ (evalVec5 (X k)))ᵀ) U)
  let r : G2 n → ℝ := fun u =>
    (∏ i ∈ suppOfG2 u, (2 * F i - 1)) - baseMom (suppOfG2 u)
  have hbase_eq : ∀ U : Finset (Fin n),
      baseMom U = ∑ k : Fin m, w_base k *
        (((cardSumsTree (M k)).getD U.card 0 : ℝ) /
          ((n.choose U.card : ℝ) * ((evalTree (M k) 0 : ℤ) : ℝ))) := by
    intro U
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [perm_avg_walshMoment_eq]
    have hD_ne : ((evalTree (gramMomentsTree (X k)) 0 : ℤ) : ℝ) ≠ 0 := by
      rw [hM k]; exact ne_of_gt (by exact_mod_cast hD_pos k)
    have hwalsh_k : ∀ V : Finset (Fin n),
        gramWalshMoment (evalVec5 (X k) * (evalVec5 (X k))ᵀ) V =
        ((evalTree (M k) (indVec V) : ℤ) : ℝ) / ((evalTree (M k) 0 : ℤ) : ℝ) := fun V => by
      rw [gramMomentsTree_walsh_eq (X k) V hD_ne, hM k]
    simp_rw [hwalsh_k, ← Finset.sum_div, ← cardSumsTree_eq (M k) U.card]
    ring
  have hr_bound : ∀ u : G2 n, |r u| ≤ 2 * (n : ℝ) * ε + r_base_bound := by
    intro u
    let U := suppOfG2 u
    have hUcard : U.card < n + 1 := by
      have : U.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ U
      omega
    have h1 := cube_walsh_lipschitz F f ε hε hf_lo hf_hi hF U
    have h2 := h_base_match ⟨U.card, hUcard⟩
    rw [← hbase_eq U] at h2
    have hsplit : r u =
        ((∏ i ∈ U, (2 * F i - 1)) - (2 * f - 1) ^ U.card) +
        ((2 * f - 1) ^ U.card - baseMom U) := by
      dsimp only [r, U]; ring
    rw [hsplit]
    have h2' : |(2 * f - 1) ^ U.card - baseMom U| ≤ r_base_bound := by
      rwa [abs_sub_comm]
    linarith [abs_add_le ((∏ i ∈ U, (2 * F i - 1)) - (2 * f - 1) ^ U.card)
      ((2 * f - 1) ^ U.card - baseMom U)]
  obtain ⟨δ, hCδ, hδ_bound⟩ := neumann_inv_perturbation C V
    ((K_V_num : ℝ) / (M_V : ℝ)) (2 * (n : ℝ) * ε + r_base_bound)
    (div_nonneg (Nat.cast_nonneg _) (le_of_lt hMV_pos))
    (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg n)) hε) hrb)
    h_err_bound h_V_bound r hr_bound
  let eIdx : Fin (Fintype.card (Fin m × Equiv.Perm (Fin n))) ≃ Fin m × Equiv.Perm (Fin n) :=
    (Fintype.equivFin (Fin m × Equiv.Perm (Fin n))).symm
  let wPair : Fin m × Equiv.Perm (Fin n) → ℝ := fun p =>
    w_base p.1 / (n.factorial : ℝ) +
      ∑ j : G2 n, if (evalTree pivK j, evalTree pivP j) = p then δ j else 0
  let XPair : Fin m × Equiv.Perm (Fin n) → Matrix (G2 n) (Fin 5) ℝ := fun p =>
    permFactor p.2 (evalVec5 (X p.1))
  have hwPair_nonneg : ∀ p : Fin m × Equiv.Perm (Fin n), 0 ≤ wPair p := by
    intro p
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hbase_ge : w_min / (n.factorial : ℝ) ≤ w_base p.1 / (n.factorial : ℝ) :=
      div_le_div_of_nonneg_right (hw_min p.1) (le_of_lt hfac_pos)
    by_cases hex : ∃ j : G2 n, (evalTree pivK j, evalTree pivP j) = p
    · rcases hex with ⟨j₀, hj₀⟩
      have hsum : (∑ j : G2 n, if (evalTree pivK j, evalTree pivP j) = p then δ j else 0) = δ j₀ := by
        rw [Finset.sum_eq_single j₀]
        · simp [hj₀]
        · intro j _ hne
          have hne' : (evalTree pivK j, evalTree pivP j) ≠ p := fun h =>
            hne (h_piv_inj (h.trans hj₀.symm))
          simp [hne']
        · intro h; exact absurd (Finset.mem_univ j₀) h
      dsimp only [wPair]
      rw [hsum]
      have hlo := (abs_le.mp (hδ_bound j₀)).1
      linarith
    · have hsum : (∑ j : G2 n, if (evalTree pivK j, evalTree pivP j) = p then δ j else 0) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hne : (evalTree pivK j, evalTree pivP j) ≠ p := fun h => hex ⟨j, h⟩
          simp [hne]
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
        (evalVec5 (X p.1) * (evalVec5 (X p.1))ᵀ) (eG a) (eG b) := fun a b => by
      simp [XPair, Matrix.mul_apply, permFactor, eG]
    simp_rw [hP]
    rw [Fintype.sum_equiv eG _ (fun a => ∑ b : G2 n, (evalVec5 (X p.1) * (evalVec5 (X p.1))ᵀ) a (eG b) ^ 2)
      (fun _ => rfl)]
    have heq : (∑ a : G2 n, ∑ b : G2 n, (evalVec5 (X p.1) * (evalVec5 (X p.1))ᵀ) a (eG b) ^ 2) =
        ∑ a : G2 n, ∑ b : G2 n, (evalVec5 (X p.1) * (evalVec5 (X p.1))ᵀ) a b ^ 2 :=
      Finset.sum_congr rfl fun a _ =>
        Fintype.sum_equiv eG _ (fun b => (evalVec5 (X p.1) * (evalVec5 (X p.1))ᵀ) a b ^ 2) (fun _ => rfl)
    rw [heq]
    have hD2 : (0 : ℝ) < ((evalTree (gramMomentsTree (X p.1)) 0 : ℤ) : ℝ) := by
      rw [hM p.1]; exact_mod_cast hD_pos p.1
    rw [gramMomentsTree_D_eq] at hD2
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
    exact pos_of_mul_pos_right hD2 (le_of_lt h2n_pos)
  have hwalsh_pair : ∀ U : Finset (Fin n),
      ∑ p : Fin m × Equiv.Perm (Fin n),
        wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U =
      ∏ i ∈ U, (2 * F i - 1) := by
    intro U
    have hsplit : ∑ p : Fin m × Equiv.Perm (Fin n),
        wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U =
      (∑ p : Fin m × Equiv.Perm (Fin n),
        (w_base p.1 / (n.factorial : ℝ)) * gramWalshMoment (XPair p * (XPair p)ᵀ) U) +
      (∑ p : Fin m × Equiv.Perm (Fin n),
        (∑ j : G2 n, if (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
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
        (∑ j : G2 n, if (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
          gramWalshMoment (XPair p * (XPair p)ᵀ) U) =
        (C.mulVec δ) (indVec U) := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp only [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hite : ∀ p : Fin m × Equiv.Perm (Fin n),
          (if (evalTree pivK j, evalTree pivP j) = p then δ j else 0) *
            gramWalshMoment (XPair p * (XPair p)ᵀ) U =
          if (evalTree pivK j, evalTree pivP j) = p then
            δ j * gramWalshMoment (XPair (evalTree pivK j, evalTree pivP j) *
              (XPair (evalTree pivK j, evalTree pivP j))ᵀ) U
          else 0 := fun p => by
        split_ifs with h
        · rw [h]
        · simp
      rw [Finset.sum_congr rfl (fun p _ => hite p), Finset.sum_ite_eq]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hCentry : C (indVec U) j =
          gramWalshMoment (XPair (evalTree pivK j, evalTree pivP j) *
            (XPair (evalTree pivK j, evalTree pivP j))ᵀ) U := by
        dsimp only [XPair, C]
        rw [gramFactor_perm_walshMoment]
        have hD_ne : ((evalTree (gramMomentsTree (X (evalTree pivK j))) 0 : ℤ) : ℝ) ≠ 0 := by
          rw [hM]; exact ne_of_gt (by exact_mod_cast hD_pos _)
        rw [gramMomentsTree_walsh_eq _ _ hD_ne, hM, indVec_map_symm, hcCols, hcDens]
      rw [hCentry, mul_comm]
    rw [hpart1, hpart2, hCδ]
    dsimp only [r]
    rw [suppOfG2_indVec]
    ring
  refine gramFactor_mixture_isSchmidtNumberLe_five F (fun idx => wPair (eIdx idx))
    (fun idx => XPair (eIdx idx))
    (fun idx => hwPair_nonneg (eIdx idx))
    (fun idx => hDPair_pos (eIdx idx))
    (fun U => ?_)
  rw [Fintype.sum_equiv eIdx _ (fun p => wPair p * gramWalshMoment (XPair p * (XPair p)ᵀ) U)
    (fun _ => rfl)]
  exact hwalsh_pair U

private lemma finset_prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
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

/-- Full box theorem combining exact Schmidt number 5 (`IsSchmidtNumberLe 5 ∧ ¬ IsSchmidtNumberLe 4`)
and unconditional factor-width `> 5` obstruction (`¬ HasFactorWidthLe 5 (coherenceKernel ...)`),
plus the equal-fidelity upper bound `(2 * F)^n ≤ 5`. -/
theorem gramFactor_box_exact_five_and_fw_gt_five {n : ℕ}
    (f ε r_old : ℝ)
    (h_sn5 : ∀ F : Fin n → ℝ, (∀ i, |F i - f| ≤ ε) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F))
    (_hf_lo : 0 ≤ f - ε) (hf_hi : f + ε ≤ 1)
    (h_sn4_lb : (4 : ℝ) < (2 * (f - ε)) ^ n)
    (hr_old0 : 0 ≤ r_old) (hr_old_le : r_old ≤ 2 * (f - ε) - 1)
    (h_fw_old : ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin n => 2) (fun _ => r_old))) :
    (∀ F : Fin n → ℝ, (∀ i, |F i - f| ≤ ε) →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) F) ∧
      ¬ IsSchmidtNumberLe 4 (prodIsoState (fun _ : Fin n => 2) F) ∧
      ¬ HasFactorWidthLe 5 (coherenceKernel (fun _ : Fin n => 2) (fun i => 2 * F i - 1))) ∧
    (∀ F : ℝ, 0 ≤ F → F ≤ 1 →
      IsSchmidtNumberLe 5 (prodIsoState (fun _ : Fin n => 2) (fun _ => F)) →
      (2 * F) ^ n ≤ 5) := by
  constructor
  · intro F hF
    have hF01 : ∀ i : Fin n, 0 ≤ F i ∧ F i ≤ 1 := fun i => by
      have hi := abs_le.mp (hF i)
      exact ⟨by linarith, by linarith⟩
    refine ⟨h_sn5 F hF, ?_, ?_⟩
    · intro h4
      have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin n => 2)
        (fun _ => le_rfl) F hF01).1 4 h4
      have hlb' : ∏ i : Fin n, max 1 (2 * F i) ≤ 4 := by simpa using hlb
      have hprod_ge : (2 * (f - ε)) ^ n ≤ ∏ i : Fin n, max 1 (2 * F i) := by
        have hconst : (2 * (f - ε)) ^ n = ∏ _i : Fin n, (2 * (f - ε)) := by
          simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [hconst]
        exact finset_prod_le_prod_of_nonneg Finset.univ (fun _ => 2 * (f - ε)) (fun i => max 1 (2 * F i))
          (fun _ _ => by linarith)
          (fun i _ => le_trans (by linarith [(abs_le.mp (hF i)).1]) (le_max_right 1 (2 * F i)))
      linarith
    · intro hfw
      have hmono := coherenceKernel_dephasing_mono_fw (fun _ : Fin n => r_old)
        (fun i => 2 * F i - 1) (fun _ => hr_old0)
        (fun i => by have hi := (abs_le.mp (hF i)).1; linarith) hfw
      exact h_fw_old hmono
  · intro F hF0 hF1 h5
    have hlb := (thm_divisible_and_overhead_isotropic (fun _ : Fin n => 2)
      (fun _ => le_rfl) (fun _ => F) (fun _ => ⟨hF0, hF1⟩)).1 5 h5
    have hlb' : ∏ _i : Fin n, max 1 (2 * F) ≤ 5 := by simpa using hlb
    have hprod_ge : (2 * F) ^ n ≤ ∏ _i : Fin n, max 1 (2 * F) := by
      have hconst : (2 * F) ^ n = ∏ _i : Fin n, (2 * F) := by
        simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst]
      exact finset_prod_le_prod_of_nonneg Finset.univ (fun _ => 2 * F) (fun _ => max 1 (2 * F))
        (fun _ _ => by linarith) (fun _ _ => le_max_right 1 (2 * F))
    exact le_trans hprod_ge hlb'

end IsotropicZeroErrorSchmidt.GramFactorCertCore
