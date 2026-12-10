module
import Mathlib

/-! Finite real-matrix lifting and symmetric rank-one measurement construction.
The lifting theorem requires an invertible row Gram matrix and equality of the
two Gram matrices. These hypotheses must be established for the PN6 data. -/

open Matrix
open scoped BigOperators

namespace PN6ThreeCopySLD
namespace FiniteMeasurement

noncomputable section

variable {p q m : Type*} [Fintype p] [Fintype q] [Fintype m]
  [DecidableEq p] [DecidableEq q] [DecidableEq m]

/-- Explicit full-row-rank Douglas factor, without invoking an SVD. -/
def lift (B : Matrix p q ℝ) (X : Matrix p m ℝ) : Matrix q m ℝ :=
  Bᴴ * (B * Bᴴ)⁻¹ * X

omit [DecidableEq m] in
theorem lift_eq_and_contracts
    (B : Matrix p q ℝ) (X : Matrix p m ℝ)
    (hG : (B * Bᴴ).PosDef) (hX : X * Xᴴ = B * Bᴴ) :
    B * lift B X = X ∧
    (1 - lift B X * (lift B X)ᴴ : Matrix q q ℝ).PosSemidef := by
  let G : Matrix p p ℝ := B * Bᴴ
  let K : Matrix q m ℝ := lift B X
  have hG' : G.PosDef := hG
  have hdet : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG'.isUnit
  have hright : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet
  have hleft : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hdet
  have hinv : (G⁻¹)ᴴ = G⁻¹ := hG'.inv.isHermitian.eq
  have hK : K = Bᴴ * G⁻¹ * X := rfl
  have hBK : B * K = X := by
    rw [hK]
    calc
      B * (Bᴴ * G⁻¹ * X) = (G * G⁻¹) * X := by
        simp only [G, Matrix.mul_assoc]
      _ = X := by rw [hright, Matrix.one_mul]
  let P : Matrix q q ℝ := Bᴴ * G⁻¹ * B
  have hKK : K * Kᴴ = P := by
    rw [hK, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hinv]
    calc
      Bᴴ * G⁻¹ * X * (Xᴴ * (G⁻¹ * B)) =
          Bᴴ * (G⁻¹ * (X * Xᴴ) * G⁻¹) * B := by
        simp only [Matrix.mul_assoc]
      _ = P := by
        rw [hX, ← show G = B * Bᴴ from rfl, hleft, Matrix.one_mul]
  have hPstar : Pᴴ = P := by
    simp only [P, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hinv, Matrix.mul_assoc]
  have hPP : P * P = P := by
    calc
      P * P = Bᴴ * (G⁻¹ * G * G⁻¹) * B := by
        simp only [P, G, Matrix.mul_assoc]
      _ = P := by rw [hleft, Matrix.one_mul]
  have hDstar : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPstar]
  have hDD : (1 - P) * (1 - P)ᴴ = 1 - P := by
    simp only [hDstar, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hPP]
    abel
  refine ⟨hBK, ?_⟩
  change (1 - K * Kᴴ).PosSemidef
  rw [hKK, ← hDD]
  exact Matrix.posSemidef_self_mul_conjTranspose (1 - P)

/-- Matrix of product vectors, with rows indexed by parameter/support pairs. -/
def productFactorMatrix {s : Type*} (u : m → p → ℝ) (v : m → s → ℝ) :
    Matrix (p × s) m ℝ :=
  fun r a => u a r.1 * v a r.2

/-- The coordinate identity follows from the actual matrix product equality. -/
omit [DecidableEq m] in
theorem lift_coordinate
    {s : Type*} [Fintype s] [DecidableEq s]
    (B : Matrix (p × s) q ℝ) (u : m → p → ℝ) (v : m → s → ℝ)
    (hG : (B * Bᴴ).PosDef)
    (hX : productFactorMatrix u v * (productFactorMatrix u v)ᴴ = B * Bᴴ) :
    ∃ K : Matrix q m ℝ, (1 - K * Kᴴ : Matrix q q ℝ).PosSemidef ∧
      ∀ a j b, (∑ l, B (j,b) l * K l a) = u a j * v a b := by
  let X := productFactorMatrix u v
  obtain ⟨hBK,hK⟩ := lift_eq_and_contracts B X hG (by simpa [X] using hX)
  refine ⟨lift B X, hK, ?_⟩
  intro a j b
  have hentry := congrFun (congrFun hBK (j,b)) a
  simpa [X, productFactorMatrix, Matrix.mul_apply] using hentry


/-- A symmetric sign-paired rank-one effect on a finite real ambient space. -/
def pairedEffect (a c : m → q → ℝ) (i : m) (sign : Bool) : Matrix q q ℝ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec
    (fun x => a i x + (if sign then c i x else -c i x))
    (fun x => a i x + (if sign then c i x else -c i x))

omit [Fintype q] [Fintype m] [DecidableEq q] [DecidableEq m] in
theorem pairedEffect_posSemidef (a c : m → q → ℝ) (i : m) (sign : Bool) :
    (pairedEffect a c i sign).PosSemidef := by
  unfold pairedEffect
  apply Matrix.PosSemidef.smul _ (by norm_num : (0 : ℝ) ≤ 1/2)
  simpa using Matrix.posSemidef_vecMulVec_self_star
    (fun x => a i x + (if sign then c i x else -c i x))

omit [Fintype q] [Fintype m] [DecidableEq q] [DecidableEq m] in
theorem pairedEffect_sum (a c : m → q → ℝ) (i : m) :
    pairedEffect a c i true + pairedEffect a c i false =
      Matrix.vecMulVec (a i) (a i) + Matrix.vecMulVec (c i) (c i) := by
  ext x y
  simp [pairedEffect, Matrix.vecMulVec]

def pairedTotal (a c : m → q → ℝ) : Matrix q q ℝ :=
  ∑ i, (pairedEffect a c i true + pairedEffect a c i false)

/-- The final outcome is the unused positive measurement operator. -/
def residualEffect (a c : m → q → ℝ) : Matrix q q ℝ :=
  1 - pairedTotal a c

omit [DecidableEq q] [DecidableEq m] in
theorem pairedTotal_eq (a c : m → q → ℝ) :
    pairedTotal a c =
      ∑ i, (Matrix.vecMulVec (a i) (a i) + Matrix.vecMulVec (c i) (c i)) := by
  unfold pairedTotal
  apply Finset.sum_congr rfl
  intro i _
  exact pairedEffect_sum a c i

theorem pairedPOVM_complete (a c : m → q → ℝ)
    (h : (1 - ∑ i, (Matrix.vecMulVec (a i) (a i) +
       Matrix.vecMulVec (c i) (c i)) : Matrix q q ℝ).PosSemidef) :
    (∀ i sign, (pairedEffect a c i sign).PosSemidef) ∧
    (residualEffect a c).PosSemidef ∧
    pairedTotal a c + residualEffect a c = 1 := by
  refine ⟨pairedEffect_posSemidef a c, ?_, ?_⟩
  · unfold residualEffect
    rw [pairedTotal_eq]
    exact h
  · unfold residualEffect
    abel


omit [DecidableEq q] [DecidableEq m] in
theorem exists_positive_support_scale (v : m → q → ℝ) :
    ∃ t : ℝ, 0 < t ∧
      t^2 * (∑ i, ∑ j, (v i j)^2) < 1 ∧
      ∀ z : q → ℝ,
        (∑ i, (∑ j, (t * v i j) * z j)^2) ≤
          (t^2 * (∑ i, ∑ j, (v i j)^2)) * (∑ j, (z j)^2) := by
  let C : ℝ := ∑ i, ∑ j, (v i j)^2
  have hC : 0 ≤ C := by
    dsimp [C]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  let t : ℝ := 1 / (1 + C)
  have hden : 0 < 1 + C := by linarith
  have ht : 0 < t := div_pos (by norm_num) hden
  have hsq : 0 < (1 + C)^2 := by positivity
  have hratio : C / (1 + C)^2 < 1 :=
    (div_lt_iff₀ hsq).2 (by nlinarith [sq_nonneg C])
  have hEq : t^2 * C = C / (1 + C)^2 := by
    dsimp [t]
    field_simp [ne_of_gt hden]
    <;> ring
  have hcoef : t^2 * C < 1 := by rw [hEq]; exact hratio
  refine ⟨t, ht, ?_, ?_⟩
  · simpa [C] using hcoef
  · intro z
    let Z : ℝ := ∑ j, (z j)^2
    have hZ : 0 ≤ Z := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hrow (i : m) :
        (∑ j, (t * v i j) * z j)^2 ≤
          (t^2 * ∑ j, (v i j)^2) * Z := by
      calc
        (∑ j, (t * v i j) * z j)^2 =
            t^2 * (∑ j, v i j * z j)^2 := by
          rw [show (∑ j, (t * v i j) * z j) = t * ∑ j, v i j * z j by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            ring]
          ring
        _ ≤ t^2 * ((∑ j, (v i j)^2) * Z) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v i) z) (sq_nonneg t)
        _ = _ := by ring
    have hsum :
        (∑ i, (∑ j, (t * v i j) * z j)^2) ≤
          ∑ i, (t^2 * ∑ j, (v i j)^2) * Z :=
      Finset.sum_le_sum fun i _ => hrow i
    calc
      _ ≤ (t^2 * C) * Z := by
        calc
          (∑ i, (∑ j, (t * v i j) * z j)^2) ≤
              ∑ i, (t^2 * ∑ j, (v i j)^2) * Z := hsum
          _ = (t^2 * C) * Z := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (t^2 * (∑ i, ∑ j, (v i j)^2)) * (∑ j, (z j)^2) := by
        simp [C, Z]

/-- A finite family can be scaled so that its rank-one effects leave a
strictly positive residual operator on the support space. -/
theorem exists_scaled_support_residual (v : m → q → ℝ) :
    ∃ t : ℝ, 0 < t ∧
      (1 - ∑ i, Matrix.vecMulVec (fun j => t * v i j)
        (fun j => t * v i j) : Matrix q q ℝ).PosDef := by
  obtain ⟨t, ht, hcoef, hbound⟩ := exists_positive_support_scale v
  refine ⟨t, ht, Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
  · rw [Matrix.IsHermitian]
    ext i j
    simp [Matrix.one_apply, Matrix.vecMulVec, mul_comm, eq_comm]
  · intro z hz
    have hZ : 0 < ∑ j, (z j)^2 := by
      have hdot : 0 < star z ⬝ᵥ z :=
        (Matrix.dotProduct_star_self_pos_iff (v := z)).2 hz
      simpa [dotProduct, pow_two] using hdot
    have hquad :
        star z ⬝ᵥ
          ((∑ i, Matrix.vecMulVec (fun j => t * v i j)
            (fun j => t * v i j)) *ᵥ z) =
          ∑ i, (∑ j, (t * v i j) * z j)^2 := by
      calc
        _ = ∑ x, ∑ y, ∑ i,
            ((t * v i x) * z x) * ((t * v i y) * z y) := by
          simp [dotProduct, Matrix.mulVec, Matrix.of_apply, Matrix.vecMulVec,
            Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
        _ = ∑ x, ∑ i, ∑ y,
            ((t * v i x) * z x) * ((t * v i y) * z y) := by
          apply Finset.sum_congr rfl
          intro x hx
          exact Finset.sum_comm
        _ = ∑ i, ∑ x, ∑ y,
            ((t * v i x) * z x) * ((t * v i y) * z y) := by
          exact Finset.sum_comm
        _ = ∑ i, (∑ x, (t * v i x) * z x)^2 := by
          apply Finset.sum_congr rfl
          intro i hi
          simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
    have hid : star z ⬝ᵥ ((1 : Matrix q q ℝ) *ᵥ z) =
        ∑ j, (z j)^2 := by
      simp [dotProduct, pow_two]
    have h := hbound z
    rw [sub_mulVec, dotProduct_sub, hid, hquad]
    have hcoef' : t^2 * (∑ i, ∑ j, (v i j)^2) < 1 := hcoef
    nlinarith



/-- Embed a support vector into the left summand of a support/complement space. -/
def supportEmbed {s c : Type*} (v : m → s → ℝ) :
    m → (s ⊕ c) → ℝ :=
  fun i => Sum.elim (v i) (fun _ => 0)

/-- Embed a Douglas-lift column into the orthogonal complement summand. -/
def complementEmbed {s c : Type*} (k : m → c → ℝ) :
    m → (s ⊕ c) → ℝ :=
  fun i => Sum.elim (fun _ => 0) (k i)

/-- The full rank-one vector for the symmetric sign-paired measurement. -/
def fullMeasurementVector {s c : Type*} (t : ℝ)
    (v : m → s → ℝ) (k : m → c → ℝ) :
    m → (s ⊕ c) → ℝ :=
  fun i x => match x with
    | Sum.inl a => t * v i a
    | Sum.inr b => k i b

/-- Coordinate inclusion of the support summand. -/
def leftInclusion {s c : Type*} [DecidableEq s] :
    Matrix (s ⊕ c) s ℝ :=
  fun x y => match x with
    | Sum.inl a => if a = y then 1 else 0
    | Sum.inr _ => 0

/-- Coordinate inclusion of the complement summand. -/
def rightInclusion {s c : Type*} [DecidableEq c] :
    Matrix (s ⊕ c) c ℝ :=
  fun x y => match x with
    | Sum.inl _ => 0
    | Sum.inr a => if a = y then 1 else 0

/-- The direct-sum of two positive-semidefinite blocks is positive semidefinite. -/
theorem posSemidef_fromBlocks_diag
    {s c : Type*} [Fintype s] [Fintype c] [DecidableEq s] [DecidableEq c]
    (A : Matrix s s ℝ) (D : Matrix c c ℝ)
    (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A (0 : Matrix s c ℝ) (0 : Matrix c s ℝ) D).PosSemidef := by
  let L : Matrix (s ⊕ c) s ℝ := leftInclusion
  let R : Matrix (s ⊕ c) c ℝ := rightInclusion
  have hL : (L * A * Lᴴ).PosSemidef := hA.mul_mul_conjTranspose_same L
  have hR : (R * D * Rᴴ).PosSemidef := hD.mul_mul_conjTranspose_same R
  have hEq :
      L * A * Lᴴ + R * D * Rᴴ =
        Matrix.fromBlocks A (0 : Matrix s c ℝ) (0 : Matrix c s ℝ) D := by
    ext x y
    cases x <;> cases y <;>
      simp [L, R, leftInclusion, rightInclusion, Matrix.mul_apply,
        Matrix.conjTranspose_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
  rw [← hEq]
  exact hL.add hR

/-- A contraction on the complement, together with a sufficiently small
support scaling, gives a genuine finite POVM on the full direct-sum space.
The plus/minus effects are positive and the residual effect is positive. -/
theorem exists_paired_POVM_from_complement_contraction
    {s c : Type*} [Fintype s] [Fintype c] [DecidableEq s] [DecidableEq c]
    (v : m → s → ℝ) (k : m → c → ℝ)
    (hK : (1 - ∑ i, Matrix.vecMulVec (k i) (k i) : Matrix c c ℝ).PosSemidef) :
    ∃ t : ℝ, 0 < t ∧
      (∀ i sign, (pairedEffect (supportEmbed (fun i j => t * v i j))
        (complementEmbed k) i sign).PosSemidef) ∧
      (residualEffect (supportEmbed (fun i j => t * v i j))
        (complementEmbed k)).PosSemidef ∧
      pairedTotal (supportEmbed (fun i j => t * v i j))
        (complementEmbed k) +
      residualEffect (supportEmbed (fun i j => t * v i j))
        (complementEmbed k) = 1 := by
  obtain ⟨t, ht, hS⟩ := exists_scaled_support_residual v
  let A : Matrix s s ℝ :=
    1 - ∑ i, Matrix.vecMulVec (fun j => t * v i j) (fun j => t * v i j)
  let D : Matrix c c ℝ := 1 - ∑ i, Matrix.vecMulVec (k i) (k i)
  let a : m → (s ⊕ c) → ℝ := supportEmbed (fun i j => t * v i j)
  let b : m → (s ⊕ c) → ℝ := complementEmbed k
  have hA : A.PosDef := by simpa [A] using hS
  have hD : D.PosSemidef := by simpa [D] using hK
  have hBlock : (Matrix.fromBlocks A (0 : Matrix s c ℝ)
      (0 : Matrix c s ℝ) D).PosSemidef :=
    posSemidef_fromBlocks_diag A D hA.posSemidef hD
  have hBlockEq :
      (1 - ∑ i, (Matrix.vecMulVec (a i) (a i) +
        Matrix.vecMulVec (b i) (b i)) :
        Matrix (s ⊕ c) (s ⊕ c) ℝ) =
      Matrix.fromBlocks A (0 : Matrix s c ℝ) (0 : Matrix c s ℝ) D := by
    ext x y
    cases x <;> cases y <;>
      simp [A, D, a, b, supportEmbed, complementEmbed,
        Matrix.vecMulVec, Matrix.one_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂]
  have hEffects :
      (1 - ∑ i, (Matrix.vecMulVec (a i) (a i) +
        Matrix.vecMulVec (b i) (b i)) :
        Matrix (s ⊕ c) (s ⊕ c) ℝ).PosSemidef := by
    rw [hBlockEq]
    exact hBlock
  have hPOVM := pairedPOVM_complete a b hEffects
  exact ⟨t, ht, hPOVM.1, hPOVM.2.1, hPOVM.2.2⟩

end

end FiniteMeasurement
end PN6ThreeCopySLD
