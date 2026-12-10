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

theorem lift_eq_and_contracts
    (B : Matrix p q ℝ) (X : Matrix p m ℝ)
    (hG : (B * Bᴴ).PosDef) (hX : X * Xᴴ = B * Bᴴ) :
    B * lift B X = X ∧
    (1 - lift B X * (lift B X)ᴴ : Matrix q q ℝ).PosSemidef := by
  let G : Matrix p p ℝ := B * Bᴴ
  let K : Matrix q m ℝ := lift B X
  have hG' : G.PosDef := hG
  have hdet : IsUnit G.det := Matrix.isUnit_iff_isUnit_det.mp hG'.isUnit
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
        change Bᴴ * (G⁻¹ * (X * Xᴴ) * G⁻¹) * B = _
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

/-- The coordinate identity follows from the actual matrix product equality. -/
theorem lift_coordinate
    {s : Type*} [Fintype s] [DecidableEq s]
    (B : Matrix (p × s) q ℝ) (u : m → p → ℝ) (v : m → s → ℝ)
    (hG : (B * Bᴴ).PosDef)
    (hX : (fun r a => u a r.1 * v a r.2 : Matrix (p × s) m ℝ) *
      (fun r a => u a r.1 * v a r.2 : Matrix (p × s) m ℝ)ᴴ = B * Bᴴ) :
    ∃ K : Matrix q m ℝ, (1 - K * Kᴴ : Matrix q q ℝ).PosSemidef ∧
      ∀ a j b, (∑ l, B (j,b) l * K l a) = u a j * v a b := by
  let X : Matrix (p × s) m ℝ := fun r a => u a r.1 * v a r.2
  obtain ⟨hBK,hK⟩ := lift_eq_and_contracts B X hG hX
  refine ⟨lift B X, hK, ?_⟩
  intro a j b
  exact congrFun (congrFun hBK (j,b)) a


/-- A symmetric sign-paired rank-one effect on a finite real ambient space. -/
def pairedEffect (a c : m → q → ℝ) (i : m) (sign : Bool) : Matrix q q ℝ :=
  (1 / 2 : ℝ) • Matrix.vecMulVec
    (fun x => a i x + (if sign then c i x else -c i x))
    (fun x => a i x + (if sign then c i x else -c i x))

theorem pairedEffect_posSemidef (a c : m → q → ℝ) (i : m) (sign : Bool) :
    (pairedEffect a c i sign).PosSemidef := by
  unfold pairedEffect
  apply Matrix.PosSemidef.smul _ (by norm_num : (0 : ℝ) ≤ 1/2)
  simpa using Matrix.posSemidef_vecMulVec_self_star
    (fun x => a i x + (if sign then c i x else -c i x))

/-- Opposite signs cancel all support/complement cross terms exactly. -/
theorem pairedEffect_sum (a c : m → q → ℝ) (i : m) :
    pairedEffect a c i true + pairedEffect a c i false =
      Matrix.vecMulVec (a i) (a i) + Matrix.vecMulVec (c i) (c i) := by
  ext x y
  simp [pairedEffect, Matrix.vecMulVec]
  ring

def pairedTotal (a c : m → q → ℝ) : Matrix q q ℝ :=
  ∑ i, (pairedEffect a c i true + pairedEffect a c i false)

/-- The final outcome is the unused positive measurement operator. -/
def residualEffect (a c : m → q → ℝ) : Matrix q q ℝ :=
  1 - pairedTotal a c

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

end

end FiniteMeasurement
end PN6ThreeCopySLD
