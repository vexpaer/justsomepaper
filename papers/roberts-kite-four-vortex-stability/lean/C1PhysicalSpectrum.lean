module

public import C1GaugeMatrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace KiteDynamics

open Matrix Polynomial

set_option maxHeartbeats 2000000 in
theorem c1_section_slope_diagonal_blocks (m k l : ℝ) (i j : Fin 2) :
    c1SectionSlope m k l (c1Basis (Fin.castLE (by decide) j)) (Fin.castLE (by decide) i) = 0 ∧
    c1SectionSlope m k l (c1Basis (Fin.natAdd 2 j)) (Fin.natAdd 2 i) = 0 := by
  fin_cases i <;> fin_cases j <;> constructor <;>
    norm_num [c1SectionSlope, c1VelocitySlope, c1WidthSlope, c1Basis, gaugeChart, kite,
      pairDerivative, Fin.sum_univ_succ, fourCirculations, Fin.castLE, Fin.natAdd] <;> ring_nf

theorem c1_off_diagonal_quartic (a b c d e f g h : ℝ) :
    (!![0,0,a,b; 0,0,c,d; e,f,0,0; g,h,0,0] : Matrix (Fin 4) (Fin 4) ℝ).charpoly =
      X^4 - C (a*e+b*g+c*f+d*h)*X^2 + C ((a*d-b*c)*(e*h-f*g)) := by
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.charmatrix_apply, Matrix.submatrix_apply,
    Fin.succAbove, Fin.castSucc, Fin.succ, map_sub, map_mul, map_add]
  ring

set_option maxHeartbeats 1200000 in
/-- The actual rotating-frame partial-derivative matrix has the quartic
characteristic polynomial analyzed by the rational C1 certificate. -/
theorem c1_physical_charpoly {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L) :
    Matrix.charpoly (c1PhysicalMatrix k l : Matrix (Fin 4) (Fin 4) ℝ) =
      X^4 + C (c1ReducedTrace k l)*X^2 + C (c1ReducedDet k l) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := c1PhysicalMatrix k l
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hSlope (i j : Fin 4) : A i j = c1SectionSlope (kiteCirculation k l) k l (c1Basis j) i :=
    (c1_physical_matrix_eq k l hz i j).trans (c1_section_slope_eq_eval k l i j).symm
  have H (i j : Fin 2) :
      A (Fin.castLE (by decide) i) (Fin.castLE (by decide) j) = 0 ∧
      A (Fin.natAdd 2 i) (Fin.natAdd 2 j) = 0 := by
    simpa only [hSlope] using c1_section_slope_diagonal_blocks (kiteCirculation k l) k l i j
  have cast0 : Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) = (0 : Fin 4) := by decide
  have cast1 : Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) = (1 : Fin 4) := by decide
  have plus0 : Fin.natAdd 2 (0 : Fin 2) = (2 : Fin 4) := by decide
  have plus1 : Fin.natAdd 2 (1 : Fin 2) = (3 : Fin 4) := by decide
  have h00 := H 0 0
  have h01 := H 0 1
  have h10 := H 1 0
  have h11 := H 1 1
  simp only [cast0, cast1, plus0, plus1] at h00 h01 h10 h11
  have hA : A = !![0,0,A 0 2,A 0 3; 0,0,A 1 2,A 1 3;
      A 2 0,A 2 1,0,0; A 3 0,A 3 1,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j
    · change A 0 0 = 0
      exact h00.1
    · change A 0 1 = 0
      exact h01.1
    · rfl
    · rfl
    · change A 1 0 = 0
      exact h10.1
    · change A 1 1 = 0
      exact h11.1
    · rfl
    · rfl
    · rfl
    · rfl
    · change A 2 2 = 0
      exact h00.2
    · change A 2 3 = 0
      exact h01.2
    · rfl
    · rfl
    · change A 3 2 = 0
      exact h10.2
    · change A 3 3 = 0
      exact h11.2
  obtain ⟨hT,hD,_⟩ := c1_physical_block_invariants hk hl
  change A.charpoly = _
  calc
    A.charpoly = _ := (congrArg Matrix.charpoly hA).trans
      (c1_off_diagonal_quartic (A 0 2) (A 0 3) (A 1 2) (A 1 3)
        (A 2 0) (A 2 1) (A 3 0) (A 3 1))
    _ = _ := by
      rw [hT,hD]
      simp only [c1PhysicalBlock, cast0, cast1, map_sub, map_add, map_neg, map_mul]
      change X^4 - (C (A 0 2)*C (A 2 0)+C (A 0 3)*C (A 3 0)+
        C (A 1 2)*C (A 2 1)+C (A 1 3)*C (A 3 1))*X^2 +
        (C (A 0 2)*C (A 1 3)-C (A 0 3)*C (A 1 2))*
          (C (A 2 0)*C (A 3 1)-C (A 2 1)*C (A 3 0)) = _
      ring

end KiteDynamics
