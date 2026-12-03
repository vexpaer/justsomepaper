module

public import C1PhysicalSpectrum
public import C1Global

@[expose] public section

namespace KiteDynamics
open Matrix Polynomial C1Intervals

private def physicalBlockExpr (i j : Fin 4) : Expr :=
  let A := c1LinearizationExpr .k .l
  A i 2*A 2 j + A i 3*A 3 j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- Both off-diagonal entries remain away from zero at the bracketed collision.
This excludes a scalar repeated-frequency block. -/
theorem c1_physical_hopf_off_diagonal {k l : ℝ}
    (hk : k ∈ c1K) (hl : l ∈ c1L) (hwin : hopfWindowL.contains l)
    (hF : kiteCurve k l = 0) :
    c1PhysicalBlock k l 0 1 < 0 ∧ 0 < c1PhysicalBlock k l 1 0 := by
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have h := c1_physical_matrix_eq k l hz
  have hK := c1_root_in_hopf_window hk hwin hF
  have cast0 : Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) = (0 : Fin 4) := by decide
  have cast1 : Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) = (1 : Fin 4) := by decide
  constructor
  · simpa only [c1PhysicalBlock, physicalBlockExpr, cast0, cast1, h, Expr.eval_add, Expr.eval_mul]
      using certNeg_sound (e := physicalBlockExpr 0 1) hK hwin (by decide +kernel)
  · simpa only [c1PhysicalBlock, physicalBlockExpr, cast0, cast1, h, Expr.eval_add, Expr.eval_mul]
      using certPos_sound (e := physicalBlockExpr 1 0) hK hwin (by decide +kernel)

/-- The square of the full physical matrix is not scalar in the collision
bracket. The nonzero (0,1) entry is a concrete Jordan obstruction. -/
theorem c1_physical_hopf_square_entry {k l : ℝ}
    (hk : k ∈ c1K) (hl : l ∈ c1L) (hwin : hopfWindowL.contains l)
    (hF : kiteCurve k l = 0) :
    let A : Matrix (Fin 4) (Fin 4) ℝ := c1PhysicalMatrix k l
    (A*A) 0 1 < 0 := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := c1PhysicalMatrix k l
  have h := (c1_physical_hopf_off_diagonal hk hl hwin hF).1
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hSlope (i j : Fin 4) : A i j = c1SectionSlope (kiteCirculation k l) k l (c1Basis j) i :=
    (c1_physical_matrix_eq k l hz i j).trans (c1_section_slope_eq_eval k l i j).symm
  have cast0 : Fin.castLE (by decide : 2 ≤ 4) (0 : Fin 2) = (0 : Fin 4) := by decide
  have cast1 : Fin.castLE (by decide : 2 ≤ 4) (1 : Fin 2) = (1 : Fin 4) := by decide
  have h00 : A 0 0 = 0 := by
    simpa only [cast0, ←hSlope] using
      (c1_section_slope_diagonal_blocks (kiteCirculation k l) k l 0 0).1
  have h01 : A 0 1 = 0 := by
    simpa only [cast0, cast1, ←hSlope] using
      (c1_section_slope_diagonal_blocks (kiteCirculation k l) k l 0 1).1
  change (A*A) 0 1 < 0
  have he : (A*A) 0 1 = A 0 0*A 0 1+A 0 1*A 1 1+(A 0 2*A 2 1+A 0 3*A 3 1) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fin.succ_zero_eq_one, Fin.sum_univ_zero]
    change A 0 0*A 0 1+(A 0 1*A 1 1+(A 0 2*A 2 1+(A 0 3*A 3 1+0))) = _
    simp only [add_zero, add_assoc]
  simp only [he, h00, h01, zero_mul, zero_add]
  simpa only [c1PhysicalBlock, cast0, cast1] using h

/-- At the unique bounded-window crossing, the physical polynomial is a
square with positive squared frequency, and its squared-frequency block
is not scalar (as witnessed by the strict off-diagonal sign). -/
theorem c1_physical_hopf_collision :
    ∃ k l s : ℝ, k ∈ c1K ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      0 < s ∧ Matrix.charpoly (c1PhysicalMatrix k l : Matrix (Fin 4) (Fin 4) ℝ) =
        (X^2+C s)^2 ∧ c1PhysicalBlock k l 0 1 < 0 := by
  obtain ⟨k,l,hk,hlo,hhi,hF,hzero⟩ := c1_hopf_discriminant_zero
  have hwin : hopfWindowL.contains l := ⟨hlo.le,hhi.le⟩
  have hlo' : (4767/4000 : ℝ) < l :=
    (by norm_num [hopfLoQ] : (4767/4000 : ℝ) < hopfLoQ).trans hlo
  have hhi' : l < (617/500 : ℝ) :=
    hhi.trans (by norm_num [hopfHiQ] : (hopfHiQ : ℝ) < 617/500)
  have hl : l ∈ c1L := ⟨hlo'.le,hhi'.le⟩
  obtain ⟨g,_,hg⟩ := c1_continuous_kite_branch
  have heq : k = g l := (c1_kiteCurve_strictAnti_k hl).injOn hk (hg l hl).1
    (hF.trans (hg l hl).2.symm)
  have hT := ((c1_whole_window_bounds hg).1 l hl).1
  rw [← heq] at hT
  have hD := c1_discriminant_identity k l
  rw [hzero] at hD
  let s := c1ReducedTrace k l / 2
  have hs : 0 < s := by dsimp [s]; positivity
  have hTs : c1ReducedTrace k l = s+s := by dsimp [s]; ring
  have hDs : c1ReducedDet k l = s*s := by dsimp [s]; nlinarith only [hD]
  refine ⟨k,l,s,hk,hwin,hF,hs,?_,(c1_physical_hopf_off_diagonal hk hl hwin hF).1⟩
  rw [c1_physical_charpoly hk hl, hTs, hDs, map_add, map_mul]
  ring

end KiteDynamics
