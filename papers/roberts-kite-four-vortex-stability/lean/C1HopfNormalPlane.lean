module

public import C1PoissonBracket
public import C1PhysicalHopf
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

@[expose] public section

namespace KiteDynamics
open Matrix Polynomial

noncomputable section

abbrev C1RealMatrix := Matrix (Fin 4) (Fin 4) ℝ

def c1HopfSquareShift (A : C1RealMatrix) (s : ℝ) : C1RealMatrix :=
  A*A + s • 1

def c1HopfNilpotent (A : C1RealMatrix) (s : ℝ) : C1RealMatrix :=
  (-(2*s)⁻¹) • (A * c1HopfSquareShift A s)

/-- Cayley–Hamilton makes the shifted square at the Hopf point square zero. -/
theorem c1_hopf_square_shift_sqzero {A : C1RealMatrix} {s : ℝ}
    (h : A.charpoly = (X^2+C s)^2) :
    c1HopfSquareShift A s * c1HopfSquareShift A s = 0 := by
  have hc := Matrix.aeval_self_charpoly A
  rw [h, map_pow, map_add, map_pow, aeval_X, aeval_C, pow_two, pow_two] at hc
  simpa only [c1HopfSquareShift,Algebra.algebraMap_eq_smul_one] using hc

/-- The real semisimple/nilpotent decomposition of the repeated elliptic
block, including the normalization factor used in the quartic certificate. -/
theorem c1_hopf_jordan_split {A : C1RealMatrix} {s : ℝ} (hs : s ≠ 0)
    (h : A.charpoly = (X^2+C s)^2) :
    let N := c1HopfNilpotent A s
    let J := A-N
    N*N = 0 ∧ A*N = N*A ∧ J*J = (-s) • 1 ∧ A*N = (1/2 : ℝ) • c1HopfSquareShift A s := by
  dsimp only
  let R := c1HopfSquareShift A s
  let N := c1HopfNilpotent A s
  have hr : R*R = 0 := c1_hopf_square_shift_sqzero h
  have ha : A*R = R*A := by
    simp only [R,c1HopfSquareShift,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,mul_assoc]
  have hn : A*N = N*A := by
    simp only [N,c1HopfNilpotent,mul_smul_comm,smul_mul_assoc, mul_assoc]
    rw [show A*c1HopfSquareShift A s = c1HopfSquareShift A s*A from ha]
  have hn2 : N*N = 0 := by
    change ((-(2*s)⁻¹) • (A*R))*((-(2*s)⁻¹) • (A*R)) = _
    simp only [smul_mul_assoc,mul_smul_comm]
    have hh : (A*R)*(A*R) = A*((R*A)*R) := by noncomm_ring
    rw [hh,← ha,mul_assoc,hr,mul_zero,mul_zero,smul_zero,smul_zero]
  have ha2 : A*A = R-s • 1 := by
    simp [R,c1HopfSquareShift]
  have han : A*N = (1/2 : ℝ) • R := by
    change A*((-(2*s)⁻¹) • (A*R)) = _
    rw [mul_smul_comm,← mul_assoc,ha2,sub_mul,hr,smul_mul_assoc,one_mul,zero_sub,
      ← neg_smul,smul_smul]
    congr 1
    field_simp
  refine ⟨hn2,hn,?_,han⟩
  calc
    (A-N)*(A-N) = A*A-A*N-N*A+N*N := by noncomm_ring
    _ = (-s) • 1 := by
      rw [← hn,hn2,han,ha2,neg_smul]
      module


private theorem c1_basis_eq_single (j : Fin 4) :
    c1Basis j = Pi.single j (1 : ℝ) := by
  ext i
  simp [c1Basis,Pi.single_apply,eq_comm]

/-- On arbitrary vectors the certified matrix is the actual section derivative. -/
theorem c1_physical_matrix_mulVec {k l : ℝ} (hz : CollisionFree (kite k l))
    (v : C1Phase) :
    c1PhysicalMatrix k l *ᵥ v =
      fderiv ℝ (c1SectionField (kiteCirculation k l) k l) 0 v := by
  have hv : v = ∑ j : Fin 4, v j • c1Basis j := by
    ext i
    simp [Finset.sum_apply,Pi.smul_apply,c1_basis_eq_single,Pi.single_apply]
  conv_rhs => rw [hv]
  ext i
  simp [mulVec,dotProduct,map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,
    c1_section_fderiv_matrix hz,mul_comm]

/-- The physical matrix is infinitesimally symplectic for the exact two-form. -/
theorem c1_physical_matrix_skew {k l : ℝ} (hz : CollisionFree (kite k l))
    (hm : kiteCirculation k l + 3 ≠ 0) (hm₀ : kiteCirculation k l ≠ 0) (u v : C1Phase) :
    let m := kiteCirculation k l
    let A := c1PhysicalMatrix k l
    c1SectionTwoForm m (A *ᵥ u) v = -c1SectionTwoForm m u (A *ᵥ v) := by
  dsimp only
  simp only [c1_physical_matrix_mulVec hz,c1_section_jacobian_poisson_hessian hm hm₀ hz,
    ContinuousLinearMap.comp_apply,c1_poisson_linear_apply]
  have hs (a b : C1Phase) : c1SectionTwoForm (kiteCirculation k l) a b =
      -c1SectionTwoForm (kiteCirculation k l) b a := by simp only [c1SectionTwoForm]; ring
  rw [hs u,neg_neg,c1_poisson_contract hm hm₀,c1_poisson_contract hm hm₀]
  simpa [c1HessianForm,c1DotLinear,c1Coord,smul_eq_mul,mul_comm] using
    (c1_energy_hessian_symm (m := kiteCirculation k l) hz u v)

private theorem c1_twoForm_smul_left (m a : ℝ) (u v : C1Phase) :
    c1SectionTwoForm m (a • u) v = a*c1SectionTwoForm m u v := by
  simp [c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]; ring

private theorem c1_twoForm_smul_right (m a : ℝ) (u v : C1Phase) :
    c1SectionTwoForm m u (a • v) = a*c1SectionTwoForm m u v := by
  simp [c1SectionTwoForm,Pi.smul_apply,smul_eq_mul]; ring

private theorem c1_twoForm_add_left (m : ℝ) (u w v : C1Phase) :
    c1SectionTwoForm m (u+w) v = c1SectionTwoForm m u v + c1SectionTwoForm m w v := by
  simp [c1SectionTwoForm,Pi.add_apply]; ring

private theorem c1_twoForm_add_right (m : ℝ) (u w v : C1Phase) :
    c1SectionTwoForm m u (w+v) = c1SectionTwoForm m u w + c1SectionTwoForm m u v := by
  simp [c1SectionTwoForm,Pi.add_apply]; ring

/-- The image of the Hamiltonian square-zero part is isotropic. -/
theorem c1_hopf_nilpotent_image_isotropic {m s : ℝ} {A : C1RealMatrix} (hs : s ≠ 0)
    (h : A.charpoly = (X^2+C s)^2)
    (hA : ∀ u v : C1Phase, c1SectionTwoForm m (A *ᵥ u) v = -c1SectionTwoForm m u (A *ᵥ v))
    (u v : C1Phase) :
    c1SectionTwoForm m (c1HopfNilpotent A s *ᵥ u) (c1HopfNilpotent A s *ᵥ v) = 0 := by
  let N := c1HopfNilpotent A s
  have hN (x y : C1Phase) : c1SectionTwoForm m (N *ᵥ x) y =
      -c1SectionTwoForm m x (N *ᵥ y) := by
    simp only [N,c1HopfNilpotent,c1HopfSquareShift,smul_mulVec,←mulVec_mulVec,
      add_mulVec,one_mulVec,mulVec_add,mulVec_smul,
      c1_twoForm_smul_left,c1_twoForm_smul_right,c1_twoForm_add_left,c1_twoForm_add_right]
    simp_rw [hA]
    ring
  change c1SectionTwoForm m (N *ᵥ u) (N *ᵥ v) = 0
  rw [hN,mulVec_mulVec,(c1_hopf_jordan_split hs h).1,zero_mulVec]
  simp [c1SectionTwoForm]


open C1Intervals

private theorem hopf_eval_div (a b : Expr) (k l : ℝ) :
    (a / b).eval k l = a.eval k l / b.eval k l := rfl

def hopfNColumnExpr (i : Fin 4) : Expr :=
  let A := c1LinearizationExpr .k .l
  let B (i : Fin 4) := A i 0*A 0 0+A i 1*A 1 0+A i 2*A 2 0+A i 3*A 3 0
  let T := c1TraceExpr
  Expr.neg (A i 0*(B 0+T/2) + A i 1*B 1 + A i 2*B 2 + A i 3*B 3) * Expr.inv T

/-- Coordinatewise exact expression for the oriented nilpotent image of
the first basis vector; this is the major axis used by the quartic average. -/
theorem c1_hopf_v_expr_eval {k l : ℝ} (hz : CollisionFree (kite k l)) (i : Fin 4) :
    (c1HopfNilpotent (c1PhysicalMatrix k l) (c1ReducedTrace k l/2) *ᵥ c1Basis 0) i =
      (hopfNColumnExpr i).eval k l := by
  have hA := c1_physical_matrix_eq k l hz
  rw [c1_basis_eq_single,Matrix.mulVec_single_one]
  let A : C1RealMatrix := c1PhysicalMatrix k l
  change (c1HopfNilpotent A (c1ReducedTrace k l/2)) i 0 = _
  have ha (i j : Fin 4) : A i j = (c1LinearizationExpr .k .l i j).eval k l := hA i j
  simp only [c1HopfNilpotent,Matrix.smul_apply,smul_eq_mul,c1HopfSquareShift,
    Matrix.mul_apply,Matrix.add_apply,Matrix.one_apply,Fin.sum_univ_succ,Fin.sum_univ_zero,
    add_zero,mul_ite,mul_one,mul_zero]
  simp only [ha,c1ReducedTrace,hopfNColumnExpr]
  norm_num [Expr.eval,hopf_eval_div,div_eq_mul_inv]
  ring

private def hopfKineticExpr : Expr :=
  let m := c1CirculationExpr .k .l
  Expr.neg ((m+2)/(m+3))*hopfNColumnExpr 2 + (m/(m+3))*hopfNColumnExpr 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
/-- Direct rational interval certificate for the positive nilpotent
kinetic orientation, in the actual physical coordinates. -/
theorem c1_hopf_kinetic_sign {k l : ℝ} (hk : k ∈ c1K)
    (hwin : hopfWindowL.contains l) (hF : kiteCurve k l = 0) :
    let A := c1PhysicalMatrix k l
    let m := kiteCirculation k l
    let s := c1ReducedTrace k l / 2
    let e := c1Basis 0
    (1062/100000 : ℝ) < c1SectionTwoForm m (c1HopfNilpotent A s *ᵥ e) e ∧
      c1SectionTwoForm m (c1HopfNilpotent A s *ᵥ e) e < (1064/100000 : ℝ) := by
  dsimp only
  have hz := kite_collisionFree ((c1_rotation_nonzero hk
    (show l ∈ c1L from ⟨(by norm_num [hopfWindowL,hopfLoQ] :
      (4767/4000 : ℝ) ≤ hopfWindowL.lo).trans hwin.1,
      hwin.2.trans (by norm_num [hopfWindowL,hopfHiQ])⟩)).1.ne')
  have hK := c1_root_in_hopf_window hk hwin hF
  have he (i : Fin 4) := c1_hopf_v_expr_eval hz i
  have he' : c1SectionTwoForm (kiteCirculation k l)
      (c1HopfNilpotent (c1PhysicalMatrix k l) (c1ReducedTrace k l/2) *ᵥ c1Basis 0)
      (c1Basis 0) = hopfKineticExpr.eval k l := by
    unfold c1SectionTwoForm
    rw [he 2,he 3]
    norm_num [c1Basis,hopfKineticExpr,Expr.eval_add,Expr.eval_mul,
      Expr.eval,hopf_eval_div,c1CirculationExpr_eval,div_eq_mul_inv]
  rw [he']
  have ha := certPos_sound (e := hopfKineticExpr - Expr.lit (1062/100000)) hK hwin
    (by decide +kernel)
  have hb := certNeg_sound (e := hopfKineticExpr - Expr.lit (1064/100000)) hK hwin
    (by decide +kernel)
  simp only [Expr.eval_sub,Expr.eval,Rat.cast_div,Rat.cast_ofNat] at ha hb
  exact ⟨sub_pos.mp ha,sub_neg.mp hb⟩


/-- On the image of the nilpotent operator the true linearization rotates
with the repeated frequency and the nilpotent part vanishes. -/
theorem c1_hopf_nilpotent_plane_dynamics {A : C1RealMatrix} {s : ℝ} (hs : s ≠ 0)
    (h : A.charpoly = (X^2+C s)^2) (e : C1Phase) :
    let N := c1HopfNilpotent A s
    let v := N *ᵥ e
    let w := A *ᵥ v
    N *ᵥ v = 0 ∧ w = N *ᵥ (A *ᵥ e) ∧ A *ᵥ w = (-s) • v := by
  dsimp only
  let R := c1HopfSquareShift A s
  let N := c1HopfNilpotent A s
  obtain ⟨hn,hc,_,han⟩ := c1_hopf_jordan_split hs h
  have hr : R*R = 0 := c1_hopf_square_shift_sqzero h
  have hRN : R*N = 0 := by
    change R*((-(2*s)⁻¹) • (A*R)) = 0
    have ha : R*A = A*R := by
      simp only [R,c1HopfSquareShift,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
        mul_one,one_mul,mul_assoc]
    rw [mul_smul_comm,←mul_assoc,ha,mul_assoc,hr,mul_zero,smul_zero]
  have hsq : A*A*N = (-s) • N := by
    have he : A*A = R - s • 1 := by simp [R,c1HopfSquareShift]
    rw [he,sub_mul,hRN,smul_mul_assoc,one_mul,zero_sub,neg_smul]
  refine ⟨?_,?_,?_⟩
  · rw [mulVec_mulVec,hn,zero_mulVec]
  · rw [mulVec_mulVec,mulVec_mulVec,hc]
  · simp only [mulVec_mulVec]
    rw [←mul_assoc,hsq,smul_mulVec]

/-- The physical quadratic energy vanishes identically on the critical
rotation plane, not merely along the sampled vector. -/
theorem c1_hopf_physical_quadratic_on_image {k l s : ℝ} (hz : CollisionFree (kite k l))
    (hm : kiteCirculation k l+3 ≠ 0) (hm₀ : kiteCirculation k l ≠ 0) (hs : s ≠ 0)
    (h : Matrix.charpoly (c1PhysicalMatrix k l : C1RealMatrix) = (X^2+C s)^2)
    (e : C1Phase) :
    let m := kiteCirculation k l
    let A := c1PhysicalMatrix k l
    MvPolynomial.eval (c1HopfNilpotent A s *ᵥ e) (c1EnergyHomogeneous m k l 2) = 0 := by
  dsimp only
  let m := kiteCirculation k l
  let A : C1RealMatrix := c1PhysicalMatrix k l
  let N := c1HopfNilpotent A s
  let v := N *ᵥ e
  have hi := c1_hopf_nilpotent_image_isotropic hs h (c1_physical_matrix_skew hz hm hm₀)
    (A *ᵥ e) e
  have hw := (c1_hopf_nilpotent_plane_dynamics hs h e).2.1
  have hv : c1SectionTwoForm m (A *ᵥ v) v = 0 := by
    rw [hw]
    exact hi
  rw [c1_physical_matrix_mulVec hz,c1_section_jacobian_poisson_hessian hm hm₀ hz,
    ContinuousLinearMap.comp_apply,c1_poisson_linear_apply,c1_poisson_contract hm hm₀,
    c1_hessian_quadratic_energy hz] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by norm_num)


/-- The certified physical collision has the positively oriented nonzero
vector used in the quartic average, and the quadratic energy is zero
on its nilpotent image. -/
theorem c1_hopf_physical_oriented_plane :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let m := kiteCirculation k l
      let A : C1RealMatrix := c1PhysicalMatrix k l
      let s := c1ReducedTrace k l / 2
      let N := c1HopfNilpotent A s
      let e := c1Basis 0
      let v := N *ᵥ e
      let w := A *ᵥ v
      0 < s ∧ Matrix.charpoly A = (X^2+C s)^2 ∧ 0 < c1SectionTwoForm m v e ∧
      v ≠ 0 ∧ N *ᵥ v = 0 ∧ w = N *ᵥ (A *ᵥ e) ∧ A *ᵥ w = (-s) • v ∧
      ∀ u : C1Phase, MvPolynomial.eval (N *ᵥ u) (c1EnergyHomogeneous m k l 2) = 0 := by
  obtain ⟨k,l,hk,hlo,hhi,hF,hzero⟩ := c1_hopf_discriminant_zero
  have hb : hopfWindowL.contains l := ⟨hlo.le,hhi.le⟩
  have hl : l ∈ c1L := ⟨(by norm_num [hopfLoQ] :
    (4767/4000 : ℝ) ≤ hopfLoQ).trans hlo.le, hhi.le.trans (by norm_num [hopfHiQ])⟩
  obtain ⟨g,_,hg⟩ := c1_continuous_kite_branch
  have heq : k = g l := (c1_kiteCurve_strictAnti_k hl).injOn hk (hg l hl).1
    (hF.trans (hg l hl).2.symm)
  have hT := ((c1_whole_window_bounds hg).1 l hl).1
  rw [← heq] at hT
  let s := c1ReducedTrace k l/2
  have hs : 0 < s := by dsimp [s]; positivity
  have hD := c1_discriminant_identity k l
  rw [hzero] at hD
  have hTs : c1ReducedTrace k l = s+s := by dsimp [s]; ring
  have hDs : c1ReducedDet k l = s*s := by dsimp [s]; nlinarith only [hD]
  have hc : Matrix.charpoly (c1PhysicalMatrix k l : C1RealMatrix) = (X^2+C s)^2 := by
    rw [c1_physical_charpoly hk hl,hTs,hDs,map_add,map_mul]
    ring
  have hm := c1_hopf_physical_circulation_bracket hk hb hF
  have hm₃ : kiteCirculation k l+3 ≠ 0 := by linarith only [hm.1]
  have hm₀ : kiteCirculation k l ≠ 0 := by linarith only [hm.2]
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  have hkine := (by norm_num : 0 < (1062/100000 : ℝ)).trans (c1_hopf_kinetic_sign hk hb hF).1
  obtain ⟨hn,hw,ha⟩ := c1_hopf_nilpotent_plane_dynamics hs.ne' hc (c1Basis 0)
  refine ⟨k,l,hk,hl,hb,hF,hs,hc,hkine,?_,hn,hw,ha,
    c1_hopf_physical_quadratic_on_image hz hm₃ hm₀ hs.ne' hc⟩
  intro hv
  rw [hv] at hkine
  simp [c1SectionTwoForm] at hkine

end
end KiteDynamics
