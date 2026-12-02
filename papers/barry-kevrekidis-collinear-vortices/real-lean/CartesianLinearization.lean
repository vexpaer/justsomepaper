import PhysicalSpectrum

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 6000000

/-- Normalized Cartesian vortex equations (b=2, Omega=1).
The self term is identically zero under the field convention for division. -/
def cartesianPairX (s a b : ℝ) : ℝ := -s*b/(a^2+b^2)
def cartesianPairY (s a b : ℝ) : ℝ := s*a/(a^2+b^2)

def cartesianX {N : ℕ} (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  -(-1:ℝ)^i.val*y i +
    ∑ j, cartesianPairX ((-1:ℝ)^j.val) (x i-x j) (y i-y j)

def cartesianY {N : ℕ} (x y : Fin N → ℝ) (i : Fin N) : ℝ :=
  (-1:ℝ)^i.val*x i +
    ∑ j, cartesianPairY ((-1:ℝ)^j.val) (x i-x j) (y i-y j)

/-- A line through a collision-free collinear pair has the required
horizontal and vertical derivatives with the original Cartesian signs. -/
theorem cartesian_pair_line_deriv (s a u v : ℝ) (ha : a≠0) :
    HasDerivAt (fun t : ℝ => cartesianPairX s (a+t*u) (t*v)) (-s*v/a^2) 0 ∧
    HasDerivAt (fun t : ℝ => cartesianPairY s (a+t*u) (t*v)) (-s*u/a^2) 0 := by
  have hA : HasDerivAt (fun t : ℝ => a+t*u) u 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const u).const_add a
  have hB : HasDerivAt (fun t : ℝ => t*v) v 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).mul_const v
  have hD := (hA.pow 2).add (hB.pow 2)
  have hne : (fun t : ℝ => (a+t*u)^2+(t*v)^2) 0 ≠ 0 := by
    simp [ha]
  constructor
  · have h := (hB.const_mul (-s)).div hD hne
    convert h using 1
    · funext t
      rfl
    · simp only [zero_mul,add_zero,zero_pow (by norm_num : (2:ℕ)≠0),pow_one,mul_zero,sub_zero]
      field_simp [ha] <;> ring
  · have h := (hA.const_mul s).div hD hne
    convert h using 1
    · funext t
      rfl
    · simp only [zero_mul,add_zero,zero_pow (by norm_num : (2:ℕ)≠0),pow_one,mul_zero]
      field_simp [ha] <;> ring

theorem cartesian_pair_coordinate_deriv {N : ℕ} (x u v : Fin N → ℝ)
    (hx : StrictMono x) (i j : Fin N) :
    HasDerivAt (fun t : ℝ => cartesianPairX ((-1:ℝ)^j.val)
      (RealModel.line x u t i-RealModel.line x u t j) (t*v i-t*v j))
      ((-1:ℝ)^j.val*(v j-v i)/(x j-x i)^2) 0 ∧
    HasDerivAt (fun t : ℝ => cartesianPairY ((-1:ℝ)^j.val)
      (RealModel.line x u t i-RealModel.line x u t j) (t*v i-t*v j))
      ((-1:ℝ)^j.val*(u j-u i)/(x j-x i)^2) 0 := by
  by_cases hij : i=j
  · subst j
    simp [cartesianPairX,cartesianPairY,hasDerivAt_const]
  · have ha : x i-x j≠0 := sub_ne_zero.mpr (fun he => hij (hx.injective he))
    have h := cartesian_pair_line_deriv ((-1:ℝ)^j.val) (x i-x j) (u i-u j) (v i-v j) ha
    have he (t : ℝ) : RealModel.line x u t i-RealModel.line x u t j =
        (x i-x j)+t*(u i-u j) := by unfold RealModel.line; ring
    have hf (t : ℝ) : t*v i-t*v j=t*(v i-v j) := by ring
    simp_rw [he,hf]
    rw [show (x j-x i)^2=(x i-x j)^2 by ring]
    constructor
    · convert h.1 using 1 <;> ring
    · convert h.2 using 1 <;> ring

theorem physical_charge_hessian_action {N : ℕ} (x v : Fin N → ℝ) (i : Fin N) :
    (-1:ℝ)^i.val * (physicalHessian x *ᵥ v) i =
      ∑ j, (-1:ℝ)^j.val*(v j-v i)/(x j-x i)^2 := by
  rw [physicalHessian_action]
  unfold hessianAction
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hs : (-1:ℝ)^i.val*(-1:ℝ)^i.val=1 := by
    rcases neg_one_pow_eq_or ℝ i.val with h | h <;> rw [h] <;> norm_num
  rw [pow_add]
  calc
    _ = ((-1:ℝ)^i.val*(-1:ℝ)^i.val)*((-1:ℝ)^j.val*(v j-v i)/(x j-x i)^2) := by ring
    _ = _ := by rw [hs,one_mul]

/-- Coordinatewise derivatives of the true Cartesian equations along
every real perturbation (u,v) at a collinear configuration. -/
theorem cartesian_line_derivative {N : ℕ} (x u v : Fin N → ℝ)
    (hx : StrictMono x) (i : Fin N) :
    HasDerivAt (fun t : ℝ => cartesianX (RealModel.line x u t) (fun j => t*v j) i)
      ((vortexBlockB (physicalHessian x) (physicalChargeMatrix N) *ᵥ v) i) 0 ∧
    HasDerivAt (fun t : ℝ => cartesianY (RealModel.line x u t) (fun j => t*v j) i)
      ((vortexBlockC (physicalHessian x) (physicalChargeMatrix N) *ᵥ u) i) 0 := by
  have hb : (vortexBlockB (physicalHessian x) (physicalChargeMatrix N) *ᵥ v) i =
      -(-1:ℝ)^i.val*v i + ∑ j, (-1:ℝ)^j.val*(v j-v i)/(x j-x i)^2 := by
    unfold vortexBlockB physicalChargeMatrix
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.sub_mulVec,Matrix.one_mulVec]
    change (-1:ℝ)^i.val*((physicalHessian x *ᵥ v) i-v i)=_
    rw [mul_sub,physical_charge_hessian_action]
    ring
  have hc : (vortexBlockC (physicalHessian x) (physicalChargeMatrix N) *ᵥ u) i =
      (-1:ℝ)^i.val*u i + ∑ j, (-1:ℝ)^j.val*(u j-u i)/(x j-x i)^2 := by
    unfold vortexBlockC physicalChargeMatrix
    rw [← Matrix.mulVec_mulVec,Matrix.mulVec_diagonal,Matrix.add_mulVec,Matrix.one_mulVec]
    change (-1:ℝ)^i.val*(u i+(physicalHessian x *ᵥ u) i)=_
    rw [mul_add,physical_charge_hessian_action]
  have hX := HasDerivAt.fun_sum (s := Finset.univ)
    (fun j _ => (cartesian_pair_coordinate_deriv x u v hx i j).1)
  have hY := HasDerivAt.fun_sum (s := Finset.univ)
    (fun j _ => (cartesian_pair_coordinate_deriv x u v hx i j).2)
  have htrapX : HasDerivAt (fun t : ℝ => -(-1:ℝ)^i.val*(t*v i)) (-(-1:ℝ)^i.val*v i) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_mul (-(-1:ℝ)^i.val)
  have htrapY : HasDerivAt (fun t : ℝ => (-1:ℝ)^i.val*RealModel.line x u t i)
      ((-1:ℝ)^i.val*u i) 0 := by
    have h : HasDerivAt (fun t : ℝ => RealModel.line x u t i) (u i) 0 := by
      simpa [RealModel.line] using ((hasDerivAt_id (0:ℝ)).mul_const (u i)).const_add (x i)
    exact h.const_mul _
  constructor
  · rw [hb]
    exact htrapX.add hX
  · rw [hc]
    exact htrapY.add hY

end
end BarryKevrekidis.Spectral
