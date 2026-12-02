import OddGraphGap
import ParityEnergy
import EvenGraphGap
import FinalInertia

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 8000000

/-- A spectral gap on a linear hyperplane of a reflection subspace
transfers to the orthogonal complement of a nonpositive eigenmode in
that same subspace. -/
theorem gap_transfer_within_predicate {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (hK : Kᵀ=K) (u : n → ℝ)
    (lam : ℝ) (hlam : lam≤0) (hEig : K *ᵥ u=lam • u)
    (f : (n → ℝ) →ₗ[ℝ] ℝ) (hf : f u≠0)
    (P : (n → ℝ) → Prop)
    (hclosed : ∀ (z : n → ℝ) (a : ℝ), P z → P (z-a • u))
    (hgap : ∀ z, P z → f z=0 → z≠0 → 0 < matrixQuadratic K z)
    (v : n → ℝ) (hv : v≠0) (hvP : P v) (horth : v ⬝ᵥ u=0) :
    0 < matrixQuadratic K v := by
  let a := f v/f u
  let z := v-a • u
  have hz : f z=0 := by
    unfold z
    rw [map_sub,map_smul]
    change f v-a*f u=0
    unfold a
    field_simp [hf] <;> ring
  have hu : u≠0 := by
    intro he
    apply hf
    rw [he,map_zero]
  have hzne : z≠0 := by
    intro h
    have hvu : v=a • u := sub_eq_zero.mp h
    rw [hvu,smul_dotProduct] at horth
    change a*(u ⬝ᵥ u)=0 at horth
    have ha := (mul_eq_zero.mp horth).resolve_right (real_dot_self_pos u hu).ne'
    apply hv
    rw [hvu,ha,zero_smul]
  have hp := hgap z (hclosed v a hvP) hz hzne
  have he := quadratic_shift_eigenmode K hK u v lam a hEig horth
  change 0 < matrixQuadratic K (v-a • u) at hp
  rw [he] at hp
  have hn : a^2*lam*(u ⬝ᵥ u)≤0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hlam) (real_dot_self_nonneg u)
  linarith only [hp,hn]

def upperSumLinear (m : ℕ) : (Fin (m+m) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin m, v (upperIndex i)
  map_add' v w := by simp [Finset.sum_add_distrib]
  map_smul' a v := by simp [Finset.mul_sum,smul_eq_mul]

def centerLinear (m : ℕ) : (Fin (m+1+m) → ℝ) →ₗ[ℝ] ℝ where
  toFun v := v (oddCenter m)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shiftedHessian_quadratic {n : ℕ} (x v : Fin n → ℝ) :
    matrixQuadratic (physicalHessian x-1) v=physicalQuadratic x v-v ⬝ᵥ v := by
  unfold matrixQuadratic
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,physicalHessian_quadratic]

theorem even_parity_norm_equal {m : ℕ} (v w : Fin (m+m) → ℝ)
    (hv : ∀ i, v i.rev= -v i) (hw : ∀ i, w i.rev=w i)
    (hu : ∀ i : Fin m, w (upperIndex i)=v (upperIndex i)) :
    v ⬝ᵥ v=w ⬝ᵥ w := by
  unfold dotProduct
  rw [even_reflected_sum (fun i => v i*v i) (fun i => by rw [hv]; ring),
    even_reflected_sum (fun i => w i*w i) (fun i => by rw [hw])]
  simp_rw [hu]

theorem odd_parity_norm_equal {m : ℕ} (v w : Fin (m+1+m) → ℝ)
    (hv : ∀ i, v i.rev= -v i) (hw : ∀ i, w i.rev=w i)
    (hc : w (oddCenter m)=0)
    (hu : ∀ i : Fin m, w (oddUpperIndex i)=v (oddUpperIndex i)) :
    v ⬝ᵥ v=w ⬝ᵥ w := by
  have hvc : v (oddCenter m)=0 := by
    have h := hv (oddCenter m)
    rw [oddCenter_rev] at h
    linarith
  unfold dotProduct
  rw [odd_reflected_sum (fun i => v i*v i) (fun i => by rw [hv]; ring),
    odd_reflected_sum (fun i => w i*w i) (fun i => by rw [hw]),hvc,hc]
  simp_rw [hu]

theorem signed_cauchy_gram_nonneg' {m : ℕ} (r v s : Fin m → ℝ)
    (hr : ∀ i, 0<r i) :
    0≤∑ i, ∑ j, s i*s j*v i*v j/(r i+r j)^2 := by
  have h := cauchy_gram_nonneg r (fun i => s i*v i) hr
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The odd reflection subspace of an even equilibrium has a strict gap
above one after removing its exact scale mode. -/
theorem actual_even_odd_reflection_gap {n : ℕ}
    (x v : Fin ((n+1)+(n+1)) → ℝ) (hx : RealModel.Equilibrium x)
    (hv : ∀ i, v i.rev= -v i) (hne : v≠0) (horth : x ⬝ᵥ v=0) :
    v ⬝ᵥ v<v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  let m := n+1
  let K := physicalHessian x-1
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+m)) hx
  have hxodd (i : Fin (m+m)) : x i.rev= -x i := by simpa using hs i.rev
  have hK : Kᵀ=K := by
    unfold K
    rw [Matrix.transpose_sub,Matrix.transpose_one,physicalHessian_symmetric]
  have hEig : K *ᵥ x=(0:ℝ) • x := by
    unfold K
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,physicalHessian_equilibrium_mode x hx,sub_self,zero_smul]
  have hf : upperSumLinear m x≠0 := by
    change (∑ i : Fin m, x (upperIndex i))≠0
    exact (Finset.sum_pos (fun i _ => radiusAt_pos x hx.1 hs i) Finset.univ_nonempty).ne'
  have hclosed (z : Fin (m+m) → ℝ) (a : ℝ) (hz : ∀ i, z i.rev= -z i) :
      ∀ i, (z-a • x) i.rev= -(z-a • x) i := by
    intro i
    change z i.rev-a*x i.rev= -(z i-a*x i)
    rw [hz,hxodd]
    ring
  have hgap (z : Fin (m+m) → ℝ) (hz : ∀ i, z i.rev= -z i)
      (hzero : upperSumLinear m z=0) (hzne : z≠0) : 0 < matrixQuadratic K z := by
    let w := evenHalfLift 1 (fun i : Fin m => z (upperIndex i))
    have hw (i : Fin (m+m)) : w i.rev=w i := by
      simpa [w] using evenHalfLift_parity (1:ℝ) (by norm_num)
        (fun i : Fin m => z (upperIndex i)) i
    have hsame (i : Fin m) : w (upperIndex i)=z (upperIndex i) := by simp [w]
    have hnorm := even_parity_norm_equal z w hz hw hsame
    have hwne : w≠0 := by
      intro h
      have hp := real_dot_self_pos z hzne
      rw [hnorm,h,dotProduct_zero] at hp
      exact (lt_irrefl (0:ℝ)) hp
    have hwzero : ∑ i, w i=0 := by
      rw [even_reflected_sum w hw]
      simp_rw [hsame]
      change 2*upperSumLinear m z=0
      rw [hzero,mul_zero]
    have hW := actual_even_reflection_gap x w hx hw hwne hwzero
    rw [physicalHessian_quadratic] at hW
    have hd := even_parity_energy_difference x z w hs hz hw hsame
    have hg := signed_cauchy_gram_nonneg' (radiusAt x)
      (fun i => z (upperIndex i)) (fun i => (-1:ℝ)^i.val)
      (radiusAt_pos x hx.1 hs)
    change 0 < matrixQuadratic (physicalHessian x-1) z
    rw [shiftedHessian_quadratic]
    linarith only [hnorm,hW,hd,hg]
  have h := gap_transfer_within_predicate K hK x 0 (by norm_num) hEig
    (upperSumLinear m) hf (fun z => ∀ i, z i.rev= -z i) hclosed hgap v hne hv
    (by rwa [dotProduct_comm])
  change 0 < matrixQuadratic (physicalHessian x-1) v at h
  rw [shiftedHessian_quadratic] at h
  rw [physicalHessian_quadratic]
  linarith only [h]

/-- Strict odd-N even-reflection gap after removing the translation
mode, by the zero-center Cauchy compression and hyperplane transfer. -/
theorem actual_odd_even_reflection_gap {m : ℕ} (x v : Fin (m+1+m) → ℝ)
    (hx : RealModel.Equilibrium x) (hv : ∀ i, v i.rev=v i)
    (hne : v≠0) (hzero : ∑ i, v i=0) :
    v ⬝ᵥ v<v ⬝ᵥ (physicalHessian x *ᵥ v) := by
  let K := physicalHessian x-1
  let u : Fin (m+1+m) → ℝ := fun _ => 1
  have hs := RealModel.symmetric_of_antimonotone
    (RealModel.force_antimonotone (m+1+m)) hx
  have hK : Kᵀ=K := by
    unfold K
    rw [Matrix.transpose_sub,Matrix.transpose_one,physicalHessian_symmetric]
  have hEig : K *ᵥ u=(-1:ℝ) • u := by
    unfold K u
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,physicalHessian_constant,zero_sub]
    simp
  have hf : centerLinear m u≠0 := by change (1:ℝ)≠0; norm_num
  have hclosed (z : Fin (m+1+m) → ℝ) (a : ℝ) (hz : ∀ i, z i.rev=z i) :
      ∀ i, (z-a • u) i.rev=(z-a • u) i := by
    intro i
    change z i.rev-a*1=z i-a*1
    rw [hz]
  have hgap (z : Fin (m+1+m) → ℝ) (hz : ∀ i, z i.rev=z i)
      (hzc : centerLinear m z=0) (hzne : z≠0) : 0 < matrixQuadratic K z := by
    have hzc' : z (oddCenter m)=0 := hzc
    let w := oddHalfLift (-1) 0 (fun i : Fin m => z (oddUpperIndex i))
    have hw (i : Fin (m+1+m)) : w i.rev= -w i := by
      simpa [w] using oddHalfLift_parity (-1:ℝ) 0 (by norm_num) (by norm_num)
        (fun i : Fin m => z (oddUpperIndex i)) i
    have hsame (i : Fin m) : z (oddUpperIndex i)=w (oddUpperIndex i) := by simp [w]
    have hnorm := odd_parity_norm_equal w z hw hz hzc' hsame
    have hwne : w≠0 := by
      intro h
      have hp := real_dot_self_pos z hzne
      rw [← hnorm,h,dotProduct_zero] at hp
      exact (lt_irrefl (0:ℝ)) hp
    have hUpper : (fun i : Fin m => w (oddUpperIndex i))≠0 := by
      intro h
      have hp := real_dot_self_pos w hwne
      rw [odd_reflection_norm w hw] at hp
      have he (i : Fin m) : w (oddUpperIndex i)=0 := congrFun h i
      simp_rw [he,zero_pow (by norm_num : (2:ℕ)≠0),Finset.sum_const_zero,mul_zero] at hp
      exact (lt_irrefl (0:ℝ)) hp
    have hGraph := odd_graph_reflection_bound x w hx hw
    have hH := odd_graph_hessian_comparison x w hx.1
    rw [physicalHessian_quadratic] at hH
    have hd := odd_parity_energy_difference x w z hs hw hz hzc' hsame
    have hg := signed_cauchy_gram_pos (oddRadius x)
      (fun i => w (oddUpperIndex i)) (fun i => (-1:ℝ)^i.val)
      (oddRadius_pos x hx.1 hs) (oddRadius_strict x hx.1).injective hUpper
      (fun i => pow_ne_zero _ (by norm_num))
    change 0 < matrixQuadratic (physicalHessian x-1) z
    rw [shiftedHessian_quadratic]
    linarith only [hnorm,hGraph,hH,hd,hg]
  have ho : v ⬝ᵥ u=0 := by simpa [u,dotProduct] using hzero
  have h := gap_transfer_within_predicate K hK u (-1) (by norm_num) hEig
    (centerLinear m) hf (fun z => ∀ i, z i.rev=z i) hclosed hgap v hne hv ho
  change 0 < matrixQuadratic (physicalHessian x-1) v at h
  rw [shiftedHessian_quadratic] at h
  rw [physicalHessian_quadratic]
  linarith only [h]

end
end BarryKevrekidis.Spectral
