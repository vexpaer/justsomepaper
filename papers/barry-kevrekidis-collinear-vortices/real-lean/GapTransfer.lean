import Spectral

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

section
variable {n : Type*} [Fintype n] [DecidableEq n]

def matrixQuadratic (K : Matrix n n ℝ) (v : n → ℝ) : ℝ :=
  v ⬝ᵥ (K *ᵥ v)

theorem real_dot_self_nonneg (u : n → ℝ) : 0 ≤ u ⬝ᵥ u := by
  unfold dotProduct
  exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (u i))

theorem real_dot_self_pos (u : n → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ u :=
  lt_of_le_of_ne (real_dot_self_nonneg u) (fun h => hu (dotProduct_self_eq_zero.mp h.symm))

theorem symmetric_bilinear_swap (K : Matrix n n ℝ) (hK : Kᵀ=K) (u v : n → ℝ) :
    u ⬝ᵥ (K *ᵥ v)=v ⬝ᵥ (K *ᵥ u) := by
  calc
    _ = u ⬝ᵥ (Kᵀ *ᵥ v) := by rw [hK]
    _ = _ := Matrix.dotProduct_transpose_mulVec K u v

/-- Removing a multiple of an eigenvector orthogonal to v changes the
quadratic form only by its own signed eigenvalue contribution. -/
theorem quadratic_shift_eigenmode (K : Matrix n n ℝ) (hK : Kᵀ=K)
    (u v : n → ℝ) (lam a : ℝ)
    (hEig : K *ᵥ u=lam • u) (horth : v ⬝ᵥ u=0) :
    matrixQuadratic K (v-a • u)=matrixQuadratic K v+
      a^2*lam*(u ⬝ᵥ u) := by
  have hcross : u ⬝ᵥ (K *ᵥ v)=0 := by
    rw [symmetric_bilinear_swap K hK,hEig,dotProduct_smul,horth]
    simp
  unfold matrixQuadratic
  rw [Matrix.mulVec_sub,Matrix.mulVec_smul,hEig,sub_dotProduct,dotProduct_sub,
    dotProduct_sub,dotProduct_smul,dotProduct_smul,horth,hcross,
    smul_dotProduct,smul_dotProduct,dotProduct_smul,dotProduct_smul]
  simp [smul_eq_mul]
  <;> ring

/-- Hyperplane transfer for a symmetric shifted Hessian.
This avoids a separate min-max or interlacing argument in both parity
compressions. The known mode may have a zero or negative eigenvalue. -/
theorem gap_transfer_hyperplane (K : Matrix n n ℝ) (hK : Kᵀ=K)
    (u w : n → ℝ) (lam : ℝ) (hlam : lam ≤ 0)
    (hEig : K *ᵥ u=lam • u) (hwu : w ⬝ᵥ u ≠ 0)
    (hgap : ∀ z : n → ℝ, w ⬝ᵥ z=0 → z ≠ 0 → 0 < matrixQuadratic K z)
    (v : n → ℝ) (hv : v ≠ 0) (horth : v ⬝ᵥ u=0) :
    0 < matrixQuadratic K v := by
  let a : ℝ := (w ⬝ᵥ v)/(w ⬝ᵥ u)
  let z := v-a • u
  have hzero : w ⬝ᵥ z=0 := by
    unfold z
    rw [dotProduct_sub,dotProduct_smul]
    change (w ⬝ᵥ v)-a*(w ⬝ᵥ u)=0
    unfold a
    field_simp [hwu]
    <;> ring
  have hu : u ≠ 0 := by
    intro hu
    apply hwu
    rw [hu,dotProduct_zero]
  have hzne : z ≠ 0 := by
    intro hz
    have hEq : v=a • u := sub_eq_zero.mp hz
    rw [hEq,smul_dotProduct] at horth
    change a*(u ⬝ᵥ u)=0 at horth
    have ha : a=0 := (mul_eq_zero.mp horth).resolve_right (real_dot_self_pos u hu).ne'
    apply hv
    rw [hEq,ha,zero_smul]
  have hp := hgap z hzero hzne
  have he := quadratic_shift_eigenmode K hK u v lam a hEig horth
  change 0 < matrixQuadratic K (v-a • u) at hp
  rw [he] at hp
  have hn : a^2*lam*(u ⬝ᵥ u) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) hlam) (real_dot_self_nonneg u)
  linarith only [hp,hn]

end
end
end BarryKevrekidis.Spectral
