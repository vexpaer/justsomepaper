import ActualPath
import GapTransfer

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 6000000

/-- Every zero-sum vertex vector is a divergence of an edge vector.
The explicit inverse uses prefix sums and positive path conductances. -/
theorem path_incidence_transpose_surj_zero_sum {n : ℕ}
    (c : Fin n → ℝ) (hc : ∀ i, 0 < c i)
    (v : Fin (n+1) → ℝ) (hv : ∑ i, v i=0) :
    ∃ z : Fin n → ℝ, (pathIncidence c)ᵀ *ᵥ z=v := by
  let f : ℕ → ℝ := fun k => if h : k<n+1 then v ⟨k,h⟩ else 0
  let F : ℕ → ℝ := fun k => -(∑ j ∈ Finset.range k, f j)
  let z : Fin n → ℝ := fun i => F (i.val+1)/Real.sqrt (c i)
  have h0 : F 0=0 := by simp [F]
  have hn : F (n+1)=0 := by
    unfold F
    rw [← Fin.sum_univ_eq_sum_range f]
    have he : (∑ i : Fin (n+1), f i.val)=∑ i, v i := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [f,dif_pos i.isLt]
    rw [he,hv,neg_zero]
  refine ⟨z,?_⟩
  funext j
  change (∑ i : Fin n, pathIncidence c i j*z i)=v j
  have he (i : Fin n) : pathIncidence c i j*z i=
      F (i.val+1)*((if j=i.succ then (1:ℝ) else 0)-(if j=i.castSucc then 1 else 0)) := by
    unfold pathIncidence z
    field_simp [(Real.sqrt_pos.2 (hc i)).ne'] <;> ring
  simp_rw [he]
  rw [path_prefix_divergence F h0 hn j]
  unfold F
  rw [Finset.sum_range_succ]
  have hf : f j.val=v j := by simp only [f,dif_pos j.isLt]
  rw [hf]
  ring

/-- The genuine edge Gram matrix has quadratic gap two, using the
strictly increasing squared-radius equilibrium mode. -/
theorem path_edge_gram_quadratic_gap {n : ℕ} (c : Fin n → ℝ)
    (t : Fin (n+1) → ℝ) (hc : ∀ i, 0 < c i) (ht : StrictMono t)
    (hT : pathMatrix c *ᵥ t=fun j => 2*t j-1) (z : Fin n → ℝ) :
    2*(z ⬝ᵥ z) ≤ z ⬝ᵥ ((pathIncidence c*(pathIncidence c)ᵀ) *ᵥ z) := by
  let A := pathIncidence c
  let B := A*Aᵀ
  let u := A *ᵥ t
  have hu (i : Fin n) : 0 < u i := by
    change 0 < (pathIncidence c *ᵥ t) i
    rw [pathIncidence_mulVec]
    exact mul_pos (Real.sqrt_pos.2 (hc i))
      (sub_pos.mpr (ht (by change i.val < i.val+1; omega)))
  have hB (i j : Fin n) : B i j=B j i := by
    change (∑ k : Fin (n+1), A i k*A j k)=∑ k : Fin (n+1), A j k*A i k
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hBu : B *ᵥ u=(2:ℝ) • u := by
    change (A*Aᵀ) *ᵥ (A *ᵥ t)=_
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,← Matrix.mulVec_mulVec]
    change A *ᵥ (pathMatrix c *ᵥ t)=_
    rw [hT]
    have he : (fun i => 2*t i-1)=(2:ℝ) • t+(fun _ => -1) := by
      funext i
      change 2*t i-1=2*t i+ -1
      ring
    rw [he,Matrix.mulVec_add,Matrix.mulVec_smul]
    change (2:ℝ) • u+(pathIncidence c *ᵥ (fun _ => -1))=_
    rw [pathIncidence_constant,add_zero]
  have hBu' (i : Fin n) : (∑ j, B i j*u j)=2*u i := congrFun hBu i
  have h := ground_state_lower_bound B u z 2 hB hu hBu'
    (fun i j hij => path_edge_gram_offdiag c i j hij)
  change 2*(z ⬝ᵥ z) ≤ z ⬝ᵥ (B *ᵥ z)
  unfold dotProduct
  change 2*(∑ i, z i*z i) ≤ ∑ i, z i*(∑ j, B i j*z j)
  simp only [← pow_two]
  calc
    _ ≤ ∑ i, ∑ j, B i j*z i*z j := h
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Direct quadratic Poincare bound on the zero-sum vertex subspace.
This proof avoids counting the zero eigenvalue or choosing an eigenbasis. -/
theorem path_quadratic_gap_of_mode {n : ℕ} (c : Fin n → ℝ)
    (t : Fin (n+1) → ℝ) (hc : ∀ i, 0 < c i) (ht : StrictMono t)
    (hT : pathMatrix c *ᵥ t=fun j => 2*t j-1)
    (v : Fin (n+1) → ℝ) (hv : ∑ i, v i=0) :
    2*(v ⬝ᵥ v) ≤ v ⬝ᵥ (pathMatrix c *ᵥ v) := by
  obtain ⟨z,hz⟩ := path_incidence_transpose_surj_zero_sum c hc v hv
  let A := pathIncidence c
  let q := A *ᵥ v
  have hq : (A*Aᵀ) *ᵥ z=q := by
    rw [← Matrix.mulVec_mulVec]
    change A *ᵥ ((pathIncidence c)ᵀ *ᵥ z)=_
    rw [hz]
  have hnorm : v ⬝ᵥ v=z ⬝ᵥ q := by
    calc
      _ = v ⬝ᵥ (Aᵀ *ᵥ z) := by rw [show Aᵀ *ᵥ z=v from hz]
      _ = _ := Matrix.dotProduct_transpose_mulVec A v z
  have henergy : v ⬝ᵥ (pathMatrix c *ᵥ v)=q ⬝ᵥ q := by
    change v ⬝ᵥ ((Aᵀ*A) *ᵥ v)=_
    rw [← Matrix.mulVec_mulVec]
    exact Matrix.dotProduct_transpose_mulVec A v q
  have hb := path_edge_gram_quadratic_gap c t hc ht hT z
  change 2*(z ⬝ᵥ z) ≤ z ⬝ᵥ ((A*Aᵀ) *ᵥ z) at hb
  rw [hq] at hb
  have hs := real_dot_self_nonneg (q-(2:ℝ) • z)
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul] at hs
  rw [dotProduct_comm q z] at hs
  rw [hnorm,henergy]
  linarith only [hb,hs]

theorem actual_path_quadratic_gap {n : ℕ} (x : Fin ((n+1)+(n+1)) → ℝ)
    (hx : RealModel.Equilibrium x) (v : Fin (n+1) → ℝ) (hv : ∑ i, v i=0) :
    2*(v ⬝ᵥ v) ≤ v ⬝ᵥ (pathMatrix (actualPathWeights x) *ᵥ v) :=
  path_quadratic_gap_of_mode (actualPathWeights x) (actualPathPosition x)
    (actual_path_weights_pos x hx) (actual_squared_radius_strict x hx)
    (actual_path_mode x hx) v hv

theorem path_quadratic_edges {n : ℕ} (c : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i) (v : Fin (n+1) → ℝ) :
    v ⬝ᵥ (pathMatrix c *ᵥ v)=∑ i : Fin n, c i*(v i.succ-v i.castSucc)^2 := by
  unfold pathMatrix
  rw [← Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec]
  unfold dotProduct
  simp_rw [pathIncidence_mulVec]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (Real.sqrt (c i))^2*(v i.succ-v i.castSucc)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (hc i)]

end
end BarryKevrekidis.Spectral
