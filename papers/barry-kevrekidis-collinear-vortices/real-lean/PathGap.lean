import Spectral

namespace BarryKevrekidis.Spectral
open BigOperators Matrix
noncomputable section
set_option maxHeartbeats 4000000

/-- Weighted incidence matrix of a path with n+1 vertices and n edges. -/
def pathIncidence {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin n) (Fin (n+1)) ℝ :=
  fun i j => Real.sqrt (c i) *
    ((if j=i.succ then (1:ℝ) else 0)-(if j=i.castSucc then 1 else 0))

def pathMatrix {n : ℕ} (c : Fin n → ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  (pathIncidence c)ᵀ * pathIncidence c

theorem pathIncidence_mulVec {n : ℕ} (c : Fin n → ℝ) (v : Fin (n+1) → ℝ) (i : Fin n) :
    (pathIncidence c *ᵥ v) i = Real.sqrt (c i)*(v i.succ-v i.castSucc) := by
  unfold pathIncidence
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply]
  simp_rw [mul_sub,sub_mul,mul_assoc,Finset.sum_sub_distrib,← Finset.mul_sum]
  simp

theorem pathIncidence_constant {n : ℕ} (c : Fin n → ℝ) (a : ℝ) :
    pathIncidence c *ᵥ (fun _ => a) = 0 := by
  ext i
  rw [pathIncidence_mulVec]
  simp

/-- The edge Gram matrix of a weighted path is symmetric with
nonpositive off-diagonal entries. -/
theorem path_edge_gram_offdiag {n : ℕ} (c : Fin n → ℝ) (i j : Fin n) (hij : i ≠ j) :
    (pathIncidence c * (pathIncidence c)ᵀ) i j ≤ 0 := by
  have hs : i.succ ≠ j.succ := fun h => hij (by exact Fin.ext (by have hh := congrArg Fin.val h; simp at hh; omega))
  have hc : i.castSucc ≠ j.castSucc := fun h => hij (by exact Fin.ext (by have hh := congrArg Fin.val h; simpa using hh))
  have h : (pathIncidence c * (pathIncidence c)ᵀ) i j =
      Real.sqrt (c i)*Real.sqrt (c j)*
        ((if i.succ=j.succ then (1:ℝ) else 0)-
         (if i.succ=j.castSucc then 1 else 0)-
         (if i.castSucc=j.succ then 1 else 0)+
         (if i.castSucc=j.castSucc then 1 else 0)) := by
    change (∑ k : Fin (n+1), pathIncidence c i k*pathIncidence c j k) = _
    unfold pathIncidence
    have he (k : Fin (n+1)) :
        Real.sqrt (c i)*((if k=i.succ then (1:ℝ) else 0)-(if k=i.castSucc then 1 else 0))*
          (Real.sqrt (c j)*((if k=j.succ then (1:ℝ) else 0)-(if k=j.castSucc then 1 else 0))) =
        (Real.sqrt (c i)*Real.sqrt (c j))*
          (((if k=i.succ then (1:ℝ) else 0)*(if k=j.succ then 1 else 0))-
           ((if k=i.succ then (1:ℝ) else 0)*(if k=j.castSucc then 1 else 0))-
           ((if k=i.castSucc then (1:ℝ) else 0)*(if k=j.succ then 1 else 0))+
           ((if k=i.castSucc then (1:ℝ) else 0)*(if k=j.castSucc then 1 else 0))) := by ring
    simp_rw [he,← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp [eq_comm]
  rw [h,if_neg hs,if_neg hc]
  apply mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  split <;> split <;> norm_num

theorem sum_squares_pos_of_ne_zero {n : ℕ} (v : Fin n → ℝ) (hv : v ≠ 0) :
    0 < ∑ i, (v i)^2 := by
  have hn : 0 ≤ ∑ i, (v i)^2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  apply lt_of_le_of_ne hn
  intro h
  apply hv
  funext i
  have hi : (v i)^2 ≤ ∑ j, (v j)^2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  rw [← h] at hi
  change v i = 0
  nlinarith [sq_nonneg (v i)]

/-- Transfer a lower bound from a positive eigenvector of the edge Gram
matrix to every nonzero eigenvalue of the weighted path matrix. -/
theorem path_eigenvalue_gap {n : ℕ} (c : Fin n → ℝ) (t v : Fin (n+1) → ℝ)
    (hc : ∀ i, 0 < c i) (ht : StrictMono t) (mu b lam : ℝ)
    (hEigT : pathMatrix c *ᵥ t = fun i => mu*t i+b)
    (hEig : pathMatrix c *ᵥ v = lam • v) (hv : v ≠ 0) (hlam : lam ≠ 0) :
    mu ≤ lam := by
  let A := pathIncidence c
  let B := A*Aᵀ
  let u := A *ᵥ t
  let z := A *ᵥ v
  have hu (i : Fin n) : 0 < u i := by
    change 0 < (pathIncidence c *ᵥ t) i
    rw [pathIncidence_mulVec]
    exact mul_pos (Real.sqrt_pos.2 (hc i))
      (sub_pos.mpr (ht (by change i.val < i.val+1; omega)))
  have hB (i j : Fin n) : B i j = B j i := by
    change (∑ k : Fin (n+1), A i k*A j k) = ∑ k : Fin (n+1), A j k*A i k
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hBu : B *ᵥ u = mu • u := by
    change (A*Aᵀ) *ᵥ (A *ᵥ t) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,← Matrix.mulVec_mulVec]
    change A *ᵥ (pathMatrix c *ᵥ t) = _
    rw [hEigT]
    have he : (fun i => mu*t i+b) = mu • t+(fun _ => b) := by rfl
    rw [he,Matrix.mulVec_add,Matrix.mulVec_smul]
    change mu • u+(pathIncidence c *ᵥ (fun _ => b))=_
    rw [pathIncidence_constant,add_zero]
  have hBz : B *ᵥ z = lam • z := by
    change (A*Aᵀ) *ᵥ (A *ᵥ v) = _
    rw [Matrix.mulVec_mulVec,Matrix.mul_assoc,← Matrix.mulVec_mulVec]
    change A *ᵥ (pathMatrix c *ᵥ v)=_
    rw [hEig,Matrix.mulVec_smul]
  have hz : z ≠ 0 := by
    intro hz
    have he : Aᵀ *ᵥ z = lam • v := by
      change Aᵀ *ᵥ (A *ᵥ v)=_
      rw [Matrix.mulVec_mulVec]
      exact hEig
    rw [hz,Matrix.mulVec_zero] at he
    apply hv
    funext i
    have hi := congrFun he i
    change 0=lam*v i at hi
    exact (mul_eq_zero.mp hi.symm).resolve_left hlam
  have hBu' (i : Fin n) : (∑ j, B i j*u j)=mu*u i := congrFun hBu i
  have hBz' (i : Fin n) : (∑ j, B i j*z j)=lam*z i := congrFun hBz i
  have hbound := ground_state_lower_bound B u z mu hB hu hBu'
    (fun i j hij => path_edge_gram_offdiag c i j hij)
  have he : (∑ i, ∑ j, B i j*z i*z j)=lam*(∑ i, (z i)^2) := by
    calc
      _ = ∑ i, z i*(∑ j, B i j*z j) := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = _ := by
        simp_rw [hBz',Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
  rw [he] at hbound
  exact le_of_mul_le_mul_right hbound (sum_squares_pos_of_ne_zero z hz)

end
end BarryKevrekidis.Spectral
