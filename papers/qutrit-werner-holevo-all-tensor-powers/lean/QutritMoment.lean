import QutritCore

open scoped BigOperators
namespace QutritWernerHolevo

set_option maxRecDepth 4096
set_option maxHeartbeats 0

abbrev MomVec := Fin 8 → ℝ
abbrev MomTensor := Fin 8 → Fin 8 → Fin 8 → ℝ
abbrev MomMatrix := Fin 8 → Fin 8 → ℝ

noncomputable def momTri (L : MomTensor) (x y z : MomVec) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, L i j k*x i*y j*z k

noncomputable def momPair (F : MomMatrix) (x y : MomVec) : ℝ :=
  ∑ i : Fin 8, ∑ j : Fin 8, F i j*x i*y j

theorem momTri_swap12 (L : MomTensor) (x y z : MomVec)
    (h : ∀ i j k, L i j k=L j i k) :
    momTri L x y z=momTri L y x z := by
  unfold momTri
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [h j i k]
  ring

theorem momTri_swap23 (L : MomTensor) (x y z : MomVec)
    (h : ∀ i j k, L i j k=L i k j) :
    momTri L x y z=momTri L x z y := by
  unfold momTri
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [h i k j]
  ring

theorem momTri_add1 (L : MomTensor) (x x' y z : MomVec) :
    momTri L (x+x') y z=momTri L x y z+momTri L x' y z := by
  simp [momTri,add_mul,mul_add,Finset.sum_add_distrib]

theorem momTri_add2 (L : MomTensor) (x y y' z : MomVec) :
    momTri L x (y+y') z=momTri L x y z+momTri L x y' z := by
  simp [momTri,add_mul,mul_add,Finset.sum_add_distrib]

theorem momTri_add3 (L : MomTensor) (x y z z' : MomVec) :
    momTri L x y (z+z')=momTri L x y z+momTri L x y z' := by
  simp [momTri,add_mul,mul_add,Finset.sum_add_distrib]

theorem momTri_add_tensor (L M : MomTensor) (x y z : MomVec) :
    momTri (fun i j k => L i j k+M i j k) x y z =
      momTri L x y z+momTri M x y z := by
  simp [momTri,add_mul,Finset.sum_add_distrib]

/-- Weighted Cauchy--Schwarz for the signed cubic, using genuine finite
tensor coordinates. The marginals are derived from the supplied sums. -/
theorem momTri_weighted_cs (L : MomTensor) (z : MomVec)
    (hL : ∀ i j k, 0 ≤ L i j k) :
    (momTri L z z z)^2 ≤
      (∑ i : Fin 8, ∑ j : Fin 8,
        (∑ k : Fin 8, L i j k)*z i^2*z j^2) *
      (∑ k : Fin 8, (∑ i : Fin 8, ∑ j : Fin 8, L i j k)*z k^2) := by
  let f : Fin 8 × Fin 8 × Fin 8 → ℝ := fun p =>
    L p.1 p.2.1 p.2.2*z p.1^2*z p.2.1^2
  let g : Fin 8 × Fin 8 × Fin 8 → ℝ := fun p =>
    L p.1 p.2.1 p.2.2*z p.2.2^2
  let r : Fin 8 × Fin 8 × Fin 8 → ℝ := fun p =>
    L p.1 p.2.1 p.2.2*z p.1*z p.2.1*z p.2.2
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r:=r) (f:=f) (g:=g)
    (fun p _ => mul_nonneg (mul_nonneg (hL _ _ _) (sq_nonneg _)) (sq_nonneg _))
    (fun p _ => mul_nonneg (hL _ _ _) (sq_nonneg _))
    (fun p _ => by dsimp [r,f,g]; ring_nf; exact le_rfl)
  simp only [Fintype.sum_prod_type,r,f,g] at h
  have hf : (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8,
      L i j k*z i^2*z j^2) =
      ∑ i : Fin 8, ∑ j : Fin 8, (∑ k : Fin 8, L i j k)*z i^2*z j^2 := by
    simp only [Finset.sum_mul]
  have hg : (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, L i j k*z k^2) =
      ∑ k : Fin 8, (∑ i : Fin 8, ∑ j : Fin 8, L i j k)*z k^2 := by
    calc
      _ = ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8, L i j k*z k^2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
      _ = ∑ k : Fin 8, ∑ i : Fin 8, ∑ j : Fin 8, L i j k*z k^2 := by
        rw [Finset.sum_comm]
      _ = _ := by simp only [Finset.sum_mul]
  rw [hf,hg] at h
  exact h

theorem momPair_affine (F : MomMatrix) (z : MomVec) (a b : ℝ) :
    (∑ i : Fin 8, ∑ j : Fin 8, (a+b*F i j)*z i*z j) =
      a*(∑ i : Fin 8, z i)^2+b*momPair F z z := by
  unfold momPair
  rw [pow_two]
  simp only [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Scalar Cauchy--Schwarz combination used in the sharp third moment. -/
theorem moment_sqrt_combination (b : ℝ) (hb : 0 ≤ b) (hb2 : b ≤ 1/2) :
    Real.sqrt (1/320-b/160)+Real.sqrt (b/96) ≤ 1/Real.sqrt 120 := by
  let x := Real.sqrt (1/320-b/160)
  let y := Real.sqrt (b/96)
  have hx : x^2=1/320-b/160 := Real.sq_sqrt (by linarith)
  have hy : y^2=b/96 := Real.sq_sqrt (by positivity)
  have h : (x+y)^2 ≤ 1/120 := by
    nlinarith only [hx,hy,sq_nonneg (5*x-3*y)]
  have hz : (1/Real.sqrt 120)^2=1/120 := by
    rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 120)]
    norm_num
  have hpos : 0 ≤ 1/Real.sqrt 120 := by positivity
  change x+y ≤ _
  nlinarith [Real.sqrt_nonneg (1/320-b/160),Real.sqrt_nonneg (b/96)]

/-- Unit-length signed cubic bound from the two marginal tables in the
paper. Both positive weight tensors are actual functions of three indices. -/
theorem signed_cubic_from_marginals
    (D F : MomTensor) (P : MomMatrix) (z : MomVec)
    (hD : ∀ i j k, 0 ≤ D i j k) (hF : ∀ i j k, 0 ≤ F i j k)
    (hDp : ∀ i j, ∑ k : Fin 8, D i j k=1/40-P i j/20)
    (hFp : ∀ i j, ∑ k : Fin 8, F i j k=P i j/12)
    (hDm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, D i j k=1/8)
    (hFm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, F i j k=1/8)
    (hz : ∑ i : Fin 8, z i^2=1) :
    momTri (fun i j k => D i j k+F i j k) z z z ≤ 1/Real.sqrt 120 := by
  let u : MomVec := fun i => z i^2
  let b := momPair P u u
  have hu : ∑ i : Fin 8, u i=1 := hz
  have hDq : (∑ i : Fin 8, ∑ j : Fin 8,
      (∑ k : Fin 8, D i j k)*z i^2*z j^2) = 1/40-b/20 := by
    simp_rw [hDp]
    have h := momPair_affine P u (1/40) (-1/20)
    rw [hu] at h
    dsimp [u,b] at *
    simpa [sub_eq_add_neg,div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h
  have hFq : (∑ i : Fin 8, ∑ j : Fin 8,
      (∑ k : Fin 8, F i j k)*z i^2*z j^2) = b/12 := by
    simp_rw [hFp]
    have h := momPair_affine P u 0 (1/12)
    dsimp [u,b] at *
    simpa [div_eq_mul_inv,mul_comm,mul_assoc,mul_left_comm] using h
  have hDn : 0 ≤ 1/40-b/20 := by
    rw [← hDq]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun k _ => hD i j k)) (sq_nonneg _)) (sq_nonneg _)
  have hFn : 0 ≤ b/12 := by
    rw [← hFq]
    apply Finset.sum_nonneg
    intro i _
    apply Finset.sum_nonneg
    intro j _
    exact mul_nonneg (mul_nonneg (Finset.sum_nonneg (fun k _ => hF i j k)) (sq_nonneg _)) (sq_nonneg _)
  have hDcs := momTri_weighted_cs D z hD
  have hFcs := momTri_weighted_cs F z hF
  simp_rw [hDm,← Finset.mul_sum,hz,mul_one,hDq] at hDcs
  simp_rw [hFm,← Finset.mul_sum,hz,mul_one,hFq] at hFcs
  have h1 : momTri D z z z ≤ Real.sqrt (1/320-b/160) := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ 1/320-b/160)
    nlinarith [Real.sqrt_nonneg (1/320-b/160)]
  have h2 : momTri F z z z ≤ Real.sqrt (b/96) := by
    have hs := Real.sq_sqrt (by linarith : 0 ≤ b/96)
    nlinarith [Real.sqrt_nonneg (b/96)]
  rw [momTri_add_tensor]
  exact (add_le_add h1 h2).trans (moment_sqrt_combination b (by linarith) (by linarith))

end QutritWernerHolevo
