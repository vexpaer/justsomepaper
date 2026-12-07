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


theorem momTri_scale (L : MomTensor) (z : MomVec) (r : ℝ) :
    momTri L (fun i => r*z i) (fun i => r*z i) (fun i => r*z i) =
      r^3*momTri L z z z := by
  unfold momTri
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- Homogeneous version of the signed cubic bound. -/
theorem signed_cubic_general
    (D F : MomTensor) (P : MomMatrix) (w : MomVec)
    (hD : ∀ i j k, 0 ≤ D i j k) (hF : ∀ i j k, 0 ≤ F i j k)
    (hDp : ∀ i j, ∑ k : Fin 8, D i j k=1/40-P i j/20)
    (hFp : ∀ i j, ∑ k : Fin 8, F i j k=P i j/12)
    (hDm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, D i j k=1/8)
    (hFm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, F i j k=1/8) :
    momTri (fun i j k => D i j k+F i j k) w w w ≤
      (∑ i : Fin 8, w i^2)*Real.sqrt (∑ i : Fin 8, w i^2)/Real.sqrt 120 := by
  let d := ∑ i : Fin 8, w i^2
  let L : MomTensor := fun i j k => D i j k+F i j k
  have hd : 0 ≤ d := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  by_cases h : d=0
  · have hz : ∀ i : Fin 8, w i=0 := by
      intro i
      have hle := Finset.single_le_sum (f := fun j : Fin 8 => w j^2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      change w i^2 ≤ d at hle
      rw [h] at hle
      nlinarith [sq_nonneg (w i)]
    simp [momTri,hz,show (∑ i : Fin 8, w i^2)=0 from h]
  · have hp : 0 < d := lt_of_le_of_ne hd (Ne.symm h)
    let r := Real.sqrt d
    let z : MomVec := fun i => w i/r
    have hr : 0 < r := Real.sqrt_pos.2 hp
    have hr2 : r^2=d := Real.sq_sqrt hd
    have hzn : ∑ i : Fin 8, z i^2=1 := by
      simp only [z,div_pow]
      simp only [div_eq_mul_inv,← Finset.sum_mul]
      change d*(r^2)⁻¹=1
      rw [hr2,mul_inv_cancel₀ h]
    have hz := signed_cubic_from_marginals D F P z hD hF hDp hFp hDm hFm hzn
    have hw : (fun i => r*z i)=w := by
      funext i
      dsimp [z]
      field_simp [ne_of_gt hr]
    have hs := momTri_scale L z r
    rw [hw] at hs
    change momTri L w w w ≤ d*r/Real.sqrt 120
    rw [hs]
    change momTri L z z z ≤ 1/Real.sqrt 120 at hz
    have hmul := mul_le_mul_of_nonneg_left hz (pow_nonneg hr.le 3)
    have hpow : r^3=d*r := by rw [pow_succ,hr2]
    rw [hpow] at hmul
    calc
      _ ≤ d*r*(1/Real.sqrt 120) := by rw [hpow]; exact hmul
      _ = _ := by ring

/-- Centered cubic expansion using only pair and one-factor marginals.
All coefficients of the expansion are derived by trilinearity and symmetry. -/
theorem momTri_centered_expansion (L : MomTensor) (P : MomMatrix)
    (mu : ℝ) (w : MomVec)
    (h12 : ∀ i j k, L i j k=L j i k)
    (h23 : ∀ i j k, L i j k=L i k j)
    (hp : ∀ i j, ∑ k : Fin 8, L i j k=1/40+P i j/30)
    (hm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, L i j k=1/4)
    (hw : ∑ i : Fin 8, w i=0) :
    momTri L ((fun _ => mu)+w) ((fun _ => mu)+w) ((fun _ => mu)+w) =
      2*mu^3+(mu/10)*momPair P w w+momTri L w w w := by
  let c : MomVec := fun _ => mu
  have hccc : momTri L c c c=2*mu^3 := by
    unfold momTri
    simp only [c]
    have he :
        (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, L i j k*mu*mu*mu) =
          ∑ k : Fin 8, (∑ i : Fin 8, ∑ j : Fin 8, L i j k)*mu*mu*mu := by
      simp only [Finset.sum_mul]
      calc
        _ = ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8, L i j k*mu*mu*mu := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    rw [he]
    simp [hm]
    ring
  have hccw : momTri L c c w=0 := by
    unfold momTri
    simp only [c]
    have he :
        (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, L i j k*mu*mu*w k) =
          ∑ k : Fin 8, (∑ i : Fin 8, ∑ j : Fin 8, L i j k)*mu*mu*w k := by
      simp only [Finset.sum_mul]
      calc
        _ = ∑ i : Fin 8, ∑ k : Fin 8, ∑ j : Fin 8, L i j k*mu*mu*w k := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_comm]
        _ = _ := by rw [Finset.sum_comm]
    rw [he]
    simp_rw [hm,← Finset.mul_sum,hw,mul_zero]
  have hcwc : momTri L c w c=0 := by
    rw [momTri_swap23 L c w c h23,hccw]
  have hwcc : momTri L w c c=0 := by
    rw [momTri_swap12 L w c c h12,hcwc]
  have hwwc : momTri L w w c=(mu/30)*momPair P w w := by
    unfold momTri
    simp only [c]
    have he :
        (∑ i : Fin 8, ∑ j : Fin 8, ∑ k : Fin 8, L i j k*w i*w j*mu) =
          (∑ i : Fin 8, ∑ j : Fin 8, (∑ k : Fin 8, L i j k)*w i*w j)*mu := by
      simp only [Finset.sum_mul]
    rw [he]
    simp_rw [hp]
    have h := momPair_affine P w (1/40) (1/30)
    rw [hw] at h
    rw [show (∑ i : Fin 8, ∑ j : Fin 8, (1/40+P i j/30)*w i*w j) =
      (∑ i : Fin 8, ∑ j : Fin 8, (1/40+(1/30)*P i j)*w i*w j) by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring,h]
    ring
  have hwcw : momTri L w c w=(mu/30)*momPair P w w := by
    rw [momTri_swap23 L w c w h23,hwwc]
  have hcww : momTri L c w w=(mu/30)*momPair P w w := by
    rw [momTri_swap12 L c w w h12,hwcw]
  change momTri L (c+w) (c+w) (c+w)=_
  simp only [momTri_add1,momTri_add2,momTri_add3,hccc,hccw,hcwc,hwcc,hwwc,hwcw,hcww]
  ring

/-- Purely finite sharp normalized cubic bound, assuming the actual
two tensor marginal tables and the zero-sum pair quadratic bound. -/
theorem sharp_cubic_from_marginals
    (D F : MomTensor) (P : MomMatrix) (s : MomVec)
    (hD : ∀ i j k, 0 ≤ D i j k) (hF : ∀ i j k, 0 ≤ F i j k)
    (hDp : ∀ i j, ∑ k : Fin 8, D i j k=1/40-P i j/20)
    (hFp : ∀ i j, ∑ k : Fin 8, F i j k=P i j/12)
    (hDm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, D i j k=1/8)
    (hFm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, F i j k=1/8)
    (h12 : ∀ i j k, D i j k+F i j k=D j i k+F j i k)
    (h23 : ∀ i j k, D i j k+F i j k=D i k j+F i k j)
    (hP : ∀ w : MomVec, (∑ i : Fin 8, w i)=0 →
      momPair P w w ≤ (3/4)*∑ i : Fin 8, w i^2)
    (hs : ∀ i, 0 ≤ s i) (hsq : ∑ i : Fin 8, s i^2=1) :
    momTri (fun i j k => D i j k+F i j k) s s s ≤ 1/(4*Real.sqrt 8) := by
  let L : MomTensor := fun i j k => D i j k+F i j k
  let mu := (∑ i : Fin 8, s i)/8
  let w : MomVec := fun i => s i-mu
  let delta := ∑ i : Fin 8, w i^2
  have hmu : 0 ≤ mu := div_nonneg (Finset.sum_nonneg (fun i _ => hs i)) (by norm_num)
  have hsum : ∑ i : Fin 8, s i=8*mu := by dsimp [mu]; ring
  have hw : ∑ i : Fin 8, w i=0 := by
    simp only [w,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    linarith
  have hdelta : 0 ≤ delta := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hdeltaEq : delta=1-8*mu^2 := by
    have h : delta = ∑ i : Fin 8, (s i^2-2*mu*s i+mu^2) := by
      unfold delta
      apply Finset.sum_congr rfl
      intro i _
      dsimp [w]
      ring
    rw [h]
    simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
    rw [hsq,hsum]
    ring
  have h8 : 1 ≤ (∑ i : Fin 8, s i)^2 := by
    have h := Finset.sum_sq_le_sq_sum_of_nonneg (s:=Finset.univ) (f:=s)
      (fun i _ => hs i)
    simpa [hsq] using h
  rw [hsum] at h8
  have hd7 : delta ≤ 7/8 := by nlinarith only [h8,hdeltaEq]
  have hp : ∀ i j, ∑ k : Fin 8, L i j k=1/40+P i j/30 := by
    intro i j
    simp only [L,Finset.sum_add_distrib,hDp,hFp]
    ring
  have hm : ∀ k, ∑ i : Fin 8, ∑ j : Fin 8, L i j k=1/4 := by
    intro k
    simp only [L,Finset.sum_add_distrib,hDm,hFm]
    norm_num
  have he := momTri_centered_expansion L P mu w h12 h23 hp hm hw
  have hsw : (fun _ : Fin 8 => mu)+w=s := by
    funext i
    simp [w]
  rw [hsw] at he
  have hb := signed_cubic_general D F P w hD hF hDp hFp hDm hFm
  change momTri L w w w ≤ delta*Real.sqrt delta/Real.sqrt 120 at hb
  have hQ := mul_le_mul_of_nonneg_left (hP w hw) (show 0 ≤ mu/10 by positivity)
  have hbound : momTri L s s s ≤
      2*mu^3+(3/40)*mu*delta+delta*Real.sqrt delta/Real.sqrt 120 := by
    linarith only [he,hb,hQ]
  let x := Real.sqrt 8*mu
  let y := Real.sqrt delta
  have hx2 : x^2=1-delta := by
    dsimp [x]
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤8)]
    linarith
  have hy2 : y^2=delta := Real.sq_sqrt hdelta
  have hx : 0 < x := by
    have hmpos : 0 < mu := by
      by_contra! h
      have hz : mu=0 := le_antisymm h hmu
      rw [hz] at h8
      norm_num at h8
    exact mul_pos (Real.sqrt_pos.2 (by norm_num)) hmpos
  have hy : 0 ≤ y := Real.sqrt_nonneg _
  have hunit : x^2+y^2=1 := by rw [hx2,hy2]; ring
  have hy7 : y^2≤7*x^2 := by rw [hx2,hy2]; linarith
  have hcenter := centered_cubic_unit x y hx hy hunit hy7
  have hs8 : (Real.sqrt 8)^2=8 := Real.sq_sqrt (by norm_num)
  have hsprod : Real.sqrt 120=Real.sqrt 8*Real.sqrt 15 := by
    rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤8)]
    norm_num
  have hre : (4*Real.sqrt 8)*
      (2*mu^3+(3/40)*mu*delta+delta*Real.sqrt delta/Real.sqrt 120) =
      x^3+(3/10)*x*y^2+(4/Real.sqrt 15)*y^3 := by
    rw [hy2,show y^3=delta*Real.sqrt delta by rw [pow_succ,hy2] <;> rfl,hsprod]
    dsimp [x]
    have h8cube : (Real.sqrt 8)^3=8*Real.sqrt 8 := by rw [pow_succ,hs8]
    rw [mul_pow,h8cube]
    have h8n : Real.sqrt 8 ≠ 0 := by positivity
    have h15n : Real.sqrt 15 ≠ 0 := by positivity
    field_simp [h8n,h15n] <;> ring
  apply (le_div_iff₀ (by positivity : 0<4*Real.sqrt 8)).2
  have h := mul_le_mul_of_nonneg_left hbound (by positivity : 0≤4*Real.sqrt 8)
  rw [hre] at h
  linarith only [h,hcenter]

end QutritWernerHolevo
