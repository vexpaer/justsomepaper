import QutritCalibration

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Complete symmetry of the actual coefficient tensor. -/
def CubicSymmetric (T : CubicCoeffs) : Prop :=
  (∀ r s l, T r s l=T s r l) ∧ (∀ r s l, T r s l=T r l s)

/-- Every double-epsilon contraction of a symmetric cubic has scalar
first partial trace. This is a finite algebraic identity. -/
theorem cubicContract_row_scalar (T : CubicCoeffs) (hT : CubicSymmetric T)
    (i j : Fin 3) :
    (∑ a : Fin 3, cubicContract T (i,a) (j,a)) =
      if i=j then ∑ a : Fin 3, cubicContract T (0,a) (0,a) else 0 := by
  obtain ⟨h12,h23⟩ := hT
  fin_cases i <;> fin_cases j <;>
    norm_num [cubicContract,Fintype.sum_prod_type,Fin.sum_univ_three,ePair,eps] <;>
    simp only [h23 (1,1) (2,2) (1,0),
      h12 (1,1) (1,0) (2,2),
      h23 (1,2) (2,1) (1,0),
      h12 (1,2) (1,0) (2,1),
      h12 (2,1) (1,2) (1,0),
      h12 (2,2) (1,1) (1,0),
      h23 (1,0) (2,2) (1,1),
      h23 (1,2) (2,0) (1,1),
      h12 (1,2) (1,1) (2,0),
      h12 (2,0) (1,2) (1,1),
      h12 (2,2) (1,0) (1,1),
      h23 (1,0) (2,1) (1,2),
      h23 (1,1) (2,0) (1,2),
      h12 (2,0) (1,1) (1,2),
      h12 (2,1) (1,0) (1,2),
      h23 (1,1) (2,2) (2,0),
      h23 (1,2) (2,1) (2,0),
      h12 (2,1) (1,2) (2,0),
      h12 (2,2) (1,1) (2,0),
      h23 (1,0) (2,2) (2,1),
      h12 (2,0) (1,2) (2,1),
      h12 (2,2) (1,0) (2,1),
      h12 (2,0) (1,1) (2,2),
      h12 (2,1) (1,0) (2,2),
      h23 (0,1) (2,2) (0,0),
      h12 (0,1) (0,0) (2,2),
      h23 (0,2) (2,1) (0,0),
      h12 (0,2) (0,0) (2,1),
      h12 (2,1) (0,2) (0,0),
      h12 (2,2) (0,1) (0,0),
      h23 (0,0) (2,2) (0,1),
      h23 (0,2) (2,0) (0,1),
      h12 (0,2) (0,1) (2,0),
      h12 (2,0) (0,2) (0,1),
      h12 (2,2) (0,0) (0,1),
      h23 (0,0) (2,1) (0,2),
      h23 (0,1) (2,0) (0,2),
      h12 (2,0) (0,1) (0,2),
      h12 (2,1) (0,0) (0,2),
      h23 (0,1) (2,2) (1,0),
      h23 (0,2) (2,1) (1,0),
      h23 (1,1) (2,2) (0,0),
      h12 (1,1) (0,0) (2,2),
      h23 (1,2) (2,1) (0,0),
      h12 (1,2) (0,0) (2,1),
      h12 (2,1) (0,2) (1,0),
      h12 (2,1) (1,2) (0,0),
      h12 (2,2) (0,1) (1,0),
      h12 (2,2) (1,1) (0,0),
      h23 (0,0) (2,2) (1,1),
      h23 (0,2) (2,0) (1,1),
      h23 (1,0) (2,2) (0,1),
      h12 (1,0) (0,1) (2,2),
      h23 (1,2) (2,0) (0,1),
      h12 (1,2) (0,1) (2,0),
      h12 (2,0) (0,2) (1,1),
      h12 (2,0) (1,2) (0,1),
      h12 (2,2) (0,0) (1,1),
      h12 (2,2) (1,0) (0,1),
      h23 (0,0) (2,1) (1,2),
      h23 (0,1) (2,0) (1,2),
      h23 (1,0) (2,1) (0,2),
      h12 (1,0) (0,2) (2,1),
      h23 (1,1) (2,0) (0,2),
      h12 (1,1) (0,2) (2,0),
      h12 (2,0) (0,1) (1,2),
      h12 (2,0) (1,1) (0,2),
      h12 (2,1) (0,0) (1,2),
      h12 (2,1) (1,0) (0,2),
      h23 (0,1) (2,2) (2,0),
      h23 (0,2) (2,1) (2,0),
      h12 (2,1) (0,2) (2,0),
      h12 (2,2) (0,1) (2,0),
      h23 (0,0) (2,2) (2,1),
      h12 (2,0) (0,2) (2,1),
      h12 (2,2) (0,0) (2,1),
      h12 (2,0) (0,1) (2,2),
      h12 (2,1) (0,0) (2,2),
      h23 (0,1) (1,2) (0,0),
      h12 (0,1) (0,0) (1,2),
      h23 (0,2) (1,1) (0,0),
      h12 (0,2) (0,0) (1,1),
      h12 (1,1) (0,2) (0,0),
      h12 (1,2) (0,1) (0,0),
      h23 (0,0) (1,2) (0,1),
      h23 (0,2) (1,0) (0,1),
      h12 (0,2) (0,1) (1,0),
      h12 (1,0) (0,2) (0,1),
      h12 (1,2) (0,0) (0,1),
      h23 (0,0) (1,1) (0,2),
      h23 (0,1) (1,0) (0,2),
      h12 (1,0) (0,1) (0,2),
      h12 (1,1) (0,0) (0,2),
      h23 (0,1) (1,2) (1,0),
      h23 (0,2) (1,1) (1,0),
      h12 (1,1) (0,2) (1,0),
      h12 (1,2) (0,1) (1,0),
      h23 (0,0) (1,2) (1,1),
      h12 (1,0) (0,2) (1,1),
      h12 (1,2) (0,0) (1,1),
      h12 (1,0) (0,1) (1,2),
      h12 (1,1) (0,0) (1,2)] <;> ring

theorem cubicContract_col_scalar (T : CubicCoeffs) (hT : CubicSymmetric T)
    (a b : Fin 3) :
    (∑ i : Fin 3, cubicContract T (i,a) (i,b)) =
      if a=b then ∑ i : Fin 3, cubicContract T (i,0) (i,0) else 0 := by
  obtain ⟨h12,h23⟩ := hT
  fin_cases a <;> fin_cases b <;>
    norm_num [cubicContract,Fintype.sum_prod_type,Fin.sum_univ_three,ePair,eps] <;>
    simp only [h23 (1,1) (2,2) (0,1),
      h12 (1,1) (0,1) (2,2),
      h23 (1,2) (2,1) (0,1),
      h12 (1,2) (0,1) (2,1),
      h12 (2,1) (1,2) (0,1),
      h12 (2,2) (1,1) (0,1),
      h23 (0,1) (2,2) (1,1),
      h23 (0,2) (2,1) (1,1),
      h12 (2,1) (0,2) (1,1),
      h12 (2,2) (0,1) (1,1),
      h12 (1,1) (0,2) (2,1),
      h23 (1,1) (2,2) (0,2),
      h12 (1,1) (0,2) (2,2),
      h23 (1,2) (2,1) (0,2),
      h12 (1,2) (0,2) (2,1),
      h12 (2,1) (1,2) (0,2),
      h12 (2,2) (1,1) (0,2),
      h23 (0,1) (2,2) (1,2),
      h23 (0,2) (2,1) (1,2),
      h12 (2,1) (0,2) (1,2),
      h12 (2,2) (0,1) (1,2),
      h12 (1,2) (0,1) (2,2),
      h23 (1,0) (2,2) (0,0),
      h12 (1,0) (0,0) (2,2),
      h23 (1,2) (2,0) (0,0),
      h12 (1,2) (0,0) (2,0),
      h12 (2,0) (1,2) (0,0),
      h12 (2,2) (1,0) (0,0),
      h23 (0,0) (2,2) (1,0),
      h23 (0,2) (2,0) (1,0),
      h12 (2,0) (0,2) (1,0),
      h12 (2,2) (0,0) (1,0),
      h12 (1,0) (0,2) (2,0),
      h23 (1,0) (2,2) (0,1),
      h12 (1,0) (0,1) (2,2),
      h23 (1,1) (2,2) (0,0),
      h12 (1,1) (0,0) (2,2),
      h23 (1,2) (2,0) (0,1),
      h12 (1,2) (0,1) (2,0),
      h23 (1,2) (2,1) (0,0),
      h12 (1,2) (0,0) (2,1),
      h12 (2,0) (1,2) (0,1),
      h12 (2,1) (1,2) (0,0),
      h12 (2,2) (1,0) (0,1),
      h12 (2,2) (1,1) (0,0),
      h23 (0,0) (2,2) (1,1),
      h23 (0,1) (2,2) (1,0),
      h23 (0,2) (2,0) (1,1),
      h23 (0,2) (2,1) (1,0),
      h12 (2,0) (0,2) (1,1),
      h12 (2,1) (0,2) (1,0),
      h12 (2,2) (0,0) (1,1),
      h12 (2,2) (0,1) (1,0),
      h12 (1,0) (0,2) (2,1),
      h12 (1,1) (0,2) (2,0),
      h23 (1,0) (2,2) (0,2),
      h12 (1,0) (0,2) (2,2),
      h23 (1,2) (2,0) (0,2),
      h12 (1,2) (0,2) (2,0),
      h12 (2,0) (1,2) (0,2),
      h12 (2,2) (1,0) (0,2),
      h23 (0,0) (2,2) (1,2),
      h23 (0,2) (2,0) (1,2),
      h12 (2,0) (0,2) (1,2),
      h12 (2,2) (0,0) (1,2),
      h12 (1,2) (0,0) (2,2),
      h23 (1,0) (2,1) (0,0),
      h12 (1,0) (0,0) (2,1),
      h23 (1,1) (2,0) (0,0),
      h12 (1,1) (0,0) (2,0),
      h12 (2,0) (1,1) (0,0),
      h12 (2,1) (1,0) (0,0),
      h23 (0,0) (2,1) (1,0),
      h23 (0,1) (2,0) (1,0),
      h12 (2,0) (0,1) (1,0),
      h12 (2,1) (0,0) (1,0),
      h12 (1,0) (0,1) (2,0),
      h23 (1,0) (2,1) (0,1),
      h12 (1,0) (0,1) (2,1),
      h23 (1,1) (2,0) (0,1),
      h12 (1,1) (0,1) (2,0),
      h12 (2,0) (1,1) (0,1),
      h12 (2,1) (1,0) (0,1),
      h23 (0,0) (2,1) (1,1),
      h23 (0,1) (2,0) (1,1),
      h12 (2,0) (0,1) (1,1),
      h12 (2,1) (0,0) (1,1),
      h12 (1,1) (0,0) (2,1),
      h23 (1,0) (2,1) (0,2),
      h23 (1,1) (2,0) (0,2),
      h12 (2,0) (1,1) (0,2),
      h12 (2,1) (1,0) (0,2),
      h23 (0,0) (2,1) (1,2),
      h23 (0,1) (2,0) (1,2),
      h12 (2,0) (0,1) (1,2),
      h12 (2,1) (0,0) (1,2)] <;> ring

private theorem ePair_contract_last (r s u v : Coord) :
    (∑ k : Coord, ePair r s k * ePair u v k) =
      ((if r.1=u.1 ∧ s.1=v.1 then 1 else 0) -
        (if s.1=u.1 ∧ r.1=v.1 then 1 else 0)) *
      ((if r.2=u.2 ∧ s.2=v.2 then 1 else 0) -
        (if s.2=u.2 ∧ r.2=v.2 then 1 else 0)) := by
  have heps (a b c d : Fin 3) :
      (∑ k : Fin 3, eps a.val b.val k.val * eps c.val d.val k.val) =
        (if a=c ∧ b=d then 1 else 0) - (if b=c ∧ a=d then 1 else 0) := by
    revert a b c d; decide
  rw [Fintype.sum_prod_type, ← heps, ← heps]
  unfold ePair
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

private lemma sum_coord_indicator (a1 a2 b1 b2 : Fin 3) (F : Coord → Coord → ℂ) :
    (∑ u : Coord, ∑ v : Coord,
      (if a1 = u.1 ∧ b1 = v.1 then (1:ℂ) else 0) *
      (if a2 = u.2 ∧ b2 = v.2 then (1:ℂ) else 0) * F u v) = F (a1, a2) (b1, b2) := by
  rw [Finset.sum_eq_single (a1, a2)]
  · rw [Finset.sum_eq_single (b1, b2)]
    · simp
    · intro v _ hv
      by_cases h1 : b1 = v.1 <;> by_cases h2 : b2 = v.2
      · exact absurd (Prod.ext h1.symm h2.symm) hv
      · simp [h2]
      · simp [h1]
      · simp [h1]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro u _ hu
    apply Finset.sum_eq_zero; intro v _
    by_cases h1 : a1 = u.1 <;> by_cases h2 : a2 = u.2
    · exact absurd (Prod.ext h1.symm h2.symm) hu
    · simp [h2]
    · simp [h1]
    · simp [h1]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- The double antisymmetrization of a symmetric cubic on a coordinate
pair is determined by its double-epsilon contraction. -/\ntheorem cubicContract_recover_pair (T : CubicCoeffs)
    (h12 : ∀ r s l, T r s l=T s r l) (r s l : Coord) :
    (∑ k : Coord, (ePair r s k:ℂ)*cubicContract T k l) =
      2*(T r s l-T (r.1,s.2) (s.1,r.2) l) := by
  unfold cubicContract
  simp only [Finset.mul_sum]
  calc
    _ = ∑ k : Coord, ∑ u : Coord, ∑ v : Coord,
          ((ePair r s k : ℂ) * (ePair u v k : ℂ)) * T u v l := by
      apply Finset.sum_congr rfl; intro k _
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      ring
    _ = ∑ u : Coord, ∑ k : Coord, ∑ v : Coord,
          ((ePair r s k : ℂ) * (ePair u v k : ℂ)) * T u v l := Finset.sum_comm
    _ = ∑ u : Coord, ∑ v : Coord, ∑ k : Coord,
          ((ePair r s k : ℂ) * (ePair u v k : ℂ)) * T u v l := by
      apply Finset.sum_congr rfl; intro u _
      exact Finset.sum_comm
    _ = ∑ u : Coord, ∑ v : Coord,
          (∑ k : Coord, (ePair r s k : ℂ) * (ePair u v k : ℂ)) * T u v l := by
      simp only [Finset.sum_mul]
    _ = ∑ u : Coord, ∑ v : Coord,
          (((if r.1=u.1 ∧ s.1=v.1 then (1:ℂ) else 0) - (if s.1=u.1 ∧ r.1=v.1 then 1 else 0)) *
           ((if r.2=u.2 ∧ s.2=v.2 then (1:ℂ) else 0) - (if s.2=u.2 ∧ r.2=v.2 then 1 else 0))) *
            T u v l := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      have h := congrArg (fun z : ℤ => (z : ℂ)) (ePair_contract_last r s u v)
      push_cast at h
      rw [h]
    _ = (∑ u : Coord, ∑ v : Coord,
          (if r.1=u.1 ∧ s.1=v.1 then (1:ℂ) else 0) * (if r.2=u.2 ∧ s.2=v.2 then (1:ℂ) else 0) * T u v l) -
        (∑ u : Coord, ∑ v : Coord,
          (if r.1=u.1 ∧ s.1=v.1 then (1:ℂ) else 0) * (if s.2=u.2 ∧ r.2=v.2 then (1:ℂ) else 0) * T u v l) -
        (∑ u : Coord, ∑ v : Coord,
          (if s.1=u.1 ∧ r.1=v.1 then (1:ℂ) else 0) * (if r.2=u.2 ∧ s.2=v.2 then (1:ℂ) else 0) * T u v l) +
        (∑ u : Coord, ∑ v : Coord,
          (if s.1=u.1 ∧ r.1=v.1 then (1:ℂ) else 0) * (if s.2=u.2 ∧ r.2=v.2 then (1:ℂ) else 0) * T u v l) := by
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    _ = T r s l - T (r.1, s.2) (s.1, r.2) l - T (s.1, r.2) (r.1, s.2) l + T s r l := by
      rw [sum_coord_indicator r.1 r.2 s.1 s.2 (fun u v => T u v l),
          sum_coord_indicator r.1 s.2 s.1 r.2 (fun u v => T u v l),
          sum_coord_indicator s.1 r.2 r.1 s.2 (fun u v => T u v l),
          sum_coord_indicator s.1 s.2 r.1 r.2 (fun u v => T u v l)]
    _ = 2*(T r s l-T (r.1,s.2) (s.1,r.2) l) := by
      rw [h12 s r l, h12 (s.1, r.2) (r.1, s.2) l]
      ring

/-- The kernel of the contraction consists of cubics whose first two
row and column indices are separately symmetric. Complete symmetry
then propagates this to every pair of the three slots. -/
theorem cubicContract_kernel_separate (T : CubicCoeffs) (hT : CubicSymmetric T)
    (hM : cubicContract T=0) (r s l : Coord) :
    T r s l=T (r.1,s.2) (s.1,r.2) l := by
  have h := cubicContract_recover_pair T hT.1 r s l
  rw [hM] at h
  simp only [Matrix.zero_apply,mul_zero,Finset.sum_const_zero] at h
  linear_combination -h/2

theorem cubicContract_kernel_separate23 (T : CubicCoeffs) (hT : CubicSymmetric T)
    (hM : cubicContract T=0) (r s l : Coord) :
    T r s l=T r (s.1,l.2) (l.1,s.2) := by
  have h := cubicContract_kernel_separate T hT hM s l r
  calc
    _ = T s r l := hT.1 _ _ _
    _ = T s l r := hT.2 _ _ _
    _ = T (s.1,l.2) (l.1,s.2) r := h
    _ = T (s.1,l.2) r (l.1,s.2) := hT.2 _ _ _
    _ = _ := hT.1 _ _ _

/-- Exact calibration remainder coefficient, once the actual stationary
contraction and both centered partial traces have been established. -/
noncomputable def calibrationResidual (T : CubicCoeffs) (R : ℂ)
    (H : CoordMatrix) : CubicCoeffs :=
  fun r s l => T r s l-R*detCoeffs r s l-2*R*detDerivativeCoeffs H r s l

theorem calibrationResidual_kernel (T : CubicCoeffs) (R : ℂ) (H : CoordMatrix)
    (hL : ∀ a b : Fin 3, ∑ i : Fin 3, H (i,a) (i,b)=0)
    (hR : ∀ a b : Fin 3, ∑ j : Fin 3, H (a,j) (b,j)=0)
    (hM : cubicContract T = (2*R) • (H+(1/3:ℂ) • (1 : CoordMatrix))) :
    cubicContract (calibrationResidual T R H)=0 := by
  ext k l
  have he := congrArg (fun A : CoordMatrix => A k l) hM
  have hd := congrArg (fun A : CoordMatrix => A k l) cubicContract_det
  have hder := congrArg (fun A : CoordMatrix => A k l) (cubicContract_derivative H hL hR)
  change cubicContract T k l=2*R*(H k l+(1/3:ℂ)*(1 : CoordMatrix) k l) at he
  change cubicContract detCoeffs k l=(2/3:ℂ)*(1 : CoordMatrix) k l at hd
  change cubicContract (detDerivativeCoeffs H) k l=H k l at hder
  have hsum : cubicContract (calibrationResidual T R H) k l =
      cubicContract T k l-R*cubicContract detCoeffs k l-
        2*R*cubicContract (detDerivativeCoeffs H) k l := by
    unfold cubicContract calibrationResidual
    simp only [mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
    congr 1
    · congr 1
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring
    · apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring
  rw [hsum,he,hd,hder]
  change _=0
  ring

end QutritWernerHolevo
