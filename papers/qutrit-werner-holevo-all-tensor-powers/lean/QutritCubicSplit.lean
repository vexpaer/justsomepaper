import QutritCalibration

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Complete symmetry of the actual coefficient tensor. -/
def CubicSymmetric (T : CubicCoeffs) : Prop :=
  (∀ r s l, T r s l=T s r l) ∧ (∀ r s l, T r s l=T r l s)

private lemma eps_swap12_fin (a b c : Fin 3) :
    eps b.val a.val c.val = -eps a.val b.val c.val := by
  revert a b c; decide

private lemma eps_swap13_fin (a b c : Fin 3) :
    eps c.val b.val a.val = -eps a.val b.val c.val := by
  revert a b c; decide

private lemma eps_cyc_fin (a b c : Fin 3) :
    eps b.val c.val a.val = eps a.val b.val c.val := by
  revert a b c; decide

private lemma sum_eps_fin3_pair (i : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
    (∑ r : Fin 3, ∑ s : Fin 3, (eps r.val s.val i.val : ℂ) * f r s) =
      if i = 0 then f 1 2 - f 2 1
      else if i = 1 then f 2 0 - f 0 2
      else f 0 1 - f 1 0 := by
  fin_cases i <;> simp only [Fin.sum_univ_three] <;> norm_num [eps] <;> ring

private noncomputable def rowEpsTri (T : CubicCoeffs) (r1 s1 j : Fin 3) : ℂ :=
  ∑ r2 : Fin 3, ∑ s2 : Fin 3, ∑ a : Fin 3,
    (eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a)

private lemma sum_cubicContract_row (T : CubicCoeffs) (i j : Fin 3) :
    (∑ a : Fin 3, cubicContract T (i, a) (j, a)) =
      ∑ r1 : Fin 3, ∑ s1 : Fin 3, (eps r1.val s1.val i.val : ℂ) * rowEpsTri T r1 s1 j := by
  unfold cubicContract rowEpsTri ePair
  simp only [Fintype.sum_prod_type, Int.cast_mul, Finset.mul_sum]
  calc
    _ = ∑ a : Fin 3, ∑ r1 : Fin 3, ∑ r2 : Fin 3, ∑ s1 : Fin 3, ∑ s2 : Fin 3,
          (eps r1.val s1.val i.val : ℂ) * ((eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a)) := by
      apply Finset.sum_congr rfl; intro a _
      apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro r2 _
      apply Finset.sum_congr rfl; intro s1 _
      apply Finset.sum_congr rfl; intro s2 _
      ring
    _ = ∑ r1 : Fin 3, ∑ a : Fin 3, ∑ r2 : Fin 3, ∑ s1 : Fin 3, ∑ s2 : Fin 3,
          (eps r1.val s1.val i.val : ℂ) * ((eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a)) :=
      Finset.sum_comm
    _ = ∑ r1 : Fin 3, ∑ a : Fin 3, ∑ s1 : Fin 3, ∑ r2 : Fin 3, ∑ s2 : Fin 3,
          (eps r1.val s1.val i.val : ℂ) * ((eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a)) := by
      apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro a _
      exact Finset.sum_comm
    _ = ∑ r1 : Fin 3, ∑ s1 : Fin 3, ∑ a : Fin 3, ∑ r2 : Fin 3, ∑ s2 : Fin 3,
          (eps r1.val s1.val i.val : ℂ) * ((eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a)) := by
      apply Finset.sum_congr rfl; intro r1 _
      exact Finset.sum_comm
    _ = ∑ r1 : Fin 3, ∑ s1 : Fin 3, ∑ r2 : Fin 3, ∑ a : Fin 3, ∑ s2 : Fin 3,
          (eps r1.val s1.val i.val : ℂ) * ((eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a)) := by
      apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro s1 _
      exact Finset.sum_comm
    _ = ∑ r1 : Fin 3, ∑ s1 : Fin 3, ∑ r2 : Fin 3, ∑ s2 : Fin 3, ∑ a : Fin 3,
          (eps r1.val s1.val i.val : ℂ) * ((eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a)) := by
      apply Finset.sum_congr rfl; intro r1 _
      apply Finset.sum_congr rfl; intro s1 _
      apply Finset.sum_congr rfl; intro r2 _
      exact Finset.sum_comm

private lemma rowEpsTri_swap12 (T : CubicCoeffs) (hT : CubicSymmetric T) (r1 s1 j : Fin 3) :
    rowEpsTri T s1 r1 j = -rowEpsTri T r1 s1 j := by
  unfold rowEpsTri
  rw [Finset.sum_comm]
  simp only [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro r2 _
  apply Finset.sum_congr rfl; intro s2 _
  apply Finset.sum_congr rfl; intro a _
  rw [eps_swap12_fin, Int.cast_neg, hT.1 (s1, s2) (r1, r2) (j, a)]
  ring

private lemma rowEpsTri_zero_of_eq13 (T : CubicCoeffs) (hT : CubicSymmetric T) (j s1 : Fin 3) :
    rowEpsTri T j s1 j = 0 := by
  have hneg : rowEpsTri T j s1 j = -rowEpsTri T j s1 j := by
    unfold rowEpsTri
    calc
      _ = ∑ r2 : Fin 3, ∑ a : Fin 3, ∑ s2 : Fin 3,
            (eps r2.val s2.val a.val : ℂ) * T (j, r2) (s1, s2) (j, a) := by
        apply Finset.sum_congr rfl; intro r2 _
        exact Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ r2 : Fin 3, ∑ s2 : Fin 3,
            (eps r2.val s2.val a.val : ℂ) * T (j, r2) (s1, s2) (j, a) := Finset.sum_comm
      _ = ∑ a : Fin 3, ∑ s2 : Fin 3, ∑ r2 : Fin 3,
            (eps r2.val s2.val a.val : ℂ) * T (j, r2) (s1, s2) (j, a) := by
        apply Finset.sum_congr rfl; intro a _
        exact Finset.sum_comm
      _ = -∑ a : Fin 3, ∑ s2 : Fin 3, ∑ r2 : Fin 3,
            (eps a.val s2.val r2.val : ℂ) * T (j, a) (s1, s2) (j, r2) := by
        simp only [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl; intro a _
        apply Finset.sum_congr rfl; intro s2 _
        apply Finset.sum_congr rfl; intro r2 _
        have hsym : T (j, r2) (s1, s2) (j, a) = T (j, a) (s1, s2) (j, r2) := by
          rw [hT.1 (j, r2) (s1, s2) (j, a), hT.2 (s1, s2) (j, r2) (j, a),
            hT.1 (s1, s2) (j, a) (j, r2)]
        rw [eps_swap13_fin a s2 r2, Int.cast_neg, hsym]
        ring
  have h2 : (2 : ℂ) * rowEpsTri T j s1 j = 0 := by linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma rowEpsTri_zero_of_eq23 (T : CubicCoeffs) (hT : CubicSymmetric T) (r1 j : Fin 3) :
    rowEpsTri T r1 j j = 0 := by
  have h := rowEpsTri_swap12 T hT j r1 j
  rw [rowEpsTri_zero_of_eq13 T hT, neg_zero] at h
  exact h

private lemma rowEpsTri_cyc (T : CubicCoeffs) (hT : CubicSymmetric T) (r1 s1 j : Fin 3) :
    rowEpsTri T s1 j r1 = rowEpsTri T r1 s1 j := by
  unfold rowEpsTri
  calc
    _ = ∑ s2 : Fin 3, ∑ r2 : Fin 3, ∑ a : Fin 3,
          (eps s2.val a.val r2.val : ℂ) * T (s1, s2) (j, a) (r1, r2) := by
      apply Finset.sum_congr rfl; intro s2 _
      exact Finset.sum_comm
    _ = ∑ r2 : Fin 3, ∑ s2 : Fin 3, ∑ a : Fin 3,
          (eps s2.val a.val r2.val : ℂ) * T (s1, s2) (j, a) (r1, r2) := Finset.sum_comm
    _ = ∑ r2 : Fin 3, ∑ s2 : Fin 3, ∑ a : Fin 3,
          (eps r2.val s2.val a.val : ℂ) * T (r1, r2) (s1, s2) (j, a) := by
      apply Finset.sum_congr rfl; intro r2 _
      apply Finset.sum_congr rfl; intro s2 _
      apply Finset.sum_congr rfl; intro a _
      rw [eps_cyc_fin r2 s2 a, ← hT.2 (s1, s2) (r1, r2) (j, a), ← hT.1 (r1, r2) (s1, s2) (j, a)]

/-- Every double-epsilon contraction of a symmetric cubic has scalar
first partial trace. This is a finite algebraic identity. -/
theorem cubicContract_row_scalar (T : CubicCoeffs) (hT : CubicSymmetric T)
    (i j : Fin 3) :
    (∑ a : Fin 3, cubicContract T (i,a) (j,a)) =
      if i=j then ∑ a : Fin 3, cubicContract T (0,a) (0,a) else 0 := by
  rw [sum_cubicContract_row, sum_cubicContract_row, sum_eps_fin3_pair, sum_eps_fin3_pair]
  fin_cases i <;> fin_cases j <;> norm_num
  · rw [rowEpsTri_zero_of_eq13 T hT, rowEpsTri_zero_of_eq23 T hT, sub_self]
  · rw [rowEpsTri_zero_of_eq23 T hT, rowEpsTri_zero_of_eq13 T hT, sub_self]
  · rw [rowEpsTri_zero_of_eq23 T hT, rowEpsTri_zero_of_eq13 T hT, sub_self]
  · rw [rowEpsTri_swap12 T hT 2 0 1, rowEpsTri_cyc T hT 1 2 0, rowEpsTri_swap12 T hT 1 2 0]
  · rw [rowEpsTri_zero_of_eq13 T hT, rowEpsTri_zero_of_eq23 T hT, sub_self]
  · rw [rowEpsTri_zero_of_eq13 T hT, rowEpsTri_zero_of_eq23 T hT, sub_self]
  · rw [rowEpsTri_zero_of_eq23 T hT, rowEpsTri_zero_of_eq13 T hT, sub_self]
  · rw [rowEpsTri_swap12 T hT 0 1 2, rowEpsTri_cyc T hT 2 0 1, rowEpsTri_cyc T hT 1 2 0,
      rowEpsTri_swap12 T hT 1 2 0]

private def swapCoord (T : CubicCoeffs) : CubicCoeffs :=
  fun r s l => T (r.2, r.1) (s.2, s.1) (l.2, l.1)

private lemma cubicContract_swapCoord (T : CubicCoeffs) (k l : Coord) :
    cubicContract (swapCoord T) (k.2, k.1) (l.2, l.1) = cubicContract T k l := by
  rcases k with ⟨k1, k2⟩
  rcases l with ⟨l1, l2⟩
  unfold cubicContract swapCoord
  symm
  refine Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ (fun r => ?_)
  refine Fintype.sum_equiv (Equiv.prodComm (Fin 3) (Fin 3)) _ _ (fun s => ?_)
  rcases r with ⟨r1, r2⟩
  rcases s with ⟨s1, s2⟩
  simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, ePair]
  push_cast
  ring

theorem cubicContract_col_scalar (T : CubicCoeffs) (hT : CubicSymmetric T)
    (a b : Fin 3) :
    (∑ i : Fin 3, cubicContract T (i,a) (i,b)) =
      if a=b then ∑ i : Fin 3, cubicContract T (i,0) (i,0) else 0 := by
  have hT' : CubicSymmetric (swapCoord T) :=
    ⟨fun r s l => hT.1 _ _ _, fun r s l => hT.2 _ _ _⟩
  have h := cubicContract_row_scalar (swapCoord T) hT' a b
  simp_rw [show ∀ i : Fin 3, cubicContract (swapCoord T) (a, i) (b, i) = cubicContract T (i, a) (i, b) from
      fun i => cubicContract_swapCoord T (i, a) (i, b),
    show ∀ i : Fin 3, cubicContract (swapCoord T) (0, i) (0, i) = cubicContract T (i, 0) (i, 0) from
      fun i => cubicContract_swapCoord T (i, 0) (i, 0)] at h
  exact h

private theorem ePair_contract_last (r s u v : Coord) :
    (∑ k : Coord, ePair r s k * ePair u v k) =
      ((if r.1=u.1 ∧ s.1=v.1 then 1 else 0) -
        (if s.1=u.1 ∧ r.1=v.1 then 1 else 0)) *
      ((if r.2=u.2 ∧ s.2=v.2 then 1 else 0) -
        (if s.2=u.2 ∧ r.2=v.2 then 1 else 0)) := by
  have heps (a b c d : Fin 3) :
      (∑ k : Fin 3, eps a.val b.val k.val * eps c.val d.val k.val) =
        (if a=c ∧ b=d then 1 else 0) - (if b=c ∧ a=d then 1 else 0) := by
    simp only [Fin.sum_univ_three]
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
pair is determined by its double-epsilon contraction. -/
theorem cubicContract_recover_pair (T : CubicCoeffs)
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
