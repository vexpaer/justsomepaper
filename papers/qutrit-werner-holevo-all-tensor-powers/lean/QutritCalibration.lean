import QutritCore

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

abbrev Coord := Fin 3 × Fin 3
abbrev CoordMatrix := Matrix Coord Coord ℂ
abbrev CubicCoeffs := Coord → Coord → Coord → ℂ

def ePair (a b c : Coord) : ℤ :=
  eps a.1.val b.1.val c.1.val * eps a.2.val b.2.val c.2.val

theorem ePair_swap (a b : Coord) :
    ∀ c : Coord, ePair a b c = ePair b a c := by
  rcases a with ⟨i,j⟩
  rcases b with ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> decide

theorem eps_last_contraction (a b : Fin 3) :
    (∑ i : Fin 3, ∑ j : Fin 3, eps i.val j.val a.val * eps i.val j.val b.val) =
      if a=b then 2 else 0 := by
  have h := wedge_isometry_coeff a b
  simp_rw [sumN_eq_sum_fin] at h
  exact h

theorem eps_middle_contraction (a b c d : Fin 3) :
    (∑ j : Fin 3, eps a.val j.val b.val * eps c.val j.val d.val) =
      (if a=c ∧ b=d then 1 else 0) -
      (if a=d ∧ b=c then 1 else 0) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [Fin.sum_univ_three,eps]

theorem ePair_contract_middle (r k a l : Coord) :
    (∑ s : Coord, ePair r s k * ePair a s l) =
      ((if r.1=a.1 ∧ k.1=l.1 then 1 else 0) -
        (if r.1=l.1 ∧ k.1=a.1 then 1 else 0)) *
      ((if r.2=a.2 ∧ k.2=l.2 then 1 else 0) -
        (if r.2=l.2 ∧ k.2=a.2 then 1 else 0)) := by
  rw [Fintype.sum_prod_type,← eps_middle_contraction,← eps_middle_contraction]
  unfold ePair
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem ePair_contract_two (k l : Coord) :
    (∑ r : Coord, ∑ s : Coord, ePair r s k * ePair r s l) =
      if k=l then 4 else 0 := by
  simp_rw [Fintype.sum_prod_type]
  rcases k with ⟨i,j⟩
  rcases l with ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    norm_num [Fin.sum_univ_three,ePair,eps]

noncomputable def cubicContract (T : CubicCoeffs) : CoordMatrix :=
  fun k l => ∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*T r s l

noncomputable def detCoeffs : CubicCoeffs :=
  fun r s l => (ePair r s l:ℂ)/6

theorem cubicContract_det :
    cubicContract detCoeffs = (2/3:ℂ) • (1 : CoordMatrix) := by
  ext k l
  have h := congrArg (fun z : ℤ => (z:ℂ)) (ePair_contract_two k l)
  push_cast at h
  unfold cubicContract detCoeffs
  have he : (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*((ePair r s l:ℂ)/6)) =
      (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*(ePair r s l:ℂ))/6 := by
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring
  rw [he,h]
  by_cases hh : k=l
  · subst l
    norm_num [Matrix.smul_apply,Matrix.one_apply]
  · simp [hh,Matrix.smul_apply,Matrix.one_apply]

noncomputable def detDerivativeCoeffs (H : CoordMatrix) : CubicCoeffs :=
  fun r s l => ((∑ a : Coord, (ePair a s l:ℂ)*H a r) +
    (∑ a : Coord, (ePair r a l:ℂ)*H a s) +
    (∑ a : Coord, (ePair r s a:ℂ)*H a l))/6

/-- Explicit coefficient identity for contraction with the two epsilon tensors.
It is the finite-dimensional replacement of the multiplicity-one argument. -/
theorem derivative_contract_component (H : CoordMatrix) (k l : Coord) :
    (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
      ∑ a : Coord, (ePair a s l:ℂ)*H a r) =
      (if k=l then Matrix.trace H else 0) -
      (if k.1=l.1 then ∑ i : Fin 3, H (i,k.2) (i,l.2) else 0) -
      (if k.2=l.2 then ∑ j : Fin 3, H (k.1,j) (l.1,j) else 0) + H k l := by
  rcases k with ⟨i,j⟩
  rcases l with ⟨a,b⟩
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp only [Fintype.sum_prod_type,Fin.sum_univ_three,Matrix.trace,Matrix.diag,
      ePair,eps,Prod.mk.injEq] <;> norm_num <;> ring

/-- A direct finite certificate for the derivative component when both
partial traces vanish. No representation-theoretic multiplicity is assumed. -/
theorem cubicContract_derivative (H : CoordMatrix)
    (hL : ∀ a b : Fin 3, ∑ i : Fin 3, H (i,a) (i,b)=0)
    (hR : ∀ a b : Fin 3, ∑ j : Fin 3, H (a,j) (b,j)=0) :
    cubicContract (detDerivativeCoeffs H) = H := by
  have ht : Matrix.trace H=0 := by
    simp only [Matrix.trace,Matrix.diag,Fintype.sum_prod_type]
    simp [hR]
  ext k l
  have h₁ := derivative_contract_component H k l
  rw [ht,hL,hR] at h₁
  simp at h₁
  have h₂ :
      (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
        ∑ a : Coord, (ePair r a l:ℂ)*H a s) = H k l := by
    rw [Finset.sum_comm]
    convert h₁ using 1
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    rw [ePair_swap s r k]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [ePair_swap s a l]
  have h₃ :
      (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
        ∑ a : Coord, (ePair r s a:ℂ)*H a l) = 4*H k l := by
    calc
      _ = ∑ r : Coord, ∑ s : Coord, ∑ a : Coord,
          (ePair r s k:ℂ)*(ePair r s a:ℂ)*H a l := by
        simp only [Finset.mul_sum,mul_assoc]
      _ = ∑ r : Coord, ∑ a : Coord, ∑ s : Coord,
          (ePair r s k:ℂ)*(ePair r s a:ℂ)*H a l := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
      _ = ∑ a : Coord, ∑ r : Coord, ∑ s : Coord,
          (ePair r s k:ℂ)*(ePair r s a:ℂ)*H a l := by
        rw [Finset.sum_comm]
      _ = ∑ a : Coord, (∑ r : Coord, ∑ s : Coord,
          (ePair r s k:ℂ)*(ePair r s a:ℂ))*H a l := by
        simp only [Finset.sum_mul]
      _ = _ := by
        have hh (a : Coord) :
            (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*(ePair r s a:ℂ)) =
              if k=a then 4 else 0 := by
          have h := congrArg (fun z : ℤ => (z:ℂ)) (ePair_contract_two k a)
          push_cast at h
          exact h
        simp_rw [hh]
        simp [ite_mul,zero_mul]
  change (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
    (((∑ a : Coord, (ePair a s l:ℂ)*H a r) +
      (∑ a : Coord, (ePair r a l:ℂ)*H a s) +
      (∑ a : Coord, (ePair r s a:ℂ)*H a l))/6)) = H k l
  have hsum :
      (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
        (((∑ a : Coord, (ePair a s l:ℂ)*H a r) +
          (∑ a : Coord, (ePair r a l:ℂ)*H a s) +
          (∑ a : Coord, (ePair r s a:ℂ)*H a l))/6)) =
      ((∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
        ∑ a : Coord, (ePair a s l:ℂ)*H a r) +
       (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
        ∑ a : Coord, (ePair r a l:ℂ)*H a s) +
       (∑ r : Coord, ∑ s : Coord, (ePair r s k:ℂ)*
        ∑ a : Coord, (ePair r s a:ℂ)*H a l))/6 := by
    simp only [div_eq_mul_inv,← mul_assoc,mul_add,add_mul,
      Finset.sum_add_distrib,Finset.sum_mul]
    simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  rw [hsum,h₁,h₂,h₃]
  ring

end QutritWernerHolevo
