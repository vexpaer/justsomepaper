import QutritTraceNorm

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Weighted integer cross-slice contractions of the actual trace
coefficients. The factor 36 clears both Gram denominators. -/
def reCrossRaw (a b : Fin 8) : ℤ :=
  ∑ j : Fin 8,∑ k : Fin 8,
    (6/g j.val)*(6/g k.val)*hTraceReZ a j k*hTraceReZ b j k

def imCrossRaw (a b : Fin 8) : ℤ :=
  ∑ j : Fin 8,∑ k : Fin 8,
    (6/g j.val)*(6/g k.val)*hTraceImZ a j k*hTraceImZ b j k

theorem reCrossRaw_offdiag (a b : Fin 8) (h : a≠b) :
    reCrossRaw a b=0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | norm_num [reCrossRaw,hTraceReZ,Fin.sum_univ_succ,Fin.sum_univ_zero,br,bi,g]

theorem imCrossRaw_offdiag (a b : Fin 8) (h : a≠b) :
    imCrossRaw a b=0 := by
  fin_cases a <;> fin_cases b <;> first | contradiction | norm_num [imCrossRaw,hTraceImZ,Fin.sum_univ_succ,Fin.sum_univ_zero,br,bi,g]

theorem cross_weight_real (j : Fin 8) :
    ((6/g j.val:ℤ):ℝ)=6/(g j.val:ℝ) := by
  fin_cases j <;> norm_num [g]

theorem normTraceRe_cross_first (a b : Fin 8) :
    (∑ j : Fin 8,∑ k : Fin 8,normTraceRe a j k*normTraceRe b j k)=
      if a=b then 5/6 else 0 := by
  by_cases h : a=b
  · subst b
    simpa [pow_two] using normTraceRe_slice a
  · rw [if_neg h]
    have hz := congrArg (fun z : ℤ => (z:ℝ)) (reCrossRaw_offdiag a b h)
    unfold reCrossRaw at hz
    push_cast at hz
    simp_rw [cross_weight_real] at hz
    have he : (∑ j : Fin 8,∑ k : Fin 8,normTraceRe a j k*normTraceRe b j k)=
      (normWeight a*normWeight b/36)*
        (∑ j : Fin 8,∑ k : Fin 8,
          (6/(g j.val:ℝ))*(6/(g k.val:ℝ))*(hTraceReZ a j k:ℝ)*(hTraceReZ b j k:ℝ)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [normTraceRe_eq,normTraceRe_eq]
      calc
        _ = normWeight a*normWeight b*normWeight j^2*normWeight k^2*
          (hTraceReZ a j k:ℝ)*(hTraceReZ b j k:ℝ) := by ring
        _ = _ := by
          simp only [normWeight_sq,div_eq_mul_inv]
          ring
    rw [he,hz,mul_zero]

theorem normTraceIm_cross_first (a b : Fin 8) :
    (∑ j : Fin 8,∑ k : Fin 8,normTraceIm a j k*normTraceIm b j k)=
      if a=b then 3/2 else 0 := by
  by_cases h : a=b
  · subst b
    simpa [pow_two] using normTraceIm_slice a
  · rw [if_neg h]
    have hz := congrArg (fun z : ℤ => (z:ℝ)) (imCrossRaw_offdiag a b h)
    unfold imCrossRaw at hz
    push_cast at hz
    simp_rw [cross_weight_real] at hz
    have he : (∑ j : Fin 8,∑ k : Fin 8,normTraceIm a j k*normTraceIm b j k)=
      (normWeight a*normWeight b/36)*
        (∑ j : Fin 8,∑ k : Fin 8,
          (6/(g j.val:ℝ))*(6/(g k.val:ℝ))*(hTraceImZ a j k:ℝ)*(hTraceImZ b j k:ℝ)) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro k _
      rw [normTraceIm_eq,normTraceIm_eq]
      calc
        _ = normWeight a*normWeight b*normWeight j^2*normWeight k^2*
          (hTraceImZ a j k:ℝ)*(hTraceImZ b j k:ℝ) := by ring
        _ = _ := by
          simp only [normWeight_sq,div_eq_mul_inv]
          ring
    rw [he,hz,mul_zero]

end QutritWernerHolevo
