import QutritHermitian

open scoped BigOperators Matrix
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Integer trace coefficients in the rational Hermitian basis. -/
def hTraceReZ (i j k : Fin 8) : ℤ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    ((br i.val a.val b.val*br j.val b.val c.val-bi i.val a.val b.val*bi j.val b.val c.val)*br k.val c.val a.val-
    (br i.val a.val b.val*bi j.val b.val c.val+bi i.val a.val b.val*br j.val b.val c.val)*bi k.val c.val a.val)

def hTraceImZ (i j k : Fin 8) : ℤ :=
  ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
    ((br i.val a.val b.val*br j.val b.val c.val-bi i.val a.val b.val*bi j.val b.val c.val)*bi k.val c.val a.val+
    (br i.val a.val b.val*bi j.val b.val c.val+bi i.val a.val b.val*br j.val b.val c.val)*br k.val c.val a.val)

theorem hTraceReZ_eq (i j k : Fin 8) :
    (Matrix.trace (hermBasis i*hermBasis j*hermBasis k)).re=(hTraceReZ i j k:ℝ) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,hermBasis,
    hTraceReZ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im]
  push_cast
  ring

theorem hTraceImZ_eq (i j k : Fin 8) :
    (Matrix.trace (hermBasis i*hermBasis j*hermBasis k)).im=(hTraceImZ i j k:ℝ) := by
  simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_three,hermBasis,
    hTraceImZ,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im]
  push_cast
  ring

noncomputable def normWeight (i : Fin 8) : ℝ :=
  (Real.sqrt (g i.val:ℝ))⁻¹

theorem normWeight_sq (i : Fin 8) : normWeight i^2=(g i.val:ℝ)⁻¹ := by
  unfold normWeight
  rw [inv_pow,Real.sq_sqrt (hermWeight_pos i).le]

theorem normalizedTrace_eq (i j k : Fin 8) :
    Matrix.trace (orthoHerm i*orthoHerm j*orthoHerm k)=
      (↑(normWeight i*normWeight j*normWeight k):ℂ)*
      Matrix.trace (hermBasis i*hermBasis j*hermBasis k) := by
  unfold orthoHerm normWeight
  simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,Complex.ofReal_mul]
  simp only [mul_comm, mul_left_comm, mul_assoc]
  rfl

noncomputable def normTraceRe (i j k : Fin 8) : ℝ :=
  (Matrix.trace (orthoHerm i*orthoHerm j*orthoHerm k)).re
noncomputable def normTraceIm (i j k : Fin 8) : ℝ :=
  (Matrix.trace (orthoHerm i*orthoHerm j*orthoHerm k)).im

theorem normTraceRe_eq (i j k : Fin 8) :
    normTraceRe i j k=normWeight i*normWeight j*normWeight k*(hTraceReZ i j k:ℝ) := by
  unfold normTraceRe
  rw [normalizedTrace_eq,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero,hTraceReZ_eq]

theorem normTraceIm_eq (i j k : Fin 8) :
    normTraceIm i j k=normWeight i*normWeight j*normWeight k*(hTraceImZ i j k:ℝ) := by
  unfold normTraceIm
  rw [normalizedTrace_eq,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,hTraceImZ_eq]

/-- Rational certificates for the normalization of the two actual
trace-cycle invariants, one slice at a time. -/
def reSliceQ (i : Fin 8) : ℚ :=
  ∑ j : Fin 8, ∑ k : Fin 8, (hTraceReZ i j k:ℚ)^2 /
    ((g i.val:ℚ)*(g j.val:ℚ)*(g k.val:ℚ))

def imSliceQ (i : Fin 8) : ℚ :=
  ∑ j : Fin 8, ∑ k : Fin 8, (hTraceImZ i j k:ℚ)^2 /
    ((g i.val:ℚ)*(g j.val:ℚ)*(g k.val:ℚ))

def crossSliceQ (i : Fin 8) : ℚ :=
  ∑ j : Fin 8, ∑ k : Fin 8, (hTraceReZ i j k:ℚ)*(hTraceImZ i j k:ℚ) /
    ((g i.val:ℚ)*(g j.val:ℚ)*(g k.val:ℚ))

theorem reSlice_certificate (i : Fin 8) : reSliceQ i=5/6 := by
  fin_cases i <;> norm_num [reSliceQ,imSliceQ,crossSliceQ,hTraceReZ,hTraceImZ,Fin.sum_univ_succ,Fin.sum_univ_zero,br,bi,g]
theorem imSlice_certificate (i : Fin 8) : imSliceQ i=3/2 := by
  fin_cases i <;> norm_num [reSliceQ,imSliceQ,crossSliceQ,hTraceReZ,hTraceImZ,Fin.sum_univ_succ,Fin.sum_univ_zero,br,bi,g]
theorem crossSlice_certificate (i : Fin 8) : crossSliceQ i=0 := by
  fin_cases i <;> norm_num [reSliceQ,imSliceQ,crossSliceQ,hTraceReZ,hTraceImZ,Fin.sum_univ_succ,Fin.sum_univ_zero,br,bi,g]

theorem normTraceRe_sq (i j k : Fin 8) :
    normTraceRe i j k^2 = (hTraceReZ i j k:ℝ)^2 /
      ((g i.val:ℝ)*(g j.val:ℝ)*(g k.val:ℝ)) := by
  rw [normTraceRe_eq]
  simp only [mul_pow,normWeight_sq,div_eq_mul_inv,mul_inv_rev]
  ring

theorem normTraceIm_sq (i j k : Fin 8) :
    normTraceIm i j k^2 = (hTraceImZ i j k:ℝ)^2 /
      ((g i.val:ℝ)*(g j.val:ℝ)*(g k.val:ℝ)) := by
  rw [normTraceIm_eq]
  simp only [mul_pow,normWeight_sq,div_eq_mul_inv,mul_inv_rev]
  ring

theorem normTrace_cross (i j k : Fin 8) :
    normTraceRe i j k*normTraceIm i j k =
      (hTraceReZ i j k:ℝ)*(hTraceImZ i j k:ℝ) /
      ((g i.val:ℝ)*(g j.val:ℝ)*(g k.val:ℝ)) := by
  rw [normTraceRe_eq,normTraceIm_eq]
  calc
    _ = normWeight i^2*normWeight j^2*normWeight k^2*
      ((hTraceReZ i j k:ℝ)*(hTraceImZ i j k:ℝ)) := by ring
    _ = _ := by simp only [normWeight_sq,div_eq_mul_inv,mul_inv_rev]; ring

theorem normTraceRe_slice (i : Fin 8) :
    (∑ j : Fin 8,∑ k : Fin 8,normTraceRe i j k^2)=5/6 := by
  simp_rw [normTraceRe_sq]
  have h := congrArg (fun q : ℚ => (q:ℝ)) (reSlice_certificate i)
  push_cast [reSliceQ] at h
  exact h

theorem normTraceIm_slice (i : Fin 8) :
    (∑ j : Fin 8,∑ k : Fin 8,normTraceIm i j k^2)=3/2 := by
  simp_rw [normTraceIm_sq]
  have h := congrArg (fun q : ℚ => (q:ℝ)) (imSlice_certificate i)
  push_cast [imSliceQ] at h
  exact h

theorem normTrace_cross_slice (i : Fin 8) :
    (∑ j : Fin 8,∑ k : Fin 8,normTraceRe i j k*normTraceIm i j k)=0 := by
  simp_rw [normTrace_cross]
  have h := congrArg (fun q : ℚ => (q:ℝ)) (crossSlice_certificate i)
  push_cast [crossSliceQ] at h
  exact h

theorem normTraceRe_total :
    (∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,normTraceRe i j k^2)=20/3 := by
  simp only [normTraceRe_slice,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem normTraceIm_total :
    (∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,normTraceIm i j k^2)=12 := by
  simp only [normTraceIm_slice,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

theorem normTrace_cross_total :
    (∑ i : Fin 8,∑ j : Fin 8,∑ k : Fin 8,normTraceRe i j k*normTraceIm i j k)=0 := by
  simp [normTrace_cross_slice]

end QutritWernerHolevo
