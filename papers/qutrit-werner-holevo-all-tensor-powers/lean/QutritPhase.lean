import QutritUnitary

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 4096
set_option maxHeartbeats 0

noncomputable def rowPhase (i : Fin 3) : ℂ :=
  if i=0 then Complex.I else 1

noncomputable def rowPhaseUnit : U3 :=
  ⟨Matrix.diagonal rowPhase, by
    apply Matrix.mem_unitaryGroup_iff.mpr
    change Matrix.diagonal rowPhase*(Matrix.diagonal rowPhase)ᴴ=1
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal,
        Matrix.one_apply,Fin.sum_univ_three,rowPhase,Complex.star_def,Complex.I_mul_I]⟩

theorem rowPhase_det : (rowPhaseUnit:U3Matrix).det=Complex.I := by
  change (Matrix.diagonal rowPhase).det=Complex.I
  rw [Matrix.det_diagonal]
  norm_num [Fin.prod_univ_three,rowPhase]

theorem rowPhase_mul_entry (U : U3) (i a : Fin 3) :
    ((rowPhaseUnit*U:U3):U3Matrix) i a=rowPhase i*(U:U3Matrix) i a := by
  change (Matrix.diagonal rowPhase*(U:U3Matrix)) i a=_
  simp [Matrix.diagonal_mul]

noncomputable def twistRowCubic (U : U3) (a b c : Fin 3) : ℂ :=
  star (Matrix.det (U:U3Matrix))*(U:U3Matrix) 0 a*(U:U3Matrix) 0 b*(U:U3Matrix) 0 c

theorem twistRowCubic_phase (U : U3) (a b c : Fin 3) :
    twistRowCubic (rowPhaseUnit*U) a b c= -twistRowCubic U a b c := by
  unfold twistRowCubic
  have hd : (((rowPhaseUnit*U:U3):U3Matrix)).det =
      Complex.I*(U:U3Matrix).det := by
    change ((rowPhaseUnit:U3Matrix)*(U:U3Matrix)).det=_
    rw [Matrix.det_mul,rowPhase_det]
  rw [hd,rowPhase_mul_entry,rowPhase_mul_entry,rowPhase_mul_entry]
  simp only [rowPhase,if_pos rfl,star_mul,Complex.star_def,Complex.conj_I]
  simp only [ite_true]
  ring_nf
  rw [show Complex.I^4=1 by calc
    Complex.I^4=(Complex.I^2)^2 := by ring
    _=1 := by rw [Complex.I_sq]; norm_num]
  ring

/-- Left Haar invariance and a nontrivial phase force a complex
matrix coefficient's integral to vanish. -/
theorem u3_phase_integral_zero (f : U3 → ℂ) (V : U3) (r : ℂ)
    (hr : r≠1) (hf : ∀ U, f (V*U)=r*f U) :
    (∫ U, f U ∂u3Haar)=0 := by
  have h := integral_mul_left_eq_self f V (μ:=u3Haar)
  have he : (fun U : U3 => f (V*U))=fun U => r*f U := funext hf
  rw [he,integral_const_mul] at h
  let z := ∫ U, f U ∂u3Haar
  change r*z=z at h
  have hh : (r-1)*z=0 := by linear_combination h
  exact (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr hr)

/-- The determinant-twisted cube of one row is Haar-orthogonal
to constants. -/
theorem twistRowCubic_integral (a b c : Fin 3) :
    (∫ U, twistRowCubic U a b c ∂u3Haar)=0 := by
  apply u3_phase_integral_zero _ rowPhaseUnit (-1:ℂ) (by norm_num)
  intro U
  rw [twistRowCubic_phase]
  ring

/-- The same row cube is Haar-orthogonal to every entry of U ⊗ U*.
No representation decomposition or Schur-orthogonality assumption. -/
theorem twistRowCubic_quadratic_integral (a b c i j p q : Fin 3) :
    (∫ U, twistRowCubic U a b c*star ((U:U3Matrix) i p)*(U:U3Matrix) j q ∂u3Haar)=0 := by
  let r : ℂ := -star (rowPhase i)*rowPhase j
  have hr : r≠1 := by
    fin_cases i <;> fin_cases j <;>
      norm_num [r,rowPhase,Complex.star_def,Complex.I_mul_I,Complex.ext_iff]
  apply u3_phase_integral_zero _ rowPhaseUnit r hr
  intro U
  simp only [twistRowCubic_phase,rowPhase_mul_entry,star_mul]
  dsimp [r]
  ring

/-- Linear combinations of arbitrary quadratic matrix coefficients
are likewise orthogonal to a determinant-twisted one-row cube. -/
theorem twistRowCubic_quadratic_sum_integral (a b c : Fin 3)
    (H : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ) :
    (∫ U, ∑ r : Fin 3 × Fin 3, ∑ s : Fin 3 × Fin 3,
      H r s*(twistRowCubic U a b c*star ((U:U3Matrix) r.1 r.2)*(U:U3Matrix) s.1 s.2)
      ∂u3Haar)=0 := by
  have hcont (r s : Fin 3 × Fin 3) : Continuous (fun U : U3 =>
      H r s*(twistRowCubic U a b c*star ((U:U3Matrix) r.1 r.2)*(U:U3Matrix) s.1 s.2)) := by
    have hU : Continuous (fun U : U3 => (U:U3Matrix)) := continuous_subtype_val
    have he (i j : Fin 3) : Continuous (fun U : U3 => (U:U3Matrix) i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hU)
    have hd : Continuous (fun U : U3 => Matrix.det (U:U3Matrix)) := by fun_prop
    unfold twistRowCubic
    exact continuous_const.mul ((((hd.star.mul (he 0 a)).mul (he 0 b)).mul (he 0 c)).mul (he r.1 r.2).star |>.mul (he s.1 s.2))
  have hint (r s : Fin 3 × Fin 3) : Integrable (fun U : U3 =>
      H r s*(twistRowCubic U a b c*star ((U:U3Matrix) r.1 r.2)*(U:U3Matrix) s.1 s.2)) u3Haar :=
    (hcont r s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro r _
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro s _
      rw [integral_const_mul,twistRowCubic_quadratic_integral,mul_zero]
    · exact fun s _ => hint r s
  · intro r _
    exact integrable_finsetSum _ (fun s _ => hint r s)

end QutritWernerHolevo
