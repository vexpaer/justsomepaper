import QutritResidual
import QutritCalEval
import QutritHaarLower
import QutritSharpHaar

open scoped BigOperators Matrix
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem adjTest_first (H : R8Matrix) :
    (∫ U : U3,adjTest H U ∂u3Haar)=0 := by
  unfold adjTest
  rw [integral_real_finSum u3Haar]
  · apply Finset.sum_eq_zero
    intro i _
    rw [integral_real_finSum u3Haar]
    · apply Finset.sum_eq_zero
      intro j _
      rw [integral_const_mul,actual_adjoint_first_moment,mul_zero]
    · intro j _
      exact (adjRep_integrable i j).const_mul _
  · intro i _
    exact integrable_real_finSum u3Haar _ _ (fun j _ => (adjRep_integrable i j).const_mul _)

theorem adjTest_second (H : R8Matrix) :
    (∫ U : U3,adjTest H U^2 ∂u3Haar)=frobSq H/8 := by
  let K := fun (p q : Fin 8 × Fin 8) (U : U3) =>
    H p.1 p.2*H q.1 q.2*(adjRep U p.1 p.2*adjRep U q.1 q.2)
  have he : (fun U : U3 => adjTest H U^2)=fun U =>
      ∑ p : Fin 8 × Fin 8,∑ q : Fin 8 × Fin 8,K p q U := by
    funext U
    unfold adjTest
    simp only [pow_two,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro l _
    dsimp [K]
    ring
  have hi (p q : Fin 8 × Fin 8) : Integrable (K p q) u3Haar :=
    u3Haar_integrable_continuous _ (continuous_const.mul
      ((adjEntry_continuous p.1 p.2).mul (adjEntry_continuous q.1 q.2)))
  rw [he,integral_real_finSum u3Haar]
  · have h (p : Fin 8 × Fin 8) :
        (∫ U : U3,∑ q : Fin 8 × Fin 8,K p q U ∂u3Haar)=H p.1 p.2^2/8 := by
      rw [integral_real_finSum u3Haar]
      · have hk (q : Fin 8 × Fin 8) :
            (∫ U : U3,K p q U ∂u3Haar)=if p=q then H p.1 p.2^2/8 else 0 := by
          unfold K
          rw [integral_const_mul,actual_adjoint_second_entry]
          rcases p with ⟨i,j⟩
          rcases q with ⟨k,l⟩
          by_cases he : i=k <;> by_cases hf : j=l <;>
            simp [he,hf,pow_two] <;> ring
        simp_rw [hk]
        simp
      · exact fun q _ => hi p q
    simp_rw [h]
    simp only [div_eq_mul_inv,← Finset.sum_mul,Fintype.sum_prod_type,frobSq]
  · intro p _
    exact integrable_real_finSum u3Haar _ _ (fun q _ => hi p q)

theorem calEval_continuous (T : CubicCoeffs) :
    Continuous (fun V : U3 => calEval T V) := by
  unfold calEval calVec
  apply continuous_finsetSum
  intro r _
  apply continuous_finsetSum
  intro s _
  apply continuous_finsetSum
  intro t _
  exact (((continuous_const.mul (u3_entry_continuous r.1 r.2)).mul
    (u3_entry_continuous s.1 s.2)).mul (u3_entry_continuous t.1 t.2))

theorem calQuadratic_continuous (H : CoordMatrix) :
    Continuous (fun V : U3 => calQuadratic H V) := by
  unfold calQuadratic calVec
  apply continuous_finsetSum
  intro a _
  apply continuous_finsetSum
  intro r _
  exact (((u3_entry_continuous a.1 a.2).star.mul continuous_const).mul
    (u3_entry_continuous r.1 r.2))

noncomputable def twistedCubic (T : CubicCoeffs) (V : U3) : ℂ :=
  star (V:U3Matrix).det*calEval T V

theorem twistedCubic_continuous (T : CubicCoeffs) : Continuous (twistedCubic T) :=
  u3_det_continuous.star.mul (calEval_continuous T)

theorem twistedCubic_entry_orthogonal (T : CubicCoeffs)
    (hT : CubicSymmetric T) (hM : cubicContract T=0)
    (i j p q : Fin 3) :
    (∫ V : U3,twistedCubic T V*star ((V:U3Matrix) i p)*(V:U3Matrix) j q ∂u3Haar)=0 := by
  exact cubic_kernel_quadratic_integral T hT hM i j p q

theorem twistedCubic_mean_zero (T : CubicCoeffs)
    (hT : CubicSymmetric T) (hM : cubicContract T=0) :
    (∫ V : U3,twistedCubic T V ∂u3Haar)=0 := by
  have hrow (V : U3) :
      (∑ a : Fin 3,star ((V:U3Matrix) 0 a)*(V:U3Matrix) 0 a)=1 := by
    have h := congrArg (fun M : U3Matrix => M 0 0) (u3_left_unitary V)
    change (∑ a : Fin 3,(V:U3Matrix) 0 a*star ((V:U3Matrix) 0 a))=(1:U3Matrix) 0 0 at h
    simpa only [mul_comm,Matrix.one_apply_eq] using h
  have he : twistedCubic T=fun V : U3 =>
      ∑ a : Fin 3,twistedCubic T V*star ((V:U3Matrix) 0 a)*(V:U3Matrix) 0 a := by
    funext V
    calc
      _ = twistedCubic T V*(∑ a : Fin 3,star ((V:U3Matrix) 0 a)*(V:U3Matrix) 0 a) := by rw [hrow,mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ring
  rw [he,integral_finsetSum]
  · exact Finset.sum_eq_zero (fun a _ => twistedCubic_entry_orthogonal T hT hM 0 0 a a)
  · intro a _
    exact (((twistedCubic_continuous T).mul (u3_entry_continuous 0 a).star).mul
      (u3_entry_continuous 0 a)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem twistedCubic_quadratic_zero (T : CubicCoeffs)
    (hT : CubicSymmetric T) (hM : cubicContract T=0) (H : CoordMatrix) :
    (∫ V : U3,twistedCubic T V*calQuadratic H V ∂u3Haar)=0 := by
  have he : (fun V : U3 => twistedCubic T V*calQuadratic H V)=fun V =>
      ∑ a : Coord,∑ r : Coord,H a r*(twistedCubic T V*
        star ((V:U3Matrix) a.1 a.2)*(V:U3Matrix) r.1 r.2) := by
    funext V
    unfold calQuadratic calVec
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro r _
    ring
  have hi (a r : Coord) : Integrable (fun V : U3 =>
      H a r*(twistedCubic T V*star ((V:U3Matrix) a.1 a.2)*(V:U3Matrix) r.1 r.2)) u3Haar :=
    (continuous_const.mul (((twistedCubic_continuous T).mul
      (u3_entry_continuous a.1 a.2).star).mul (u3_entry_continuous r.1 r.2))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [he,integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro a _
    rw [integral_finsetSum]
    · apply Finset.sum_eq_zero
      intro r _
      rw [integral_const_mul]
      exact mul_eq_zero_of_right _ (twistedCubic_entry_orthogonal T hT hM a.1 r.1 a.2 r.2)
    · exact fun r _ => hi a r
  · intro a _
    exact integrable_finsetSum _ (fun r _ => hi a r)

theorem calResidual_real_mean (T : CubicCoeffs)
    (hT : CubicSymmetric T) (hM : cubicContract T=0) (s : ℂ) :
    (∫ V : U3,(s*twistedCubic T V).re ∂u3Haar)=0 := by
  have hi : Integrable (fun V : U3 => s*twistedCubic T V) u3Haar :=
    (continuous_const.mul (twistedCubic_continuous T)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [show (∫ V : U3,(s*twistedCubic T V).re ∂u3Haar)=
    (∫ V : U3,s*twistedCubic T V ∂u3Haar).re from integral_re hi]
  rw [integral_const_mul,twistedCubic_mean_zero T hT hM,mul_zero,Complex.zero_re]

theorem calResidual_real_mixed (T : CubicCoeffs)
    (hT : CubicSymmetric T) (hM : cubicContract T=0) (H : CoordMatrix) (s : ℂ)
    (hreal : ∀ V : U3,calQuadratic H V=((calQuadratic H V).re:ℂ)) :
    (∫ V : U3,(calQuadratic H V).re*(s*twistedCubic T V).re ∂u3Haar)=0 := by
  have hi : Integrable (fun V : U3 => s*(twistedCubic T V*calQuadratic H V)) u3Haar :=
    (continuous_const.mul ((twistedCubic_continuous T).mul (calQuadratic_continuous H))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have he : (fun V : U3 => (calQuadratic H V).re*(s*twistedCubic T V).re)=
      fun V : U3 => (s*(twistedCubic T V*calQuadratic H V)).re := by
    funext V
    rw [← mul_assoc,hreal V]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    ring
  rw [he,show (∫ V : U3,(s*(twistedCubic T V*calQuadratic H V)).re ∂u3Haar)=
    (∫ V : U3,s*(twistedCubic T V*calQuadratic H V) ∂u3Haar).re from integral_re hi]
  rw [integral_const_mul,twistedCubic_quadratic_zero T hT hM H,mul_zero,Complex.zero_re]

end QutritWernerHolevo
