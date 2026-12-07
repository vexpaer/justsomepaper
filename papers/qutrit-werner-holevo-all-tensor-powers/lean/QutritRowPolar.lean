import QutritPhase
import QutritMonogamy
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

open scoped BigOperators Matrix InnerProductSpace
open MeasureTheory
namespace QutritWernerHolevo
set_option maxRecDepth 8192
set_option maxHeartbeats 0

/-- Every complex unit row is a row of an actual unitary matrix.
Extend a singleton orthonormal family, not a formal representation. -/
theorem unitary_extend_row (w : Fin 3 → ℂ) (hw : vecSq w=1) :
    ∃ V : U3, ∀ a : Fin 3, (V:U3Matrix) 0 a=w a := by
  let W : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 (star w)
  have hn : ‖W‖=1 := by
    have h := vecSq_l2 (star w)
    rw [vecSq_star,hw] at h
    change 1=‖W‖^2 at h
    nlinarith [norm_nonneg W]
  let v : Fin 3 → EuclideanSpace ℂ (Fin 3) := fun _ => W
  have hv : Orthonormal ℂ (({0}:Set (Fin 3)).domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i=j := Subtype.ext (i.property.trans j.property.symm)
    subst j
    simp [v,Set.domRestrict,inner_self_eq_norm_sq,hn]
  obtain ⟨B,hB⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℂ (EuclideanSpace ℂ (Fin 3))=Fintype.card (Fin 3))
  let C := (EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.toMatrix B
  have hC : C∈Matrix.unitaryGroup (Fin 3) ℂ :=
    (EuclideanSpace.basisFun (Fin 3) ℂ).toMatrix_orthonormalBasis_mem_unitary B
  let V : U3 := (⟨C,hC⟩:U3)⁻¹
  refine ⟨V,?_⟩
  intro a
  have h0 : B 0=W := hB 0 (by simp)
  change Cᴴ 0 a=w a
  change star (((EuclideanSpace.basisFun (Fin 3) ℂ).toBasis.repr (B 0)) a)=w a
  rw [h0,OrthonormalBasis.coe_toBasis_repr_apply,EuclideanSpace.basisFun_repr]
  change star (star (w a))=w a
  exact star_star _

theorem u3_entry_continuous (i j : Fin 3) : Continuous (fun U : U3 => (U:U3Matrix) i j) :=
  (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)

theorem u3_det_continuous : Continuous (fun U : U3 => (U:U3Matrix).det) := by
  have h : Continuous (fun U : U3 => (U:U3Matrix)) := continuous_subtype_val
  fun_prop

noncomputable def rowLinear (w : Fin 3 → ℂ) (U : U3) (a : Fin 3) : ℂ :=
  ∑ i : Fin 3, w i*(U:U3Matrix) i a

theorem rowLinear_continuous (w : Fin 3 → ℂ) (a : Fin 3) :
    Continuous (fun U : U3 => rowLinear w U a) := by
  unfold rowLinear
  exact continuous_finsetSum _ (fun i _ => continuous_const.mul (u3_entry_continuous i a))

noncomputable def twistLinearCubic (w : Fin 3 → ℂ) (U : U3) (a b c : Fin 3) : ℂ :=
  star (U:U3Matrix).det*rowLinear w U a*rowLinear w U b*rowLinear w U c

theorem twistLinearCubic_continuous (w : Fin 3 → ℂ) (a b c : Fin 3) :
    Continuous (fun U : U3 => twistLinearCubic w U a b c) :=
  (((u3_det_continuous.star.mul (rowLinear_continuous w a)).mul
    (rowLinear_continuous w b)).mul (rowLinear_continuous w c))

theorem twistLinearCubic_translate (V U : U3) (a b c : Fin 3) :
    twistLinearCubic (fun k => (V:U3Matrix) 0 k) U a b c =
      (V:U3Matrix).det*twistRowCubic (V*U) a b c := by
  have hd : star (V:U3Matrix).det*(V:U3Matrix).det=1 := by
    have h := congrArg Matrix.det (u3_right_unitary V)
    simpa [Matrix.det_mul,Matrix.det_conjTranspose] using h
  have he (i : Fin 3) :
      rowLinear (fun k => (V:U3Matrix) 0 k) U i = ((V*U:U3):U3Matrix) 0 i := rfl
  unfold twistLinearCubic twistRowCubic
  rw [he,he,he]
  have hdet : ((V*U:U3):U3Matrix).det=(V:U3Matrix).det*(U:U3Matrix).det := by
    change ((V:U3Matrix)*(U:U3Matrix)).det=_
    exact Matrix.det_mul _ _
  rw [hdet,star_mul]
  calc
    _ = (star (V:U3Matrix).det*(V:U3Matrix).det) *
      (star (U:U3Matrix).det*((V*U:U3):U3Matrix) 0 a*
        ((V*U:U3):U3Matrix) 0 b*((V*U:U3):U3Matrix) 0 c) := by rw [hd,one_mul]
    _ = _ := by ring

/-- Translation of Haar and expansion of the two remaining matrix
entries transfers the one-row phase cancellation to any unit row. -/
theorem twistUnitRow_quadratic_integral (w : Fin 3 → ℂ) (hw : vecSq w=1)
    (a b c i j p q : Fin 3) :
    (∫ U, twistLinearCubic w U a b c*star ((U:U3Matrix) i p)*(U:U3Matrix) j q ∂u3Haar)=0 := by
  obtain ⟨V,hV⟩ := unitary_extend_row w hw
  let f : U3 → ℂ := fun U => twistLinearCubic w U a b c*
      star ((U:U3Matrix) i p)*(U:U3Matrix) j q
  have hshift := integral_mul_left_eq_self f V⁻¹ (μ:=u3Haar)
  change (∫ U, f U ∂u3Haar)=0
  rw [← hshift]
  let H : (Fin 3 × Fin 3) → (Fin 3 × Fin 3) → ℂ := fun r s =>
    if r.2=p ∧ s.2=q then
      (V:U3Matrix).det*star (((V⁻¹:U3):U3Matrix) i r.1)*((V⁻¹:U3):U3Matrix) j s.1
    else 0
  have he : (fun U : U3 => f (V⁻¹*U))=fun U =>
      ∑ r : Fin 3 × Fin 3, ∑ s : Fin 3 × Fin 3,
        H r s*(twistRowCubic U a b c*star ((U:U3Matrix) r.1 r.2)*(U:U3Matrix) s.1 s.2) := by
    funext U
    have hw' : w=(fun k => (V:U3Matrix) 0 k) := funext fun k => (hV k).symm
    simp only [f,hw',twistLinearCubic_translate,mul_inv_cancel_left]
    have hm : ((V⁻¹*U:U3):U3Matrix)=((V⁻¹:U3):U3Matrix)*(U:U3Matrix) := rfl
    rw [hm]
    simp only [Matrix.mul_apply,star_sum,star_mul,Fintype.sum_prod_type,H]
    -- Sum only over the specified two columns.
    have hsum (r s : Fin 3) :
        (∑ u : Fin 3,∑ v : Fin 3,
          (if u=p ∧ v=q then (V:U3Matrix).det*star (((V⁻¹:U3):U3Matrix) i r)*
            ((V⁻¹:U3):U3Matrix) j s else 0)*
          (twistRowCubic U a b c*star ((U:U3Matrix) r u)*(U:U3Matrix) s v)) =
        (V:U3Matrix).det*star (((V⁻¹:U3):U3Matrix) i r)*
          ((V⁻¹:U3):U3Matrix) j s*
          (twistRowCubic U a b c*star ((U:U3Matrix) r p)*(U:U3Matrix) s q) := by
      simp [ite_mul,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
    simp only [Finset.mul_sum,Finset.sum_mul]
    calc
      _ = ∑ s : Fin 3,∑ r : Fin 3,
        (V:U3Matrix).det*star (((V⁻¹:U3):U3Matrix) i r)*
          ((V⁻¹:U3):U3Matrix) j s*
          (twistRowCubic U a b c*star ((U:U3Matrix) r p)*(U:U3Matrix) s q) := by
        apply Finset.sum_congr rfl
        intro s _
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = ∑ r : Fin 3,∑ s : Fin 3,
        (V:U3Matrix).det*star (((V⁻¹:U3):U3Matrix) i r)*
          ((V⁻¹:U3):U3Matrix) j s*
          (twistRowCubic U a b c*star ((U:U3Matrix) r p)*(U:U3Matrix) s q) := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl (fun s _ => (hsum r s).symm)
  rw [he]
  exact twistRowCubic_quadratic_sum_integral a b c H

theorem twistLinearCubic_scale (w : Fin 3 → ℂ) (r : ℂ) (U : U3) (a b c : Fin 3) :
    twistLinearCubic (fun k => r*w k) U a b c=r^3*twistLinearCubic w U a b c := by
  have he (a : Fin 3) : rowLinear (fun k => r*w k) U a=r*rowLinear w U a := by
    unfold rowLinear
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simp only [twistLinearCubic,he]
  ring

theorem twistLinearCubic_quadratic_integral (w : Fin 3 → ℂ)
    (a b c i j p q : Fin 3) :
    (∫ U, twistLinearCubic w U a b c*star ((U:U3Matrix) i p)*(U:U3Matrix) j q ∂u3Haar)=0 := by
  by_cases hw : vecSq w=0
  · rw [(vecSq_zero_iff w).mp hw]
    simp [twistLinearCubic,rowLinear]
  · have hp : 0<vecSq w := lt_of_le_of_ne (vecSq_nonneg w) (Ne.symm hw)
    let r := Real.sqrt (vecSq w)
    let v : Fin 3 → ℂ := fun k => (r⁻¹:ℝ)*w k
    have hr : r≠0 := ne_of_gt (Real.sqrt_pos.2 hp)
    have hv : vecSq v=1 := by
      change vecSq (fun k => (↑(r⁻¹):ℂ)*w k)=1
      rw [vecSq_scale_real,inv_pow]
      change (Real.sqrt (vecSq w)^2)⁻¹*vecSq w=1
      rw [Real.sq_sqrt hp.le,inv_mul_cancel₀ hw]
    have he : w=(fun k => (r:ℂ)*v k) := by
      funext k
      dsimp [v]
      have hrc : (r:ℂ)≠0 := by exact_mod_cast hr
      push_cast
      field_simp
    conv_lhs => rw [he]
    simp only [twistLinearCubic_scale, mul_assoc]
    rw [integral_const_mul]
    have h := twistUnitRow_quadratic_integral v hv a b c i j p q
    simp only [mul_assoc] at h
    rw [h,mul_zero]

end QutritWernerHolevo
