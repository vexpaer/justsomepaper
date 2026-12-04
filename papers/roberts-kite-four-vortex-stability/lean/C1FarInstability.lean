module

public import C1ReciprocalParts
public import C1QuarticInstability
public import C1Global
public import C1ComplexBlocks

@[expose] public section

namespace KiteDynamics

open Set

/-- The complete reciprocal portion of C1 has a positive-real-part
eigenvalue on the fixed-impulse section. The physical chart excludes only
the limiting point at t=0, not the zero-impulse configuration. -/
theorem c1_far_reciprocal_linear_instability {t l : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0) :
    ∃ z : ℂ, 0 < z.re ∧ ((Matrix.charpoly
      (c1PhysicalMatrix (1/t) l : Matrix (Fin 4) (Fin 4) ℝ)).map Complex.ofRealHom).IsRoot z := by
  apply c1_reciprocal_positive_real_root ht0 ht1 hl hroot
  apply C1ReciprocalCert.fullCover.sound ?_ ?_ ?_ hl hroot
  · norm_num [Set.mem_Icc]
  · norm_num [Set.mem_Icc]
  · constructor
    · simpa using ht0.le
    · simpa using ht1

/-- The bounded chart has the same instability on the high-ordinate side
of its unique discriminant-zero configuration. -/
theorem c1_bounded_post_collision_linear_instability {k l k₀ l₀ : ℝ}
    (hl : l ∈ c1L) (hl₀ : l₀ ∈ c1L) (hk : k ∈ c1K) (hk₀ : k₀ ∈ c1K)
    (hF : kiteCurve k l = 0) (hF₀ : kiteCurve k₀ l₀ = 0)
    (hzero : c1ReducedDiscriminant k₀ l₀ = 0) (hgt : l₀ < l) :
    ∃ z : ℂ, 0 < z.re ∧ ((Matrix.charpoly
      (c1PhysicalMatrix k l : Matrix (Fin 4) (Fin 4) ℝ)).map Complex.ofRealHom).IsRoot z := by
  have hd := (c1_discriminant_signs_on_window hl hl₀ hk hk₀ hF hF₀ hzero).2.mpr hgt
  rw [c1_discriminant_identity] at hd
  obtain ⟨z,hz,hq⟩ := even_quartic_right_half_plane (Or.inr hd)
  refine ⟨z,hz,?_⟩
  rw [c1_physical_charpoly hk hl]
  simpa [Polynomial.IsRoot] using hq

/-- Beyond the bounded C1 collision, the characteristic instability is
realized by an actual nonlinear trajectory leaving the rigid orbit. -/
theorem c1_bounded_post_collision_escape {k l k₀ l₀ : ℝ}
    (hl : l ∈ c1L) (hl₀ : l₀ ∈ c1L) (hk : k ∈ c1K) (hk₀ : k₀ ∈ c1K)
    (hF : kiteCurve k l = 0) (hF₀ : kiteCurve k₀ l₀ = 0)
    (hzero : c1ReducedDiscriminant k₀ l₀ = 0) (hgt : l₀ < l) :
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations (kiteCirculation k l)) z t ∧
        centeredAngularImpulse (fourCirculations (kiteCirculation k l)) (z t) =
          centeredAngularImpulse (fourCirculations (kiteCirculation k l)) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  have hd := (c1_discriminant_signs_on_window hl hl₀ hk hk₀ hF hF₀ hzero).2.mpr hgt
  rw [c1_discriminant_identity] at hd
  exact c1_bounded_orbital_escape_of_neg_discr hk hl hF hd

/-- The unique reciprocal configuration with circulation m=-1 (hence
zero angular impulse) is not omitted by the reciprocal spectral test. -/
theorem c1_zero_impulse_positive_real_root :
    ∃ t l : ℝ, t ∈ Set.Ioo 0 (527/1000) ∧ reciprocalCurve t l = 0 ∧
      reciprocalCirculation t l = -1 ∧
      ∃ z : ℂ, 0 < z.re ∧ ((Matrix.charpoly
        (c1PhysicalMatrix (1/t) l : Matrix (Fin 4) (Fin 4) ℝ)).map Complex.ofRealHom).IsRoot z := by
  obtain ⟨t,l,ht,hl,hroot,hm,_⟩ := reciprocalCurve_unique_m_neg_one
  exact ⟨t,l,ht,hroot,hm,c1_far_reciprocal_linear_instability ht.1 ht.2.le hl.1 hroot⟩

end KiteDynamics
