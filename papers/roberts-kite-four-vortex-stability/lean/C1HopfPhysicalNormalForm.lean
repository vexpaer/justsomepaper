module

public import C1HopfQuarticSign
public import C1HopfCanonicalEnergy
public import C1HopfPhysicalHomological

@[expose] public section

namespace KiteDynamics
open MvPolynomial Matrix MeasureTheory intervalIntegral
open scoped Real Topology

/-- The physical endpoint admits an analytic symplectic cubic elimination
and a real Darboux basis. In this basis the actual quadratic part has
positive unit kinetic term and the quartic has positive radial coefficient
on the zero-momentum plane, computed by angular averaging.
This does not assert nonlinear stability of the exact flow. -/
theorem c1_hopf_physical_normalized_positive_quartic :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ hopfWindowL.contains l ∧ kiteCurve k l = 0 ∧
      let m := kiteCirculation k l
      let s := c1ReducedTrace k l / 2
      let H := c1EnergyHomogeneous m k l
      0 < s ∧ ∃ χ : C1Poly, χ.IsHomogeneous 3 ∧
      ∃ Φ : C1Phase → C1Phase, Φ 0 = 0 ∧ AnalyticAt ℝ Φ 0 ∧
        fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ C1Phase ∧
        (∀ᶠ z in 𝓝 (0 : C1Phase), ∀ u v : C1Phase,
          c1SectionTwoForm m (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) = c1SectionTwoForm m u v) ∧
        let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
        C1ScalarOrder (fun x => c1SectionEnergy m k l (Φ x) -
          (eval x (H 0) + eval x (H 2) + eval x Q)) 5 ∧
        ∃ L : C1Phase ≃ₗ[ℝ] C1Phase,
          (∀ u v : C1Phase, c1SectionTwoForm m (L u) (L v) =
            u 0*v 2 + u 1*v 3 - u 2*v 0 - u 3*v 1) ∧
          (∀ u : C1Phase, eval (L u) (H 2) =
            ((u 2)^2+(u 3)^2)/2 + Real.sqrt s*(u 0*u 3-u 1*u 2)) ∧
          (∀ u : C1Phase, c1PhysicalMatrix k l *ᵥ L u =
            L ![u 2 - Real.sqrt s*u 1,u 3 + Real.sqrt s*u 0,
              -Real.sqrt s*u 3,Real.sqrt s*u 2]) ∧
          0 < (∫ t in 0..2*π, eval (L (c1HopfUnitCircle t)) Q)/(2*π) ∧
          ∃ G R : C1Poly, G.IsHomogeneous 4 ∧ R.IsHomogeneous 4 ∧
            c1Homological (c1HopfNormalizedMatrix (Real.sqrt s)) G =
              c1HopfLinearPullback L.toLinearMap Q-R ∧
            c1HopfRotationD ℝ R = 0 ∧
            0 < (∫ t in 0..2*π, eval (c1HopfUnitCircle t) R)/(2*π) ∧
            0 < eval (![1,0,0,0] : C1Phase) R := by
  obtain ⟨k,l,hk,hl,hwin,hF,hs,hc,hα,χ,hχ,_,_,Φ,hΦ0,hΦa,hΦd,hΦs,hrem,hpos⟩ :=
    c1_hopf_physical_positive_quartic
  let m := kiteCirculation k l
  let s := c1ReducedTrace k l / 2
  let A : C1RealMatrix := c1PhysicalMatrix k l
  let e := c1Basis 0
  let v := c1HopfNilpotent A s *ᵥ e
  let w := A *ᵥ v
  let α := c1SectionTwoForm m v e
  let x₁ := (Real.sqrt α)⁻¹ • v
  let x₂ := ((Real.sqrt α)*Real.sqrt s)⁻¹ • w
  let H := c1EnergyHomogeneous m k l
  let Q := H 4 + C (1/2) * c1Bracket m (H 3) χ
  have hm := c1_hopf_physical_circulation_bracket hk hwin hF
  have hm₃ : m+3 ≠ 0 := by
    dsimp [m]
    linarith only [hm.1]
  have hm₀ : m ≠ 0 := by
    dsimp [m]
    linarith only [hm.2]
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  obtain ⟨y₁,y₂,hxx,hyy,hxx₁,hxx₂,hxy,hyx,hd₁,hd₂,hd₃,hd₄⟩ :=
    c1_hopf_normalized_frame hs (c1_physical_matrix_skew hz hm₃ hm₀) hc e hα
  change c1SectionTwoForm m x₁ x₂ = 0 at hxx
  change c1SectionTwoForm m x₁ y₁ = 1 at hxx₁
  change c1SectionTwoForm m x₂ y₂ = 1 at hxx₂
  change c1SectionTwoForm m x₁ y₂ = 0 at hxy
  change c1SectionTwoForm m x₂ y₁ = 0 at hyx
  let L := LinearEquiv.ofBijective (c1HopfCoordinateMap x₁ x₂ y₁ y₂)
    (c1_hopf_coordinate_map_bijective m x₁ x₂ y₁ y₂ hxx hyy hxx₁ hxx₂ hxy hyx)
  have hH (n : ℕ) : (H n).IsHomogeneous n := c1_energy_component_homogeneous m k l n
  have hbr : (c1Bracket m (H 3) χ).IsHomogeneous 4 := c1_bracket_homogeneous (hH 3) hχ
  have hQ : Q.IsHomogeneous 4 :=
    (hH 4).add (by simpa using (isHomogeneous_C (σ := Fin 4) (1/2:ℝ)).mul hbr)
  refine ⟨k,l,hk,hl,hwin,hF,hs,χ,hχ,Φ,hΦ0,hΦa,hΦd,hΦs,hrem,L,?_,?_,?_,?_⟩
  · intro u z
    exact c1_hopf_coordinates_symplectic m x₁ x₂ y₁ y₂ hxx hyy hxx₁ hxx₂ hxy hyx
      (u 0) (u 1) (u 2) (u 3) (z 0) (z 1) (z 2) (z 3)
  · intro u
    exact c1_hopf_quadratic_in_normalized_coordinates hz hm₃ hm₀ hxx hyy hxx₁ hxx₂ hxy hyx
      hd₁ hd₂ hd₃ hd₄ (u 0) (u 1) (u 2) (u 3)
  · intro u
    have hd := c1_hopf_coordinates_dynamics hd₁ hd₂ hd₃ hd₄ (u 0) (u 1) (u 2) (u 3)
    change A *ᵥ c1HopfCoordinateMap x₁ x₂ y₁ y₂ u =
      c1HopfCoordinateMap x₁ x₂ y₁ y₂ ![u 2 - Real.sqrt s*u 1,u 3 + Real.sqrt s*u 0,
        -Real.sqrt s*u 3,Real.sqrt s*u 2]
    change A *ᵥ c1HopfCoordinates x₁ x₂ y₁ y₂ (u 0) (u 1) (u 2) (u 3) =
      c1HopfCoordinates x₁ x₂ y₁ y₂ (u 2 - Real.sqrt s*u 1) (u 3 + Real.sqrt s*u 0)
        (-Real.sqrt s*u 3) (Real.sqrt s*u 2) at hd
    simpa [c1HopfCoordinateMap] using hd
  · have hQpos : 0 < (∫ t in 0..2*π, eval (L (c1HopfUnitCircle t)) Q)/(2*π) := by
      have hp := c1_hopf_positive_normalized_mean hs hα v w hQ hpos
      change 0 < (∫ t in 0..2*π, eval
        (c1HopfCoordinates x₁ x₂ y₁ y₂ (![Real.cos t,Real.sin t,0,0] (0:Fin 4))
          (![Real.cos t,Real.sin t,0,0] (1:Fin 4))
          (![Real.cos t,Real.sin t,0,0] (2:Fin 4))
          (![Real.cos t,Real.sin t,0,0] (3:Fin 4))) Q)/(2*π)
      change 0 < (∫ t in 0..2*π, eval
        (c1HopfCoordinates x₁ x₂ 0 0 (Real.cos t) (Real.sin t) 0 0) Q)/(2*π) at hp
      simpa [c1HopfCoordinates] using hp
    obtain ⟨G,R,hG,hR,hGR,hrot,hm⟩ := c1_hopf_positive_resonant_pullback (Real.sqrt s)
      (Real.sqrt_pos.mpr hs).ne' L.toLinearMap hQ hQpos
    exact ⟨hQpos,G,R,hG,hR,hGR,hrot,hm,(c1_hopf_resonant_mean_eq_value hrot) ▸ hm⟩

end KiteDynamics
