module

public import C1PoissonBracket
public import C1CubicWindow

@[expose] public section

namespace KiteDynamics

open MvPolynomial

noncomputable section

theorem c1_bracket_neg_left (m : ℝ) (P Q : C1Poly) :
    c1Bracket m (-P) Q = -c1Bracket m P Q := by
  simp [c1Bracket,Finset.sum_neg_distrib]

/-- Terms of degrees two through four of the *formal* Lie transform with
generator `χ`. Constant terms do not affect the bracket; the linear term
vanishes at the reference equilibrium. This definition is polynomial and
does not assert existence or symplecticity of a time-one map. -/
def c1TruncatedLie (m : ℝ) (H₂ H₃ H₄ χ : C1Poly) : C1Poly :=
  H₂ + (H₃ + c1Bracket m H₂ χ) +
    (H₄ + c1Bracket m H₃ χ + C (1/2) * c1Bracket m (c1Bracket m H₂ χ) χ)

theorem c1_truncated_lie_cubic_elimination {m : ℝ} {H₂ H₃ H₄ χ : C1Poly}
    (h : c1Bracket m χ H₂ = H₃) :
    c1TruncatedLie m H₂ H₃ H₄ χ = H₂ + (H₄ + C (1/2) * c1Bracket m H₃ χ) := by
  have hs : c1Bracket m H₂ χ = -H₃ := by rw [c1_bracket_antisym m H₂ χ,h]
  rw [c1TruncatedLie,hs,c1_bracket_neg_left]
  simp only [add_neg_cancel,add_zero,mul_neg]
  -- Recombine the two bracket terms with the scalar coefficient 1/2.
  have hc : (1 : C1Poly) - C (1/2) = C (1/2) := by
    rw [← map_one (C : ℝ →+* C1Poly),← map_sub]
    congr 1
    norm_num
  calc
    _ = H₂ + (H₄ + (1 - C (1/2)) * c1Bracket m H₃ χ) := by ring
    _ = _ := by rw [hc]

theorem c1_truncated_lie_components {m : ℝ} {H₂ H₃ H₄ χ : C1Poly}
    (h₂ : H₂.IsHomogeneous 2) (h₃ : H₃.IsHomogeneous 3) (h₄ : H₄.IsHomogeneous 4)
    (hχ : χ.IsHomogeneous 3) (hs : c1Bracket m χ H₂ = H₃) :
    let T := c1TruncatedLie m H₂ H₃ H₄ χ
    homogeneousComponent 2 T = H₂ ∧
    homogeneousComponent 3 T = 0 ∧
    homogeneousComponent 4 T = H₄ + C (1/2) * c1Bracket m H₃ χ := by
  dsimp only
  have hb : (c1Bracket m H₃ χ).IsHomogeneous 4 := c1_bracket_homogeneous h₃ hχ
  have h4 : (H₄ + C (1/2) * c1Bracket m H₃ χ).IsHomogeneous 4 := by
    exact h₄.add (by simpa using (isHomogeneous_C (σ := Fin 4) (1/2:ℝ)).mul hb)
  rw [c1_truncated_lie_cubic_elimination hs]
  simp only [map_add,homogeneousComponent_of_mem h₂,homogeneousComponent_of_mem h4]
  norm_num

/-- For nondegenerate circulations on the bounded chart, the true Taylor
energy has an exact cubic-excluding formal Lie jet and a concrete quartic
polynomial. There is no stability conclusion in this statement. -/
theorem c1_quartic_formal_lie_jet_on_window {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hF : kiteCurve k l = 0) (hm : kiteCirculation k l + 3 ≠ 0)
    (hm₀ : kiteCirculation k l ≠ 0) :
    let m := kiteCirculation k l
    let H := c1EnergyHomogeneous m k l
    ∃ χ : C1Poly, χ.IsHomogeneous 3 ∧ c1ReflectionSubst χ = -χ ∧
      c1Bracket m χ (H 2) = H 3 ∧
      let T := c1TruncatedLie m (H 2) (H 3) (H 4) χ
      homogeneousComponent 2 T = H 2 ∧
      homogeneousComponent 3 T = 0 ∧
      homogeneousComponent 4 T = H 4 + C (1/2) * c1Bracket m (H 3) χ := by
  dsimp only
  obtain ⟨χ,hχ,hr,h⟩ := c1_cubic_generator_on_window hk hl hF
  have hz := kite_collisionFree ((c1_rotation_nonzero hk hl).1.ne')
  rw [c1_homological_eq_bracket hz hm hm₀] at h
  refine ⟨χ,hχ,hr,h,c1_truncated_lie_components ?_ ?_ ?_ hχ h⟩ <;>
    exact homogeneousComponent_isHomogeneous _ _

end
end KiteDynamics
