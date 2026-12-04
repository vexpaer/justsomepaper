module

public import C1CubicDet
public import C1Global

@[expose] public section

namespace KiteDynamics

open MvPolynomial

/-- The physical cubic homological equation has an exact generator at every
root in the certified bounded window, including the repeated-imaginary point. -/
theorem c1_cubic_generator_on_window {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hF : kiteCurve k l = 0) :
    ∃ P : C1Poly, P.IsHomogeneous 3 ∧ c1ReflectionSubst P = -P ∧
      c1Homological (c1PhysicalMatrix k l) P =
        c1EnergyHomogeneous (kiteCirculation k l) k l 3 := by
  obtain ⟨g,_,hg⟩ := c1_continuous_kite_branch
  have heq : k = g l := (c1_kiteCurve_strictAnti_k hl).injOn hk (hg l hl).1
    (hF.trans (hg l hl).2.symm)
  have hs := (c1_whole_window_bounds hg).1 l hl
  rw [← heq] at hs
  exact c1_cubic_generator_exists hk hl hs.2.1 hs.2.2

/-- Cubic solvability at the certified Hamiltonian–Hopf root, without assuming
that the repeated eigenvalue is semisimple. -/
theorem c1_cubic_generator_at_hopf :
    ∃ k l : ℝ, k ∈ c1K ∧ l ∈ c1L ∧ kiteCurve k l = 0 ∧ c1ReducedDiscriminant k l = 0 ∧
      ∃ P : C1Poly, P.IsHomogeneous 3 ∧ c1ReflectionSubst P = -P ∧
        c1Homological (c1PhysicalMatrix k l) P =
          c1EnergyHomogeneous (kiteCirculation k l) k l 3 := by
  obtain ⟨l,⟨hl,k,hk,hF,hZ⟩,_⟩ := c1_hopf_discriminant_unique_on_window
  exact ⟨k,l,hk,hl,hF,hZ,c1_cubic_generator_on_window hk hl hF⟩

/-- On the bounded branch the odd cubic generator is uniquely specified by
the exact polynomial equation. -/
theorem c1_cubic_generator_unique_on_window {k l : ℝ} (hk : k ∈ c1K) (hl : l ∈ c1L)
    (hF : kiteCurve k l = 0) :
    ∃! P : C1Poly, P.IsHomogeneous 3 ∧ c1ReflectionSubst P = -P ∧
      c1Homological (c1PhysicalMatrix k l) P =
        c1EnergyHomogeneous (kiteCirculation k l) k l 3 := by
  obtain ⟨g,_,hg⟩ := c1_continuous_kite_branch
  have heq : k = g l := (c1_kiteCurve_strictAnti_k hl).injOn hk (hg l hl).1
    (hF.trans (hg l hl).2.symm)
  have hs := (c1_whole_window_bounds hg).1 l hl
  rw [← heq] at hs
  obtain ⟨P,hP,rP,sP⟩ := c1_cubic_generator_on_window hk hl hF
  refine ⟨P,⟨hP,rP,sP⟩,?_⟩
  rintro Q ⟨hQ,rQ,sQ⟩
  exact c1_cubic_generator_unique hk hl hs.2.1 hs.2.2 hQ hP rQ rP (sQ.trans sP.symm)

end KiteDynamics
