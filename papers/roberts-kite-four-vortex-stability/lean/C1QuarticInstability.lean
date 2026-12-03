module

public import C1ReciprocalMatrix
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

namespace KiteDynamics

/-- If the squared-eigenvalue discriminant or the quadratic coefficient is
negative, an even real quartic has a zero in the open right half-plane. -/
theorem even_quartic_right_half_plane {T D : ℝ} (hbad : T < 0 ∨ T^2-4*D < 0) :
    ∃ z : ℂ, 0 < z.re ∧ z^4+(T : ℂ)*z^2+(D : ℂ) = 0 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq
    ((T : ℂ)^2-4*(D : ℂ)) (n := 2) (by decide)
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((-(T : ℂ)+r)/2) (n := 2) (by decide)
  obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq ((-(T : ℂ)-r)/2) (n := 2) (by decide)
  have hU : u^4+(T : ℂ)*u^2+(D : ℂ) = 0 := by
    rw [show u^4 = (u^2)^2 by ring, hu]
    linear_combination (1/4 : ℂ)*hr
  have hV : v^4+(T : ℂ)*v^2+(D : ℂ) = 0 := by
    rw [show v^4 = (v^2)^2 by ring, hv]
    linear_combination (1/4 : ℂ)*hr
  have chooseSign {z : ℂ} (hz : z.re ≠ 0)
      (h : z^4+(T : ℂ)*z^2+(D : ℂ) = 0) :
      ∃ w : ℂ, 0 < w.re ∧ w^4+(T : ℂ)*w^2+(D : ℂ) = 0 := by
    rcases lt_or_gt_of_ne hz with hp | hp
    · refine ⟨-z, by simpa using neg_pos.mpr hp, ?_⟩
      calc
        (-z)^4+(T : ℂ)*(-z)^2+(D : ℂ) = z^4+(T : ℂ)*z^2+(D : ℂ) := by ring
        _ = 0 := h
    · exact ⟨z,hp,h⟩
  by_cases hU0 : u.re = 0
  · by_cases hV0 : v.re = 0
    · have hS : u^2+v^2 = -(T : ℂ) := by rw [hu,hv]; ring
      have hR : u^2-v^2 = r := by rw [hu,hv]; ring
      have hs := congrArg Complex.re hS
      have hi := congrArg Complex.im hR
      simp [pow_two, Complex.mul_re, hU0, hV0] at hs
      simp [pow_two, Complex.mul_im, hU0, hV0] at hi
      have hh := congrArg Complex.re hr
      simp [pow_two, Complex.mul_re, ← hi] at hh
      rcases hbad with h | h
      · nlinarith only [h, hs, sq_nonneg u.im, sq_nonneg v.im]
      · nlinarith only [hh, sq_nonneg r.re, h]
    · exact chooseSign hV0 hV
  · exact chooseSign hU0 hU

theorem c1_reciprocal_positive_real_root {t l : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l) (hroot : reciprocalCurve t l = 0)
    (hbad : (c1RegularBlocks t l).traceCoeff < 0 ∨ (c1RegularBlocks t l).discriminant < 0) :
    ∃ z : ℂ, 0 < z.re ∧ ((Matrix.charpoly
      (c1PhysicalMatrix (1/t) l : Matrix (Fin 4) (Fin 4) ℝ)).map Complex.ofRealHom).IsRoot z := by
  rw [c1_mixed_discriminant] at hbad
  obtain ⟨z,hz,hp⟩ := even_quartic_right_half_plane hbad
  refine ⟨z,hz,?_⟩
  rw [c1_reciprocal_quartic ht0 ht1 hl hroot]
  simpa [Polynomial.IsRoot] using hp

end KiteDynamics
