module

public import C1ZeroDetBlocks
public import C1ReciprocalParts

@[expose] public section

open Set

namespace KiteDynamics

/-- The exact reciprocal branch certificate and all three simple-root
spectral cases establish genuine nonlinear orbital instability at every
physical reciprocal C1 point off the two degeneracy loci. -/
theorem c1_reciprocal_orbital_escape {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0)
    (hD : (c1RegularBlocks t l).detCoeff ≠ 0)
    (hδ : (c1RegularBlocks t l).discriminant ≠ 0) :
    let k := 1/t
    let m := kiteCirculation k l
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  apply c1_reciprocal_escape_nondegenerate ht0 ht1 hl hroot ?_ hD hδ
  apply C1ReciprocalCert.fullCover.sound ?_ ?_ ?_ hl hroot
  · norm_num [mem_Icc]
  · norm_num [mem_Icc]
  · constructor
    · simpa using ht0.le
    · simpa using ht1

/-- The determinant is the only remaining excluded locus: a zero
discriminant in the reciprocal chart has negative trace coefficient. -/
theorem c1_reciprocal_escape_det_ne_zero {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0)
    (hD : (c1RegularBlocks t l).detCoeff ≠ 0) :
    let k := 1/t
    let m := kiteCirculation k l
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  by_cases hδ : (c1RegularBlocks t l).discriminant = 0
  · apply c1_reciprocal_escape_zero_discr ht0 ht1 hl hroot ?_ hδ
    have hbad : (c1RegularBlocks t l).traceCoeff < 0 ∨
        (c1RegularBlocks t l).discriminant < 0 := by
      apply C1ReciprocalCert.fullCover.sound ?_ ?_ ?_ hl hroot
      · norm_num [mem_Icc]
      · norm_num [mem_Icc]
      · constructor
        · simpa using ht0.le
        · simpa using ht1
    exact hbad.resolve_right (by rw [hδ]; exact lt_irrefl _)
  · exact c1_reciprocal_orbital_escape ht0 ht1 hl hroot hD hδ

/-- Every physical reciprocal C1 configuration is nonlinearly
orbitally unstable, including on both repeated-root loci. -/
theorem c1_reciprocal_orbital_escape_all {t l : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 527/1000) (hl : 123/100 ≤ l)
    (hroot : reciprocalCurve t l = 0) :
    let k := 1/t
    let m := kiteCirculation k l
    ∃ ε > (0:ℝ), ∀ δ > (0:ℝ), ∃ z : ℝ → Configuration 4, ∃ τ > (0:ℝ),
      ‖z 0 - kite k l‖ < δ ∧
      (∀ t ∈ Icc 0 τ, SolvesAt (fourCirculations m) z t ∧
        centeredAngularImpulse (fourCirculations m) (z t) =
          centeredAngularImpulse (fourCirculations m) (kite k l)) ∧
      ∀ (d : ℝ × ℝ) (θ : ℝ),
        ε ≤ ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z τ i)) - kite k l‖ := by
  by_cases hD : (c1RegularBlocks t l).detCoeff = 0
  · apply c1_reciprocal_escape_zero_det ht0 ht1 hl hroot ?_ hD
    have hbad : (c1RegularBlocks t l).traceCoeff < 0 ∨
        (c1RegularBlocks t l).discriminant < 0 := by
      apply C1ReciprocalCert.fullCover.sound ?_ ?_ ?_ hl hroot
      · norm_num [mem_Icc]
      · norm_num [mem_Icc]
      · constructor
        · simpa using ht0.le
        · simpa using ht1
    apply hbad.resolve_right
    rw [c1_mixed_discriminant,hD]
    nlinarith only [sq_nonneg (c1RegularBlocks t l).traceCoeff]
  · exact c1_reciprocal_escape_det_ne_zero ht0 ht1 hl hroot hD

end KiteDynamics
