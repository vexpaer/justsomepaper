module

public import C1RealBlocks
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

end KiteDynamics
