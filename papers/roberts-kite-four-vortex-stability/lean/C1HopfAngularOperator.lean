module

public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiteDynamics

section
variable {R : Type*} [Ring R]

/-- Exact four-step inversion of a nilpotent correction on quartics. -/
theorem c1_hopf_geom_inverse (B N : R) (hb : Commute B N) (hN : N^5 = 0) :
    (1+B*N)*(1-B*N+(B*N)^2-(B*N)^3+(B*N)^4) = 1 := by
  have hz : (B*N)^5 = 0 := by rw [hb.mul_pow,hN,mul_zero]
  calc
    _ = 1 + (B*N)^5 := by noncomm_ring
    _ = 1 := by rw [hz,add_zero]

end

section
variable {R : Type*} [Ring R] [Algebra ℚ R]

/-- For a normalized simultaneous rotation, this polynomial is one at
weight zero and zero at the other degree-four weights, ±2 and ±4. -/
def c1HopfRotationMean (D : R) : R := ((1/64:ℚ) • ((D^2+4)*(D^2+16)))

def c1HopfRotationInv (D : R) : R := ((-1/64:ℚ) • (D*(D^2+20)))

theorem c1_hopf_rotation_inverse_offmean (D : R) : D * c1HopfRotationInv D = 1-c1HopfRotationMean D := by
  simp only [c1HopfRotationMean,c1HopfRotationInv,Algebra.smul_def]
  rw [← mul_assoc, ← Algebra.commutes (R := ℚ) (A := R) (-1/64) D]
  have h : algebraMap ℚ R (1/64) * 64 = 1 := by
    simpa only [map_mul,map_ofNat,map_one] using congrArg (algebraMap ℚ R) (show (1/64:ℚ)*64=1 by norm_num)
  have hneg : algebraMap ℚ R (-1/64) = -(algebraMap ℚ R (1/64)) := by
    rw [show (-1/64 : ℚ) = -(1/64) by norm_num,map_neg]
  rw [hneg,←h]
  noncomm_ring

end

section
variable {R : Type*} [Ring R]
/-- Remove the nonresonant quartic by the finite inverse on the complement
of the angular mean. The physical operator identities are separate premises. -/
theorem c1_hopf_remove_nonresonant (D N B P : R) (hD : D*B = 1-P)
    (hBN : Commute B N) (hN : N^5=0) (hP : P*B=0) :
    (D+N) * (B*(1-B*N+(B*N)^2-(B*N)^3+(B*N)^4)) = 1-P := by
  have hPB : P*(B*N)=0 := by rw [←mul_assoc,hP,zero_mul]
  have hp₂ : P*(B*N)^2=0 := by rw [pow_succ,pow_one,←mul_assoc,hPB,zero_mul]
  have hp₃ : P*(B*N)^3=0 := by rw [pow_succ,←mul_assoc,hp₂,zero_mul]
  have hp₄ : P*(B*N)^4=0 := by rw [pow_succ,←mul_assoc,hp₃,zero_mul]
  have he : (D+N)*B = (1+B*N)-P := by rw [add_mul,hD,←hBN.eq]; abel
  rw [←mul_assoc,he,sub_mul,c1_hopf_geom_inverse B N hBN hN]
  simp only [mul_add,mul_sub,mul_one,hPB,hp₂,hp₃,hp₄,sub_zero,add_zero]
end


/-- The four complex coordinates on the simultaneously rotating two planes
have weights +1,+1,-1,-1; their degree-four monomials have just five weights. -/
theorem c1_hopf_degree_four_weights (a b c d : ℕ) (h : a+b+c+d=4) :
    let z : ℤ := (a:ℤ)+b-c-d
    z = -4 ∨ z = -2 ∨ z = 0 ∨ z = 2 ∨ z = 4 := by
  dsimp
  omega

end KiteDynamics
