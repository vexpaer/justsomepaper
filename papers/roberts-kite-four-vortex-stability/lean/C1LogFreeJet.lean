module

public import C1MultivariateJet

@[expose] public section

namespace KiteDynamics

open Finset MvPolynomial

noncomputable section

/-- The nonconstant logarithmic series, with no logarithm in its coefficients. -/
def c1LogFreeDistance (m k l : ℝ) (i j : Fin 4) : C1Poly :=
  if i = j then 0 else
    let d := distanceSq (kite k l) i j
    let B := C d⁻¹ * (c1DistanceMV m k l i j - C d)
    B - C (1/2)*B^2 + C (1/3)*B^3 - C (1/4)*B^4

/-- The same finite jet, stripped only of the transcendental constants. -/
def c1LogFreeEnergy (m k l : ℝ) : C1Poly :=
  C (-(1/4)) * ∑ i, ∑ j, C (fourCirculations m i * fourCirculations m j) *
    c1LogFreeDistance m k l i j

theorem c1_log_distance_split (m k l : ℝ) (i j : Fin 4) :
    c1LogDistanceMV m k l i j =
      C (if i = j then 0 else Real.log (distanceSq (kite k l) i j)) + c1LogFreeDistance m k l i j := by
  by_cases h : i = j
  · simp [c1LogDistanceMV,c1LogFreeDistance,h]
  · simp only [c1LogDistanceMV,c1LogFreeDistance,ite_eq_right h]
    ring

private theorem homComp_C_zero (n : ℕ) (hn : 0 < n) (a : ℝ) :
    homogeneousComponent n (C a : C1Poly) = 0 :=
  homogeneousComponent_eq_zero n (C a) (by simpa using hn)

/-- Positive-degree Taylor inputs contain only field operations on the
shape, and are not approximate replacements for logarithmic coefficients. -/
theorem c1_energy_homogeneous_log_free (m k l : ℝ) {n : ℕ} (hn : 0 < n) :
    c1EnergyHomogeneous m k l n = homogeneousComponent n (c1LogFreeEnergy m k l) := by
  unfold c1EnergyHomogeneous c1RawEnergyMV c1LogFreeEnergy
  simp only [homogeneousComponent_C_mul,map_sum,c1_log_distance_split,map_add,
    homComp_C_zero n hn,zero_add]

/-- Polynomial part obtained by truncating one substitution after degree d. -/
def c1Truncate (d : ℕ) (Q : C1Poly) : C1Poly :=
  ∑ n ∈ range (d+1), homogeneousComponent n Q

theorem c1_truncate_homogeneous (d n : ℕ) (Q : C1Poly) :
    homogeneousComponent n (c1Truncate d Q) =
      if n ≤ d then homogeneousComponent n Q else 0 := by
  classical
  simp only [c1Truncate,map_sum,homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous _ _)]
  rw [Finset.sum_ite_eq]
  simp only [mem_range,Nat.lt_succ_iff]

end
end KiteDynamics
