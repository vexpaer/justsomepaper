import PhysicalCharge
import CauchyOddHessian

namespace BarryKevrekidis.Spectral
open BigOperators
noncomputable section
set_option maxHeartbeats 4000000

def actualEvenResidueEnergy {m : ℕ} (x v : Fin (m+m) → ℝ) : ℝ :=
  let h : m=m ∨ m=m+1 := Or.inl rfl
  let a := firstCharge h x
  let b := secondCharge h x
  residueEnergy a (evenFirstResidue a b) b (evenSecondResidue a b)
    (firstCharge h v) (secondCharge h v)

def actualOddResidueEnergy {m : ℕ} (x v : Fin (m+1+m) → ℝ) : ℝ :=
  let h : m+1=m ∨ m+1=m+1 := Or.inr rfl
  let a := firstCharge h x
  let b := secondCharge h x
  oddResidueEnergy a (oddFirstResidue a b) (firstCharge h v)
    b (oddSecondResidue a b) (secondCharge h v)

/-- Comparison in original physical coordinates for every even ordered
configuration. No abstract matrix or spectral assumptions remain. -/
theorem actual_even_hessian_comparison {m : ℕ} (x v : Fin (m+m) → ℝ)
    (hx : StrictMono x) :
    actualEvenResidueEnergy x v ≤ physicalQuadratic x v := by
  let h : m=m ∨ m=m+1 := Or.inl rfl
  let a := firstCharge h x
  let b := secondCharge h x
  let u := firstCharge h v
  let w := secondCharge h v
  have he := even_interlaced_hessian_lower a b u w
    (firstCharge_strict h x hx) (secondCharge_strict h x hx)
    (fun i => first_second_order h x hx i i le_rfl)
    (fun i j hij => second_first_order h x hx i j hij)
  rw [physicalQuadratic_charge_partition h]
  exact he

/-- Comparison in original physical coordinates for every odd ordered
configuration. The extra Cauchy column has zero displacement derivative. -/
theorem actual_odd_hessian_comparison {m : ℕ} (x v : Fin (m+1+m) → ℝ)
    (hx : StrictMono x) :
    actualOddResidueEnergy x v ≤ physicalQuadratic x v := by
  let h : m+1=m ∨ m+1=m+1 := Or.inr rfl
  let a := firstCharge h x
  let b := secondCharge h x
  let u := firstCharge h v
  let w := secondCharge h v
  have he := odd_interlaced_hessian_lower a u b w
    (firstCharge_strict h x hx) (secondCharge_strict h x hx)
    (fun j => first_second_order h x hx j.castSucc j (by simp))
    (fun j => second_first_order h x hx j j.succ (by simp))
  rw [physicalQuadratic_charge_partition h]
  exact he

end
end BarryKevrekidis.Spectral
