import Reflection
import Boundary

namespace BarryKevrekidis.RealModel

open BigOperators

set_option maxHeartbeats 2000000

noncomputable section

/-- True logarithmic energy, expressed as a symmetric double sum.
The diagonal contributes zero, and real log is even. -/
def pairEnergy {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  (-1 : ℝ) ^ (i.val+j.val) * Real.log (x j - x i)

def energy {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  (1/2 : ℝ) * (∑ i, ∑ j, pairEnergy x i j) +
  (1/2 : ℝ) * (∑ i, (x i)^2)

def line {n : ℕ} (x v : Fin n → ℝ) (t : ℝ) (i : Fin n) : ℝ :=
  x i + t*v i

theorem pairEnergy_line_deriv {n : ℕ} (x v : Fin n → ℝ) (hx : StrictMono x)
    (i j : Fin n) :
    HasDerivAt (fun t => pairEnergy (line x v t) i j)
      ((v j-v i)*pairTerm x i j) 0 := by
  by_cases h : i = j
  · subst j
    simp [pairEnergy, pairTerm, line, hasDerivAt_const]
  · have hn : x j - x i ≠ 0 := sub_ne_zero.mpr (fun he => h (hx.injective he).symm)
    have ha (k : Fin n) : HasDerivAt (fun t : ℝ => x k+t*v k) (v k) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v k)).const_add (x k)
    have hb : HasDerivAt (fun t : ℝ => line x v t j-line x v t i) (v j-v i) 0 :=
      (ha j).sub (ha i)
    have h0 : line x v 0 j-line x v 0 i = x j-x i := by simp [line]
    have hd0 : line x v 0 j-line x v 0 i ≠ 0 := by rwa [h0]
    have hlog : HasDerivAt Real.log (line x v 0 j-line x v 0 i)⁻¹ (line x v 0 j-line x v 0 i) :=
      Real.hasDerivAt_log hd0
    have hc := hlog.comp 0 hb
    have hd := hc.const_mul ((-1:ℝ)^(i.val+j.val))
    simpa only [Function.comp_def, h0, pairEnergy, pairTerm, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hd

theorem pairEnergy_deriv_sum {n : ℕ} (x v : Fin n → ℝ) :
    (∑ i, ∑ j, (v j-v i)*pairTerm x i j) =
      -2 * (∑ i, v i * force x i) := by
  have hswap : (∑ i, ∑ j, v j*pairTerm x i j) =
      -(∑ i, ∑ j, v i*pairTerm x i j) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [pairTerm_swap x j i, mul_neg]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  have hfactor : (∑ i, ∑ j, v i * pairTerm x i j) = ∑ i, v i * force x i := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [force, Finset.mul_sum]
  rw [hswap, hfactor]
  ring

/-- Exact derivative of the genuine energy along any real vector. -/
theorem energy_line_deriv {n : ℕ} (x v : Fin n → ℝ) (hx : StrictMono x) :
    HasDerivAt (fun t => energy (line x v t))
      (∑ i, v i*(x i-force x i)) 0 := by
  have hpot : HasDerivAt (fun t => ∑ i, ∑ j, pairEnergy (line x v t) i j)
      (∑ i, ∑ j, (v j-v i)*pairTerm x i j) 0 := by
    apply HasDerivAt.fun_sum
    intro i hi
    apply HasDerivAt.fun_sum
    intro j hj
    exact pairEnergy_line_deriv x v hx i j
  have hquad : HasDerivAt (fun t => ∑ i, (line x v t i)^2)
      (∑ i, 2*x i*v i) 0 := by
    apply HasDerivAt.fun_sum
    intro i hi
    have ha : HasDerivAt (fun t : ℝ => x i+t*v i) (v i) 0 := by
      simpa using ((hasDerivAt_id (0:ℝ)).mul_const (v i)).const_add (x i)
    convert ha.pow 2 using 1
    · rfl
    · simp [line]
  have hh := (hpot.const_mul (1/2:ℝ)).add (hquad.const_mul (1/2:ℝ))
  convert hh using 1
  · rfl
  · rw [pairEnergy_deriv_sum]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hq : (∑ i, 2*x i*v i) = 2*(∑ i, v i*x i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hq]
    ring

/-- A minimizer along all lines through an ordered point is an actual equilibrium.
No assumptions on convexity or Cauchy matrices are used. -/
theorem equilibrium_of_line_minimum {n : ℕ} (x : Fin n → ℝ) (hx : StrictMono x)
    (hm : ∀ v : Fin n → ℝ, IsLocalMin (fun t => energy (line x v t)) 0) :
    Equilibrium x := by
  classical
  refine ⟨hx, ?_⟩
  intro i
  let v : Fin n → ℝ := fun j => if j=i then 1 else 0
  have h := (hm v).hasDerivAt_eq_zero (energy_line_deriv x v hx)
  have hh : (∑ j, v j*(x j-force x j)) = x i-force x i := by
    simp [v, Finset.sum_ite_eq']
  rw [hh] at h
  exact sub_eq_zero.mp h

end
end BarryKevrekidis.RealModel
