import Mathlib
import PN6_BridgeBase
import PN6_Necessity
import PN6_Refinement

open Matrix
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

namespace PN6ThreeCopySLD

noncomputable section

namespace MeasurementBridge

/-! ## 6. Witness obstruction for the two compressed smaller-copy Grams

The parameter factor is real, while the support factor is allowed to be
complex, as in the SLD equality/separability characterization.
-/

def compressedW (r c : Fin 3 × Fin 3) : Int :=
  choiW (3*r.1.val+r.2.val) (3*c.1.val+c.2.val)

def witnessFunctional (H : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) : ℝ :=
  ∑ r, ∑ c, (compressedW r c : ℝ) * H r c

def realProduct (u v : Fin 3 → ℝ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => (u r.1 * v r.2) * (u c.1 * v c.2)

theorem witnessFunctional_realProduct (u v : Fin 3 → ℝ) :
    witnessFunctional (realProduct u v) =
      choiFormReal (u 0) (u 1) (u 2) (v 0) (v 1) (v 2) := by
  unfold witnessFunctional realProduct
  simp only [Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_zero,
    Finset.sum_empty]
  norm_num [compressedW, choiW, choiFormReal]
  ring

theorem witnessFunctional_realProduct_nonneg (u v : Fin 3 → ℝ) :
    0 ≤ witnessFunctional (realProduct u v) := by
  rw [witnessFunctional_realProduct]
  exact choi_biquadratic_nonneg_real (u 0) (u 1) (u 2) (v 0) (v 1) (v 2)

theorem witnessFunctional_add (H K : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    witnessFunctional (H+K) = witnessFunctional H + witnessFunctional K := by
  simp [witnessFunctional, mul_add, Finset.sum_add_distrib]

theorem witnessFunctional_sum {M : ℕ}
    (H : Fin M → Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) :
    witnessFunctional (∑ m, H m) = ∑ m, witnessFunctional (H m) := by
  unfold witnessFunctional
  simp only [Matrix.sum_apply, Finset.mul_sum]
  calc
    _ = ∑ r : Fin 3 × Fin 3, ∑ m : Fin M, ∑ c : Fin 3 × Fin 3,
        (compressedW r c : ℝ) * H m r c := by
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.sum_comm
    _ = _ := Finset.sum_comm

def complexProductRealPart (u : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => u r.1 * u c.1 * (v r.2 * star (v c.2)).re

theorem complexProductRealPart_eq (u : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    complexProductRealPart u v =
      realProduct u (fun a => (v a).re) + realProduct u (fun a => (v a).im) := by
  ext r c
  simp [complexProductRealPart, realProduct, Complex.mul_re, Complex.star_def]
  ring

theorem witnessFunctional_complexProduct_nonneg (u : Fin 3 → ℝ) (v : Fin 3 → ℂ) :
    0 ≤ witnessFunctional (complexProductRealPart u v) := by
  rw [complexProductRealPart_eq, witnessFunctional_add]
  exact add_nonneg (witnessFunctional_realProduct_nonneg u (fun a => (v a).re))
    (witnessFunctional_realProduct_nonneg u (fun a => (v a).im))

def compressedH1Int (r c : Fin 3 × Fin 3) : Int :=
  H20 (4*r.1.val+r.2.val) (4*c.1.val+c.2.val)

def compressedH2Int (r c : Fin 3 × Fin 3) : Int :=
  compressedH1Int r c +
    (if r.2 = c.2 then H20 (4*r.1.val+3) (4*c.1.val+3) else 0)

def compressedH1 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => (compressedH1Int r c : ℝ) / 20

def compressedH2 : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
  fun r c => (compressedH2Int r c : ℝ) / 20

theorem compressed_witness_integer_values :
    (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      compressedW r c * compressedH1Int r c) = -24 ∧
    (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      compressedW r c * compressedH2Int r c) = -6 := by
  decide

theorem compressed_witness_values :
    witnessFunctional compressedH1 = -6/5 ∧
    witnessFunctional compressedH2 = -3/10 := by
  have h1 : (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      (compressedW r c : ℝ) * (compressedH1Int r c : ℝ)) = -24 := by
    exact_mod_cast compressed_witness_integer_values.1
  have h2 : (∑ r : Fin 3 × Fin 3, ∑ c : Fin 3 × Fin 3,
      (compressedW r c : ℝ) * (compressedH2Int r c : ℝ)) = -6 := by
    exact_mod_cast compressed_witness_integer_values.2
  constructor
  · unfold witnessFunctional compressedH1
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [h1]
    norm_num
  · unfold witnessFunctional compressedH2
    simp_rw [← mul_div_assoc, ← Finset.sum_div]
    rw [h2]
    norm_num

/-- No finite real-parameter/complex-support separable decomposition can
represent either compressed smaller-copy Gram. The positive weights can be
absorbed into the real parameter vectors. -/
theorem compressed_smaller_copy_not_separable :
    (¬ ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 3 → ℂ),
      compressedH1 = ∑ m, complexProductRealPart (u m) (v m)) ∧
    (¬ ∃ (M : ℕ) (u : Fin M → Fin 3 → ℝ) (v : Fin M → Fin 3 → ℂ),
      compressedH2 = ∑ m, complexProductRealPart (u m) (v m)) := by
  constructor
  · rintro ⟨M, u, v, h⟩
    have hw : 0 ≤ witnessFunctional compressedH1 := by
      rw [h, witnessFunctional_sum]
      exact Finset.sum_nonneg fun m _ =>
        witnessFunctional_complexProduct_nonneg (u m) (v m)
    rw [compressed_witness_values.1] at hw
    norm_num at hw
  · rintro ⟨M, u, v, h⟩
    have hw : 0 ≤ witnessFunctional compressedH2 := by
      rw [h, witnessFunctional_sum]
      exact Finset.sum_nonneg fun m _ =>
        witnessFunctional_complexProduct_nonneg (u m) (v m)
    rw [compressed_witness_values.2] at hw
    norm_num at hw


/-- Apply the direct rank-one equality proof to either of the two PN6
compressed Grams. The two cases correspond to the one-copy and two-copy
support projections. This eliminates the external separability theorem
from the finite rank-one obstruction. -/
theorem smallerCopy_rankOne_trace_saturation_impossible
    {s c : Type*} [Fintype s] [Fintype c] [DecidableEq c] {M : ℕ}
    (B : Matrix (Fin 3 × s) c ℂ) (W : Matrix c (Fin M) ℂ)
    (theta : Fin M → Fin 3 → ℝ) (v : Fin M → s → ℂ)
    (d lam : ℝ) (hlam : 0 < lam)
    (hContract : (1 - W * Wᴴ).PosSemidef)
    (hTrace : (∑ r : Fin 3 × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card (Fin 3) : ℝ))
    (hLocal : Necessity.crossEnergy theta v (B * W) =
      d * (Fintype.card (Fin 3) : ℝ))
    (f : Fin 3 → s)
    (hCompressed :
      (fun (r a : Fin 3 × Fin 3) =>
        ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re :
          Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH1 ∨
      (fun (r a : Fin 3 × Fin 3) =>
        ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re :
          Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH2) :
    Necessity.estimatorEnergy theta v ≠ d * (Fintype.card (Fin 3) : ℝ) / lam := by
  let Q : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
    fun r a => (compressedW r a : ℝ)
  apply Necessity.trace_saturation_excluded_by_witness_of_contraction B W theta v d lam
    hlam hContract hTrace hLocal f Q
  · intro u z
    exact witnessFunctional_complexProduct_nonneg u z
  · change witnessFunctional (fun r a =>
      ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re) < 0
    rcases hCompressed with h | h
    · rw [h, compressed_witness_values.1]
      norm_num
    · rw [h, compressed_witness_values.2]
      norm_num


/-- The two PN6 Choi compressions exclude saturation for arbitrary finite
POVMs. Probabilities and derivatives are normalized by the common support
dimension d; diagonal local unbiasedness is sufficient for this trace
obstruction. The concrete Gram and compression identities are hypotheses
to be discharged by the physical copy model. -/
theorem smallerCopy_finitePOVM_trace_saturation_impossible
    {s c m : Type*} [Fintype s] [Fintype c] [Fintype m]
    [DecidableEq s] [DecidableEq c]
    (B : Matrix (Fin 3 × s) c ℂ)
    (E : m → Matrix (s ⊕ c) (s ⊕ c) ℂ)
    (theta : m → Fin 3 → ℝ) (d lam : ℝ)
    (hd : 0 < d) (hlam : 0 < lam)
    (hE : ∀ k, (E k).PosSemidef) (hComplete : (∑ k, E k) = 1)
    (hTrace : (∑ r : Fin 3 × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card (Fin 3) : ℝ))
    (hLocal : ∀ i : Fin 3,
      (∑ k : m, theta k i * (Refinement.rawDerivative B i (E k) / d)) = 1)
    (f : Fin 3 → s)
    (hCompressed :
      (fun (r a : Fin 3 × Fin 3) =>
        ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re :
          Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH1 ∨
      (fun (r a : Fin 3 × Fin 3) =>
        ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re :
          Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ) = compressedH2) :
    (∑ k : m, ∑ i : Fin 3, (theta k i)^2 *
      (Refinement.rawProbability (E k) / d)) ≠ 3 / lam := by
  classical
  have hd' : d ≠ 0 := ne_of_gt hd
  have hLocalRaw : (∑ k : m, ∑ i : Fin 3,
      theta k i * Refinement.rawDerivative B i (E k)) =
      d * (Fintype.card (Fin 3) : ℝ) := by
    have hi : ∀ i : Fin 3,
        (∑ k : m, theta k i * Refinement.rawDerivative B i (E k)) = d := by
      intro i
      have h := hLocal i
      simp_rw [← mul_div_assoc, ← Finset.sum_div] at h
      simpa using (div_eq_iff hd').mp h
    rw [Finset.sum_comm]
    simp [hi, mul_comm]
  let Q : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℝ :=
    fun r a => (compressedW r a : ℝ)
  have hWitness : ∀ (u : Fin 3 → ℝ) (z : Fin 3 → ℂ),
      0 ≤ ∑ r : Fin 3 × Fin 3, ∑ a : Fin 3 × Fin 3,
        Q r a * (u r.1 * u a.1 * (z r.2 * star (z a.2)).re) :=
    fun u z => witnessFunctional_complexProduct_nonneg u z
  have hNegative : (∑ r : Fin 3 × Fin 3, ∑ a : Fin 3 × Fin 3,
      Q r a * ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re) < 0 := by
    change witnessFunctional (fun r a =>
      ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re) < 0
    rcases hCompressed with h | h
    · rw [h, compressed_witness_values.1]
      norm_num
    · rw [h, compressed_witness_values.2]
      norm_num
  have hNo := Refinement.finitePOVM_trace_saturation_excluded_by_witness
    B E theta d lam hlam hE hComplete hTrace hLocalRaw f Q hWitness hNegative
  intro hCov
  apply hNo
  simp_rw [← mul_div_assoc, ← Finset.sum_div] at hCov
  have h := (div_eq_iff hd').mp hCov
  rw [h]
  norm_num <;> ring


end MeasurementBridge

end

end PN6ThreeCopySLD
