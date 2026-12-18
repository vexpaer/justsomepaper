import Mathlib

/-! Equality in the finite rank-one measurement SLD trace bound.
This module is independent of the large PN6 sector computations. It proves
the equality-to-product-Gram implication by an explicit sum of squared
complex residuals, without invoking the external separability theorem.

The inputs are the complement frame, the trace of the SLD Gram, and the
diagonal local-unbiasedness and covariance identities written as finite
sums. The finite complex POVM obstruction and its connection to the smooth-model
derivative identities are established downstream in `PN6_StatisticalBridge.lean`,
by `PN6ThreeCopySLD.StatisticalBridge.pn6_physical_main`.
-/

open Matrix
open scoped BigOperators
open scoped ComplexOrder
open scoped MatrixOrder

namespace PN6ThreeCopySLD.Necessity

noncomputable section

variable {p s c m : Type*} [Fintype p] [Fintype s] [Fintype c] [Fintype m]

def absSq (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2

theorem absSq_nonneg (z : ℂ) : 0 ≤ absSq z := by
  unfold absSq
  positivity

theorem absSq_zero (z : ℂ) (h : absSq z = 0) : z = 0 := by
  unfold absSq at h
  apply Complex.ext
  · simp only [Complex.zero_re]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]
  · simp only [Complex.zero_im]
    nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem absSq_sub_real_mul (z v : ℂ) (u : ℝ) :
    absSq (z - (u : ℂ) * v) =
      absSq z + u^2 * absSq v - 2 * u * (star v * z).re := by
  simp [absSq, Complex.mul_re, Complex.mul_im]
  ring

def productMatrix (u : m → p → ℝ) (v : m → s → ℂ) :
    Matrix (p × s) m ℂ :=
  fun r k => (u k r.1 : ℂ) * v k r.2

def matrixEnergy (Y : Matrix (p × s) m ℂ) : ℝ :=
  ∑ r, ∑ k, absSq (Y r k)

def estimatorEnergy (u : m → p → ℝ) (v : m → s → ℂ) : ℝ :=
  ∑ r : p × s, ∑ k : m, (u k r.1)^2 * absSq (v k r.2)

def crossEnergy (u : m → p → ℝ) (v : m → s → ℂ)
    (Y : Matrix (p × s) m ℂ) : ℝ :=
  ∑ r : p × s, ∑ k : m, u k r.1 * (star (v k r.2) * Y r k).re

theorem residual_energy_identity (u : m → p → ℝ) (v : m → s → ℂ)
    (Y : Matrix (p × s) m ℂ) :
    (∑ r : p × s, ∑ k : m, absSq (Y r k - productMatrix u v r k)) =
      matrixEnergy Y + estimatorEnergy u v - 2 * crossEnergy u v Y := by
  unfold matrixEnergy estimatorEnergy crossEnergy
  simp only [productMatrix, absSq_sub_real_mul, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  simp_rw [show ∀ (a b : ℝ), 2 * a * b = 2 * (a * b) by intro a b; ring]
  simp_rw [← Finset.mul_sum]

theorem zero_residual_energy_forces_product (u : m → p → ℝ)
    (v : m → s → ℂ) (Y : Matrix (p × s) m ℂ)
    (h : matrixEnergy Y + estimatorEnergy u v = 2 * crossEnergy u v Y) :
    Y = productMatrix u v := by
  have hz : (∑ r : p × s, ∑ k : m,
      absSq (Y r k - productMatrix u v r k)) = 0 := by
    rw [residual_energy_identity, h, sub_self]
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg
    (fun r _ => Finset.sum_nonneg fun k _ =>
      absSq_nonneg (Y r k - productMatrix u v r k))).mp hz
  ext r k
  have hk := (Finset.sum_eq_zero_iff_of_nonneg
    (fun k _ => absSq_nonneg (Y r k - productMatrix u v r k))).mp
      (hrow r (Finset.mem_univ r)) k (Finset.mem_univ k)
  exact sub_eq_zero.mp (absSq_zero _ hk)

omit [Fintype p] [Fintype s] in
/-- Completeness of the complement frame preserves the stacked SLD Gram. -/
theorem frame_gram (B : Matrix (p × s) c ℂ) (W : Matrix c m ℂ)
    [DecidableEq c] (hW : W * Wᴴ = 1) :
    (B * W) * (B * W)ᴴ = B * Bᴴ := by
  rw [Matrix.conjTranspose_mul]
  calc
    B * W * (Wᴴ * Bᴴ) = B * (W * Wᴴ) * Bᴴ := by
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hW, Matrix.mul_one]

/-- Total squared SLD frame energy equals the real trace of its Gram. -/
theorem matrixEnergy_eq_gramTrace (Y : Matrix (p × s) m ℂ) :
    matrixEnergy Y = ∑ r : p × s, ((Y * Yᴴ) r r).re := by
  unfold matrixEnergy
  apply Finset.sum_congr rfl
  intro r _
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.mul_re,
    absSq, pow_two]

theorem estimatorEnergy_scale (t : ℝ) (u : m → p → ℝ)
    (v : m → s → ℂ) :
    estimatorEnergy (fun k i => t * u k i) v = t^2 * estimatorEnergy u v := by
  unfold estimatorEnergy
  simp_rw [mul_pow, mul_assoc, ← Finset.mul_sum]

theorem crossEnergy_scale (t : ℝ) (u : m → p → ℝ)
    (v : m → s → ℂ) (Y : Matrix (p × s) m ℂ) :
    crossEnergy (fun k i => t * u k i) v Y = t * crossEnergy u v Y := by
  unfold crossEnergy
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- The two trace identities are precisely the diagonal local-unbiasedness
and covariance equalities for a rank-one POVM at the uniform support state.
Here d is the support dimension, lambda the scalar Fisher information,
and theta the real estimator. Equality in the trace SLD bound forces
an explicit complex product-vector decomposition of the SLD Gram. -/
theorem trace_saturation_forces_product_gram
    [DecidableEq c] (B : Matrix (p × s) c ℂ) (W : Matrix c m ℂ)
    (theta : m → p → ℝ) (v : m → s → ℂ) (d lam : ℝ) (hlam : 0 < lam)
    (hW : W * Wᴴ = 1)
    (hTrace : (∑ r : p × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card p : ℝ))
    (hLocal : crossEnergy theta v (B * W) = d * (Fintype.card p : ℝ))
    (hCov : estimatorEnergy theta v = d * (Fintype.card p : ℝ) / lam) :
    B * Bᴴ =
      productMatrix (fun k i => lam * theta k i) v *
        (productMatrix (fun k i => lam * theta k i) v)ᴴ := by
  have hGram := frame_gram B W hW
  have hEnergy : matrixEnergy (B * W) = d * lam * (Fintype.card p : ℝ) := by
    rw [matrixEnergy_eq_gramTrace, hGram, hTrace]
  have hEq : matrixEnergy (B * W) +
      estimatorEnergy (fun k i => lam * theta k i) v =
        2 * crossEnergy (fun k i => lam * theta k i) v (B * W) := by
    rw [hEnergy, estimatorEnergy_scale, crossEnergy_scale, hCov, hLocal]
    field_simp [ne_of_gt hlam]
    ring
  have hProduct := zero_residual_energy_forces_product
    (fun k i => lam * theta k i) v (B * W) hEq
  rw [← hGram, hProduct]


omit [Fintype p] [Fintype s] in
/-- Local compression of a product Gram preserves its real-parameter,
complex-support product decomposition. The map f need not be surjective. -/
theorem compressed_product_gram_realPart
    (u : m → p → ℝ) (v : m → s → ℂ) {t : Type*}
    (f : t → s) (i j : p) (a b : t) :
    ((productMatrix u v * (productMatrix u v)ᴴ) (i, f a) (j, f b)).re =
      ∑ k : m, u k i * u k j * (v k (f a) * star (v k (f b))).re := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
    productMatrix]
  apply Finset.sum_congr rfl
  intro k _
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- A witness negative on a compressed SLD Gram excludes rank-one trace
saturation whenever it is nonnegative on all compressed product factors.
The concrete PN6 Choi witness supplies exactly these two conditions. -/
theorem trace_saturation_excluded_by_witness
    [DecidableEq c] (B : Matrix (p × s) c ℂ) (W : Matrix c m ℂ)
    (theta : m → p → ℝ) (v : m → s → ℂ) (d lam : ℝ) (hlam : 0 < lam)
    (hW : W * Wᴴ = 1)
    (hTrace : (∑ r : p × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card p : ℝ))
    (hLocal : crossEnergy theta v (B * W) = d * (Fintype.card p : ℝ))
    {t : Type*} [Fintype t] (f : t → s)
    (Q : Matrix (p × t) (p × t) ℝ)
    (hWitness : ∀ (u : p → ℝ) (z : t → ℂ),
      0 ≤ ∑ r : p × t, ∑ a : p × t,
        Q r a * (u r.1 * u a.1 * (z r.2 * star (z a.2)).re))
    (hNegative : (∑ r : p × t, ∑ a : p × t,
      Q r a * ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re) < 0) :
    estimatorEnergy theta v ≠ d * (Fintype.card p : ℝ) / lam := by
  intro hCov
  have hg := trace_saturation_forces_product_gram B W theta v d lam
    hlam hW hTrace hLocal hCov
  rw [hg] at hNegative
  simp_rw [compressed_product_gram_realPart, Finset.mul_sum] at hNegative
  have hsum :
      (∑ r : p × t, ∑ a : p × t, ∑ k : m,
        Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
          (v k (f r.2) * star (v k (f a.2))).re)) =
      ∑ k : m, ∑ r : p × t, ∑ a : p × t,
        Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
          (v k (f r.2) * star (v k (f a.2))).re) := by
    calc
      _ = ∑ r : p × t, ∑ k : m, ∑ a : p × t,
          Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
            (v k (f r.2) * star (v k (f a.2))).re) := by
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hsum] at hNegative
  have hNonneg : 0 ≤ ∑ k : m, ∑ r : p × t, ∑ a : p × t,
      Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
        (v k (f r.2) * star (v k (f a.2))).re) :=
    Finset.sum_nonneg fun k _ =>
      hWitness (fun i => lam * theta k i) (fun a => v k (f a))
  linarith

omit [Fintype p] [Fintype s] in
/-- The complement-frame contraction implies positivity of the Gram loss. -/
theorem gramDifference_posSemidef [DecidableEq c]
    (B : Matrix (p × s) c ℂ) (W : Matrix c m ℂ)
    (hContract : (1 - W * Wᴴ).PosSemidef) :
    (B * Bᴴ - (B * W) * (B * W)ᴴ).PosSemidef := by
  classical
  obtain ⟨X, hX⟩ : ∃ X : Matrix c c ℂ,
      1 - W * Wᴴ = star X * X :=
    CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hContract.nonneg
  have hFactor :
      B * Bᴴ - (B * W) * (B * W)ᴴ = (X * Bᴴ)ᴴ * (X * Bᴴ) := by
    calc
      B * Bᴴ - (B * W) * (B * W)ᴴ = B * (1 - W * Wᴴ) * Bᴴ := by
        rw [Matrix.conjTranspose_mul]
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = B * (star X * X) * Bᴴ := by rw [hX]
      _ = (X * Bᴴ)ᴴ * (X * Bᴴ) := by
        rw [Matrix.conjTranspose_mul]
        simp [Matrix.mul_assoc, star_eq_conjTranspose]
  rw [hFactor]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem trace_re_eq_sum_diag_re {n : Type*} [Fintype n] (A : Matrix n n ℂ) :
    A.trace.re = ∑ i, (A i i).re := by
  simp [Matrix.trace, Complex.re_sum]

theorem posSemidef_eq_zero_of_real_trace_eq_zero [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.PosSemidef)
    (hTrace : A.trace.re = 0) : A = 0 := by
  have hNonneg : 0 ≤ A.trace := hA.trace_nonneg
  have hNonneg' := RCLike.nonneg_iff.mp hNonneg
  have hTraceZero : A.trace = 0 := by
    apply Complex.ext
    · exact hTrace
    · exact hNonneg'.2
  exact hA.trace_eq_zero_iff.mp hTraceZero



/-- Under the POVM complement contraction, trace saturation forces equality
of the full SLD Gram. The proof uses positivity of the discarded Gram and
the sum-of-squares equality case. -/
theorem trace_saturation_forces_product_gram_of_contraction
    [DecidableEq c] (B : Matrix (p × s) c ℂ) (W : Matrix c m ℂ)
    (theta : m → p → ℝ) (v : m → s → ℂ) (d lam : ℝ) (_hlam : 0 < lam)
    (hContract : (1 - W * Wᴴ).PosSemidef)
    (hTrace : (∑ r : p × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card p : ℝ))
    (hLocal : crossEnergy theta v (B * W) = d * (Fintype.card p : ℝ))
    (hCov : estimatorEnergy theta v = d * (Fintype.card p : ℝ) / lam) :
    B * Bᴴ =
      productMatrix (fun k i => lam * theta k i) v *
        (productMatrix (fun k i => lam * theta k i) v)ᴴ := by
  classical
  let Y : Matrix (p × s) m ℂ := B * W
  let u' : m → p → ℝ := fun k i => lam * theta k i
  have hEnergyB : matrixEnergy B = d * lam * (Fintype.card p : ℝ) := by
    rw [matrixEnergy_eq_gramTrace]
    exact hTrace
  have hDiff : (B * Bᴴ - Y * Yᴴ).PosSemidef :=
    gramDifference_posSemidef B W hContract
  have hDiffTraceNonneg : 0 ≤ (B * Bᴴ - Y * Yᴴ).trace :=
    hDiff.trace_nonneg
  have hDiffTraceRe : 0 ≤ (B * Bᴴ - Y * Yᴴ).trace.re :=
    (RCLike.nonneg_iff.mp hDiffTraceNonneg).1
  have hDiffTraceEq :
      (B * Bᴴ - Y * Yᴴ).trace.re =
        matrixEnergy B - matrixEnergy Y := by
    calc
      (B * Bᴴ - Y * Yᴴ).trace.re =
          ∑ r : p × s, ((B * Bᴴ - Y * Yᴴ) r r).re :=
        trace_re_eq_sum_diag_re _
      _ = matrixEnergy B - matrixEnergy Y := by
        simp_rw [Matrix.sub_apply, Complex.sub_re]
        rw [Finset.sum_sub_distrib]
        rw [← matrixEnergy_eq_gramTrace B, ← matrixEnergy_eq_gramTrace Y]
  have hEnergyLe : matrixEnergy Y ≤ d * lam * (Fintype.card p : ℝ) := by
    rw [← hEnergyB]
    linarith [hDiffTraceRe, hDiffTraceEq]
  have hResidualNonneg :
      0 ≤ ∑ r : p × s, ∑ k : m, absSq (Y r k - productMatrix u' v r k) := by
    apply Finset.sum_nonneg
    intro r _
    apply Finset.sum_nonneg
    intro k _
    exact absSq_nonneg _
  have hResidualEq :
      (∑ r : p × s, ∑ k : m, absSq (Y r k - productMatrix u' v r k)) =
        matrixEnergy Y - d * lam * (Fintype.card p : ℝ) := by
    calc
      _ = matrixEnergy Y + estimatorEnergy u' v -
          2 * crossEnergy u' v Y := residual_energy_identity u' v Y
      _ = matrixEnergy Y - d * lam * (Fintype.card p : ℝ) := by
        rw [estimatorEnergy_scale, crossEnergy_scale, hCov, hLocal]
        field_simp [ne_of_gt _hlam]
        ring
  have hEnergyGe :
      d * lam * (Fintype.card p : ℝ) ≤ matrixEnergy Y := by
    linarith [hResidualNonneg, hResidualEq]
  have hEnergyY : matrixEnergy Y = d * lam * (Fintype.card p : ℝ) :=
    le_antisymm hEnergyLe hEnergyGe
  have hResidualZero :
      (∑ r : p × s, ∑ k : m, absSq (Y r k - productMatrix u' v r k)) = 0 := by
    rw [hResidualEq, hEnergyY]
    ring
  have hEq : matrixEnergy Y + estimatorEnergy u' v =
      2 * crossEnergy u' v Y := by
    have h := residual_energy_identity u' v Y
    rw [hResidualZero] at h
    linarith
  have hProduct : Y = productMatrix u' v :=
    zero_residual_energy_forces_product u' v Y hEq
  have hDiffTraceZero : (B * Bᴴ - Y * Yᴴ).trace.re = 0 := by
    rw [hDiffTraceEq, hEnergyB, hEnergyY]
    ring
  have hDiffZero : B * Bᴴ - Y * Yᴴ = 0 :=
    posSemidef_eq_zero_of_real_trace_eq_zero _ hDiff hDiffTraceZero
  calc
    B * Bᴴ = Y * Yᴴ := sub_eq_zero.mp hDiffZero
    _ = productMatrix u' v * (productMatrix u' v)ᴴ := by rw [hProduct]

/-- The negative compressed Choi witness excludes rank-one trace saturation
for every POVM complement frame, whose Gram is a contraction. -/
theorem trace_saturation_excluded_by_witness_of_contraction
    [DecidableEq c] (B : Matrix (p × s) c ℂ) (W : Matrix c m ℂ)
    (theta : m → p → ℝ) (v : m → s → ℂ) (d lam : ℝ) (hlam : 0 < lam)
    (hContract : (1 - W * Wᴴ).PosSemidef)
    (hTrace : (∑ r : p × s, ((B * Bᴴ) r r).re) =
      d * lam * (Fintype.card p : ℝ))
    (hLocal : crossEnergy theta v (B * W) = d * (Fintype.card p : ℝ))
    {t : Type*} [Fintype t] (f : t → s)
    (Q : Matrix (p × t) (p × t) ℝ)
    (hWitness : ∀ (u : p → ℝ) (z : t → ℂ),
      0 ≤ ∑ r : p × t, ∑ a : p × t,
        Q r a * (u r.1 * u a.1 * (z r.2 * star (z a.2)).re))
    (hNegative : (∑ r : p × t, ∑ a : p × t,
      Q r a * ((B * Bᴴ) (r.1, f r.2) (a.1, f a.2)).re) < 0) :
    estimatorEnergy theta v ≠ d * (Fintype.card p : ℝ) / lam := by
  intro hCov
  have hg := trace_saturation_forces_product_gram_of_contraction
    B W theta v d lam hlam hContract hTrace hLocal hCov
  rw [hg] at hNegative
  simp_rw [compressed_product_gram_realPart, Finset.mul_sum] at hNegative
  have hsum :
      (∑ r : p × t, ∑ a : p × t, ∑ k : m,
        Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
          (v k (f r.2) * star (v k (f a.2))).re)) =
      ∑ k : m, ∑ r : p × t, ∑ a : p × t,
        Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
          (v k (f r.2) * star (v k (f a.2))).re) := by
    calc
      _ = ∑ r : p × t, ∑ k : m, ∑ a : p × t,
          Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
            (v k (f r.2) * star (v k (f a.2))).re) := by
        apply Finset.sum_congr rfl
        intro r _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hsum] at hNegative
  have hNonneg : 0 ≤ ∑ k : m, ∑ r : p × t, ∑ a : p × t,
      Q r a * ((lam * theta k r.1) * (lam * theta k a.1) *
        (v k (f r.2) * star (v k (f a.2))).re) :=
    Finset.sum_nonneg fun k _ =>
      hWitness (fun i => lam * theta k i) (fun a => v k (f a))
  linarith

end

end PN6ThreeCopySLD.Necessity
