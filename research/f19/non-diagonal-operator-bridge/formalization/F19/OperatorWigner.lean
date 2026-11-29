import F19.WeylDisplacement
import F19.SqueezedOnePhoton
import F19.TwoLevelHighOrder
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

/-!
# Operator-Level Wigner Function, Displacement & Symplectic Covariance, and Hilbert-Space F19 Theorems

This module defines the operator-level Wigner function
`wignerW ψ r := (1 / π) * Re ⟨ψ | D(α(r)) Π D(α(r))† | ψ⟩`
on `FockSpace = ℓ²(ℕ, ℂ)`, proves exact displacement covariance of `wignerW` and `wignerL1Norm`,
establishes the exact Bargmann-integral Wigner representation, constructs the squeezed single-photon
state `squeezedOnePhoton r ∈ FockSpace` with unit norm and exact symplectic Wigner transformation,
and lifts both sharp constant-one F19 theorems (`S(r)|1⟩` and `c₀|0⟩ + c_n|n⟩` for `n ≥ 46`,
including arbitrary Weyl displacements `D(α)`) to genuine Hilbert-space operator-level theorems.
-/

noncomputable section

open MeasureTheory Complex Real Filter Topology
open scoped InnerProductSpace BigOperators

namespace F19

/-! ### Section 1: Operator-Level Wigner Function and Displacement Covariance -/

/-- Displaced parity expectation `⟨φ | D(α) Π D(α)† | ψ⟩` on `FockSpace`. -/
def wignerInner (φ ψ : FockSpace) (α : ℂ) : ℂ :=
  ⟪φ, weylDisplacement α (parityOp ((weylDisplacement α).symm ψ))⟫_ℂ

/-- The displaced parity operator `D(α) Π D(α)†` is self-adjoint, so `wignerInner ψ ψ α` is real. -/
lemma wignerInner_self_conj (ψ : FockSpace) (α : ℂ) :
    starRingEnd ℂ (wignerInner ψ ψ α) = wignerInner ψ ψ α := by
  unfold wignerInner
  rw [inner_conj_symm]
  have h1 : ⟪weylDisplacement α (parityOp ((weylDisplacement α).symm ψ)), ψ⟫_ℂ =
      ⟪parityOp ((weylDisplacement α).symm ψ), (weylDisplacement α).symm ψ⟫_ℂ := by
    rw [← (weylDisplacement α).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  have h2 : ⟪ψ, weylDisplacement α (parityOp ((weylDisplacement α).symm ψ))⟫_ℂ =
      ⟪(weylDisplacement α).symm ψ, parityOp ((weylDisplacement α).symm ψ)⟫_ℂ := by
    rw [← (weylDisplacement α).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  rw [h1, h2, parityOp_selfAdjoint]

lemma wignerInner_self_im_eq_zero (ψ : FockSpace) (α : ℂ) :
    (wignerInner ψ ψ α).im = 0 := by
  have h := congrArg Complex.im (wignerInner_self_conj ψ α)
  simp only [Complex.conj_im] at h
  linarith

/-- Operator-defined Wigner function `W_ψ(r) = (1/π) ⟨ψ | D(α(r)) Π D(α(r))† | ψ⟩` (`ℏ = 1`). -/
def wignerW (ψ : FockSpace) (r : ℝ × ℝ) : ℝ :=
  (1 / Real.pi) * (wignerInner ψ ψ (phaseToComplex r)).re

/-- Operator-defined Wigner `L¹` norm `‖W_ψ‖₁ = ∬_{ℝ²} |W_ψ(r)| d²r`. -/
def wignerL1Norm (ψ : FockSpace) : ℝ :=
  ∫ r : ℝ × ℝ, |wignerW ψ r|

lemma wignerInner_weylDisplacement (α β : ℂ) (ψ : FockSpace) :
    wignerInner (weylDisplacement α ψ) (weylDisplacement α ψ) β = wignerInner ψ ψ (β - α) := by
  unfold wignerInner
  have h1 : ⟪weylDisplacement α ψ, weylDisplacement β (parityOp ((weylDisplacement β).symm (weylDisplacement α ψ)))⟫_ℂ =
      ⟪ψ, (weylDisplacement α).symm (weylDisplacement β (parityOp ((weylDisplacement β).symm (weylDisplacement α ψ))))⟫_ℂ := by
    rw [← (weylDisplacement α).symm.inner_map_map, LinearIsometryEquiv.symm_apply_apply]
  rw [h1, weylDisplacement_symm β, weylDisplacement_symm α]
  rw [weylDisplacement_mul (-β) α ψ, map_smul, map_smul, map_smul,
      weylDisplacement_mul (-α) β _, smul_smul, inner_smul_right]
  rw [show -α + β = β - α by ring, show -β + α = -(β - α) by ring,
      ← weylDisplacement_symm (β - α)]
  have hphase : weylPhase (-α) β * weylPhase (-β) α = 1 := by
    unfold weylPhase
    rw [← Complex.exp_add]
    have h0 : (-α * starRingEnd ℂ β - starRingEnd ℂ (-α) * β) / 2 +
        (-β * starRingEnd ℂ α - starRingEnd ℂ (-β) * α) / 2 = 0 := by
      simp only [map_neg]; ring
    rw [h0, Complex.exp_zero]
  rw [mul_comm (weylPhase (-β) α), hphase, one_mul]

/-- Exact Wigner displacement covariance: `W_{D(α)ψ}(r) = W_ψ(r - r_α)`. -/
theorem wignerW_weylDisplacement (α : ℂ) (ψ : FockSpace) (r : ℝ × ℝ) :
    wignerW (weylDisplacement α ψ) r =
      wignerW ψ (r.1 - Real.sqrt 2 * α.re, r.2 - Real.sqrt 2 * α.im) := by
  unfold wignerW
  rw [wignerInner_weylDisplacement]
  congr 3
  unfold phaseToComplex
  have hs : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.div_ofReal_re, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, add_zero]
    field_simp [hs]
  · simp only [Complex.sub_im, Complex.div_ofReal_im, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero, zero_add]
    field_simp [hs]

/-- Exact Wigner `L¹`-norm invariance under Weyl displacement `D(α)`. -/
theorem wignerL1Norm_weylDisplacement (α : ℂ) (ψ : FockSpace) :
    wignerL1Norm (weylDisplacement α ψ) = wignerL1Norm ψ := by
  unfold wignerL1Norm
  simp_rw [wignerW_weylDisplacement]
  have heq : (fun r : ℝ × ℝ => |wignerW ψ (r.1 - Real.sqrt 2 * α.re, r.2 - Real.sqrt 2 * α.im)|) =
      fun r : ℝ × ℝ => |wignerW ψ (r + (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im)))| := by
    ext ⟨x, y⟩; simp only [Prod.mk_add_mk, sub_eq_add_neg]
  rw [heq]
  exact integral_add_right_eq_self (fun r : ℝ × ℝ => |wignerW ψ r|)
    (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im))

/-- Exact Bargmann action of the displaced parity operator `D(α) Π D(α)†`. -/
theorem bargmann_wignerOp (α : ℂ) (ψ : FockSpace) (z : ℂ) :
    bargmann (weylDisplacement α (parityOp ((weylDisplacement α).symm ψ))) z =
      (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * Complex.exp (2 * α * z) *
        bargmann ψ (2 * starRingEnd ℂ α - z) := by
  rw [bargmann_weylDisplacement, bargmann_parityOp, weylDisplacement_symm, bargmann_weylDisplacement]
  rw [norm_neg, map_neg]
  have harg : -(z - starRingEnd ℂ α) - -starRingEnd ℂ α = 2 * starRingEnd ℂ α - z := by ring
  rw [harg]
  have hnorm : ((‖α‖ ^ 2 : ℝ) : ℂ) = α * starRingEnd ℂ α := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hexp_real : (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) =
      Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ)) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, Complex.ofReal_exp]
    congr 1; push_cast; ring
  have hexp2 : (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) = Complex.exp (-2 * ((‖α‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  calc (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (α * z) *
        ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * Complex.exp (-α * -(z - starRingEnd ℂ α)) *
          bargmann ψ (2 * starRingEnd ℂ α - z))
      = ((Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ) * (Real.exp (-(‖α‖ ^ 2 / 2)) : ℂ)) *
        (Complex.exp (α * z) * Complex.exp (-α * -(z - starRingEnd ℂ α))) *
          bargmann ψ (2 * starRingEnd ℂ α - z) := by ring
    _ = Complex.exp (-((‖α‖ ^ 2 : ℝ) : ℂ) + α * z + -α * -(z - starRingEnd ℂ α)) *
          bargmann ψ (2 * starRingEnd ℂ α - z) := by
        rw [hexp_real, ← Complex.exp_add, ← Complex.exp_add]; congr 2; ring
    _ = Complex.exp (-2 * ((‖α‖ ^ 2 : ℝ) : ℂ) + 2 * α * z) *
          bargmann ψ (2 * starRingEnd ℂ α - z) := by
        congr 2; rw [hnorm]; ring
    _ = (Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * Complex.exp (2 * α * z) *
          bargmann ψ (2 * starRingEnd ℂ α - z) := by
        rw [Complex.exp_add, ← hexp2]

/-- Exact Bargmann-integral Wigner representation for ALL `φ, ψ ∈ ℓ²(ℕ, ℂ)` and `α ∈ ℂ`. -/
theorem wignerInner_eq_bargmann_integral (φ ψ : FockSpace) (α : ℂ) :
    wignerInner φ ψ α =
      ∫ p : ℝ × ℝ, (gaussDensity p : ℂ) *
        (starRingEnd ℂ (bargmann φ ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
            bargmann ψ (2 * starRingEnd ℂ α - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))) := by
  unfold wignerInner
  rw [inner_eq_bargmann_integral]
  congr 1; ext p
  rw [bargmann_wignerOp]

/-! ### Section 2: Complex-Shifted 1D Gaussian Moments -/

lemma integrable_pow_mul_cexp_neg_sq_add {a : ℝ} (ha : 0 < a) (c : ℂ) (k : ℕ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) volume := by
  have hcont : Continuous (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) :=
    (Complex.continuous_ofReal.pow k).mul
      (Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.pow 2)).add
        (continuous_const.mul Complex.continuous_ofReal)))
  have hnorm : ∀ x : ℝ, ‖(x : ℂ) ^ k * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))‖ =
      |x| ^ k * Real.exp (-a * x ^ 2 + c.re * x) := by
    intro x
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2; simp [Complex.add_re, Complex.mul_re, sq]
  have hquad : ∀ x : ℝ, -a * x ^ 2 + c.re * x ≤ -(a / 2) * x ^ 2 + c.re ^ 2 / (2 * a) := by
    intro x
    have hsq : 0 ≤ (a * x - c.re) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (-(a / 2) * x ^ 2 + c.re ^ 2 / (2 * a)) - (-a * x ^ 2 + c.re * x) = (a * x - c.re) ^ 2 / (2 * a) := by
      field_simp [ha.ne']; ring
    linarith
  have hbd_pow : ∃ C : ℝ, ∀ x : ℝ, |x| ^ k * Real.exp (-(a / 4) * x ^ 2) ≤ C := by
    have hlim : Tendsto (fun t : ℝ => t ^ k * Real.exp (-(a / 4) * t ^ 2)) atTop (𝓝 0) := by
      have hsq : Tendsto (fun t : ℝ => (a / 4) * t ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
      have h1 : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) atTop (𝓝 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
      have h2 : Tendsto (fun t : ℝ => (4 / a) ^ k * (((a / 4) * t ^ 2) ^ k * Real.exp (-((a / 4) * t ^ 2)))) atTop (𝓝 0) := by
        simpa using (h1.comp hsq).const_mul ((4 / a) ^ k)
      refine squeeze_zero_norm' ?_ h2
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      have htk : t ^ k ≤ t ^ (2 * k) := by
        have h1t : (1 : ℝ) ≤ t ^ k := one_le_pow₀ ht
        have : t ^ k * 1 ≤ t ^ k * t ^ k := mul_le_mul_of_nonneg_left h1t (by positivity)
        simpa [← pow_add, two_mul] using this
      have ht2 : (4 / a) ^ k * (((a / 4) * t ^ 2) ^ k * Real.exp (-((a / 4) * t ^ 2))) =
          t ^ (2 * k) * Real.exp (-(a / 4) * t ^ 2) := by
        rw [← mul_assoc, ← mul_pow, show (4 / a) * ((a / 4) * t ^ 2) = t ^ 2 by field_simp [ha.ne'],
            ← pow_mul, mul_comm 2 k, neg_mul]
      rw [ht2]
      exact mul_le_mul_of_nonneg_right htk (Real.exp_nonneg _)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim 1 (by norm_num)
    have hbd_icc : BddAbove ((fun t : ℝ => t ^ k * Real.exp (-(a / 4) * t ^ 2)) '' Set.Icc 0 (max M 0)) :=
      isCompact_Icc.bddAbove_image
        ((continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))).continuousOn
    obtain ⟨C₀, hC₀⟩ := hbd_icc
    refine ⟨max C₀ 1, fun x => ?_⟩
    have hax : |x| ^ 2 = x ^ 2 := sq_abs x
    rw [← hax]
    by_cases hle : |x| ≤ max M 0
    · exact le_trans (hC₀ ⟨|x|, ⟨abs_nonneg x, hle⟩, rfl⟩) (le_max_left _ _)
    · have hgt : M ≤ |x| := le_trans (le_max_left _ _) (le_of_not_ge hle)
      have hd := hM |x| hgt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
      exact le_trans hd.le (le_max_right _ _)
  obtain ⟨C, hC⟩ := hbd_pow
  have hdom : Integrable (fun x : ℝ => (C * Real.exp (c.re ^ 2 / (2 * a))) * Real.exp (-(a / 4) * x ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : (0 : ℝ) < a / 4)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [hnorm]
  calc |x| ^ k * Real.exp (-a * x ^ 2 + c.re * x)
      ≤ |x| ^ k * Real.exp (-(a / 2) * x ^ 2 + c.re ^ 2 / (2 * a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hquad x)) (by positivity)
    _ = (|x| ^ k * Real.exp (-(a / 4) * x ^ 2)) * Real.exp (c.re ^ 2 / (2 * a)) * Real.exp (-(a / 4) * x ^ 2) := by
        rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ (C * Real.exp (c.re ^ 2 / (2 * a))) * Real.exp (-(a / 4) * x ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
        exact mul_le_mul_of_nonneg_right (hC x) (Real.exp_nonneg _)

lemma tendsto_pow_mul_cexp_neg_sq_add_atTop {a : ℝ} (ha : 0 < a) (c : ℂ) (k : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : ∀ x : ℝ, ‖(x : ℂ) ^ k * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))‖ =
      |x| ^ k * Real.exp (-a * x ^ 2 + c.re * x) := by
    intro x
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2; simp [Complex.add_re, Complex.mul_re, sq]
  simp_rw [hnorm]
  have hquad : ∀ x : ℝ, -a * x ^ 2 + c.re * x ≤ -(a / 2) * x ^ 2 + c.re ^ 2 / (2 * a) := by
    intro x
    have hsq : 0 ≤ (a * x - c.re) ^ 2 / (2 * a) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : (-(a / 2) * x ^ 2 + c.re ^ 2 / (2 * a)) - (-a * x ^ 2 + c.re * x) = (a * x - c.re) ^ 2 / (2 * a) := by
      field_simp [ha.ne']; ring
    linarith
  have hsq : Tendsto (fun t : ℝ => (a / 2) * t ^ 2) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop (by positivity)
  have h1 : Tendsto (fun u : ℝ => u ^ k * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun t : ℝ => ((2 / a) ^ k * Real.exp (c.re ^ 2 / (2 * a))) *
      (((a / 2) * t ^ 2) ^ k * Real.exp (-((a / 2) * t ^ 2)))) atTop (𝓝 0) := by
    simpa using (h1.comp hsq).const_mul ((2 / a) ^ k * Real.exp (c.re ^ 2 / (2 * a)))
  refine squeeze_zero_norm' ?_ h2
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  rw [Real.norm_of_nonneg (by positivity), abs_of_pos (by linarith)]
  have htk : t ^ k ≤ t ^ (2 * k) := by
    have h1t : (1 : ℝ) ≤ t ^ k := one_le_pow₀ ht
    have : t ^ k * 1 ≤ t ^ k * t ^ k := mul_le_mul_of_nonneg_left h1t (by positivity)
    simpa [← pow_add, two_mul] using this
  calc t ^ k * Real.exp (-a * t ^ 2 + c.re * t)
      ≤ t ^ k * Real.exp (-(a / 2) * t ^ 2 + c.re ^ 2 / (2 * a)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hquad t)) (by positivity)
    _ ≤ t ^ (2 * k) * Real.exp (-(a / 2) * t ^ 2 + c.re ^ 2 / (2 * a)) :=
        mul_le_mul_of_nonneg_right htk (Real.exp_nonneg _)
    _ = ((2 / a) ^ k * Real.exp (c.re ^ 2 / (2 * a))) *
          (((a / 2) * t ^ 2) ^ k * Real.exp (-((a / 2) * t ^ 2))) := by
        rw [Real.exp_add, mul_pow, ← pow_mul, mul_comm 2 k]
        have hcancel : (2 / a) ^ k * (a / 2) ^ k = 1 := by
          rw [← mul_pow, show (2 / a) * (a / 2) = 1 by field_simp [ha.ne'], one_pow]
        calc t ^ (k * 2) * (Real.exp (-(a / 2) * t ^ 2) * Real.exp (c.re ^ 2 / (2 * a)))
            = ((2 / a) ^ k * (a / 2) ^ k) * (t ^ (k * 2) * (Real.exp (-(a / 2) * t ^ 2) * Real.exp (c.re ^ 2 / (2 * a)))) := by
              rw [hcancel, one_mul]
          _ = (2 / a) ^ k * Real.exp (c.re ^ 2 / (2 * a)) * ((a / 2) ^ k * t ^ (k * 2) * Real.exp (-((a / 2) * t ^ 2))) := by
              rw [neg_mul]; ring

lemma tendsto_pow_mul_cexp_neg_sq_add_atBot {a : ℝ} (ha : 0 < a) (c : ℂ) (k : ℕ) :
    Tendsto (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) atBot (𝓝 0) := by
  have htop := tendsto_pow_mul_cexp_neg_sq_add_atTop ha (-c) k
  have hcomp := (htop.comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℂ) ^ k)
  simp only [mul_zero] at hcomp
  refine hcomp.congr (fun x => ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_neg, neg_sq, neg_eq_neg_one_mul (x : ℂ), mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow]
  have hm : (-1 : ℂ) * -1 = 1 := by norm_num
  rw [hm, one_pow, one_mul]
  congr 2; ring

lemma integral_cexp_neg_real_sq_add {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ x : ℝ, Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) =
      (Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (c ^ 2 / (4 * (a : ℂ))) := by
  have hq := integral_cexp_quadratic (b := -(a : ℂ)) (by simpa using ha) c 0
  simp only [add_zero, neg_neg, zero_sub] at hq
  rw [hq]
  congr 1
  · rw [← Complex.ofReal_div, Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  · congr 1; ring

lemma integral_mul_cexp_neg_real_sq_add {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ x : ℝ, (x : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) =
      (c / (2 * (a : ℂ))) * ((Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (c ^ 2 / (4 * (a : ℂ)))) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)))
        ((-(2 * (a : ℂ)) * (x : ℂ) + c) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) x := by
    intro x
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => -(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) (-(2 * (a : ℂ)) * (x : ℂ) + c) x := by
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        have h := hid.fun_pow 2
        rwa [show (2 : ℕ) * (x : ℂ) ^ (2 - 1) * 1 = 2 * (x : ℂ) by norm_num] at h
      have h2 := (hp.const_mul (-(a : ℂ))).fun_add (hid.const_mul c)
      rwa [show -(a : ℂ) * (2 * (x : ℂ)) + c * 1 = -(2 * (a : ℂ)) * (x : ℂ) + c by ring] at h2
    have h2 := h1.cexp
    rwa [mul_comm] at h2
  have hint0 := integrable_pow_mul_cexp_neg_sq_add ha c 0
  have hint1 := integrable_pow_mul_cexp_neg_sq_add ha c 1
  simp only [pow_zero, one_mul] at hint0
  simp only [pow_one] at hint1
  have heq : (fun x : ℝ => (-(2 * (a : ℂ)) * (x : ℂ) + c) *
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) =
      fun x : ℝ => -(2 * (a : ℂ)) * ((x : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) +
        c * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) := by
    ext x; ring
  have hint_d : Integrable (fun x : ℝ => (-(2 * (a : ℂ)) * (x : ℂ) + c) *
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) volume := by
    rw [heq]; exact (hint1.const_mul _).add (hint0.const_mul _)
  have htop : Tendsto (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_cexp_neg_sq_add_atTop ha c 0
  have hbot : Tendsto (fun t : ℝ => Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))) atBot (𝓝 0) := by
    simpa using tendsto_pow_mul_cexp_neg_sq_add_atBot ha c 0
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint_d hbot htop
  rw [sub_self, heq, integral_add (hint1.const_mul _) (hint0.const_mul _),
      integral_const_mul, integral_const_mul, integral_cexp_neg_real_sq_add ha c] at hftc
  have ha_ne : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne')
  apply mul_left_cancel₀ ha_ne
  have hcancel : (2 * (a : ℂ)) * (c / (2 * (a : ℂ))) = c := mul_div_cancel₀ c ha_ne
  rw [← mul_assoc, hcancel]
  linear_combination -hftc

lemma integral_sq_mul_cexp_neg_real_sq_add {a : ℝ} (ha : 0 < a) (c : ℂ) :
    ∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) =
      (1 / (2 * (a : ℂ)) + c ^ 2 / (4 * (a : ℂ) ^ 2)) *
        ((Real.sqrt (Real.pi / a) : ℂ) * Complex.exp (c ^ 2 / (4 * (a : ℂ)))) := by
  have hderiv : ∀ x : ℝ,
      HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)))
        ((1 - 2 * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) x := by
    intro x
    have hid : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 x := by
      simpa using (hasDerivAt_id x).ofReal_comp
    have h1 : HasDerivAt (fun t : ℝ => -(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ)) (-(2 * (a : ℂ)) * (x : ℂ) + c) x := by
      have hp : HasDerivAt (fun t : ℝ => (t : ℂ) ^ 2) (2 * (x : ℂ)) x := by
        have h := hid.fun_pow 2
        rwa [show (2 : ℕ) * (x : ℂ) ^ (2 - 1) * 1 = 2 * (x : ℂ) by norm_num] at h
      have h2 := (hp.const_mul (-(a : ℂ))).fun_add (hid.const_mul c)
      rwa [show -(a : ℂ) * (2 * (x : ℂ)) + c * 1 = -(2 * (a : ℂ)) * (x : ℂ) + c by ring] at h2
    have hprod := hid.fun_mul h1.cexp
    rwa [show (1 : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) +
        (x : ℂ) * (Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) * (-(2 * (a : ℂ)) * (x : ℂ) + c)) =
        (1 - 2 * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) *
          Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) by ring] at hprod
  have hint0 := integrable_pow_mul_cexp_neg_sq_add ha c 0
  have hint1 := integrable_pow_mul_cexp_neg_sq_add ha c 1
  have hint2 := integrable_pow_mul_cexp_neg_sq_add ha c 2
  simp only [pow_zero, one_mul] at hint0
  simp only [pow_one] at hint1
  have heq : (fun x : ℝ => (1 - 2 * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) *
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) =
      fun x : ℝ => Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) +
        (-(2 * (a : ℂ)) * ((x : ℂ) ^ 2 * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) +
          c * ((x : ℂ) * Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)))) := by
    ext x; ring
  have hint_d : Integrable (fun x : ℝ => (1 - 2 * (a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ)) *
      Complex.exp (-(a : ℂ) * (x : ℂ) ^ 2 + c * (x : ℂ))) volume := by
    rw [heq]; exact hint0.add ((hint2.const_mul _).add (hint1.const_mul _))
  have htop : Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))) atTop (𝓝 0) := by
    simpa using tendsto_pow_mul_cexp_neg_sq_add_atTop ha c 1
  have hbot : Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (-(a : ℂ) * (t : ℂ) ^ 2 + c * (t : ℂ))) atBot (𝓝 0) := by
    simpa using tendsto_pow_mul_cexp_neg_sq_add_atBot ha c 1
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint_d hbot htop
  rw [sub_self, heq, integral_add hint0 ((hint2.const_mul _).fun_add (hint1.const_mul _)),
      integral_add (hint2.const_mul _) (hint1.const_mul _), integral_const_mul, integral_const_mul,
      integral_cexp_neg_real_sq_add ha c, integral_mul_cexp_neg_real_sq_add ha c] at hftc
  have ha_ne : (2 * (a : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ha.ne')
  apply mul_left_cancel₀ ha_ne
  have hkey : (2 * (a : ℂ)) * (1 / (2 * (a : ℂ)) + c ^ 2 / (4 * (a : ℂ) ^ 2)) =
      1 + c * (c / (2 * (a : ℂ))) := by
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
    ring
  rw [← mul_assoc, hkey]
  linear_combination -hftc

/-! ### Section 3: Squeezed Single-Photon State `S(r)|1⟩` in `FockSpace` -/

/-- Fock coefficients of the squeezed single-photon state `S(r)|1⟩`. -/
def squeezedOnePhotonCoeff (r : ℝ) (n : ℕ) : ℂ :=
  if n % 2 = 1 then
    let k := n / 2
    (((Real.cosh r) ^ (-(3 / 2 : ℝ)) * Real.sqrt (Nat.factorial (2 * k + 1)) /
      ((2 : ℝ) ^ k * (Nat.factorial k : ℝ)) * (Real.tanh r) ^ k : ℝ) : ℂ)
  else 0

lemma odd_factorial_ratio_le (k : ℕ) :
    (Nat.factorial (2 * k + 1) : ℝ) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) ≤ (2 * k + 1 : ℝ) := by
  induction k with
  | zero => norm_num
  | succ m ih =>
    have hstep : (Nat.factorial (2 * (m + 1) + 1) : ℝ) / ((4 : ℝ) ^ (m + 1) * (Nat.factorial (m + 1) : ℝ) ^ 2) =
        ((2 * m + 3 : ℝ) / (2 * m + 2 : ℝ)) *
          ((Nat.factorial (2 * m + 1) : ℝ) / ((4 : ℝ) ^ m * (Nat.factorial m : ℝ) ^ 2)) := by
      have hf1 : Nat.factorial (2 * (m + 1) + 1) = (2 * m + 3) * ((2 * m + 2) * Nat.factorial (2 * m + 1)) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
      have hf2 : Nat.factorial (m + 1) = (m + 1) * Nat.factorial m := Nat.factorial_succ m
      rw [hf1, hf2, pow_succ]
      push_cast
      have hne1 : (4 : ℝ) ^ m ≠ 0 := by positivity
      have hne2 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hne3 : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      ring
    rw [hstep]
    have hmul : ((2 * m + 3 : ℝ) / (2 * m + 2 : ℝ)) * (2 * m + 1 : ℝ) ≤ (2 * ((m + 1 : ℕ) : ℝ) + 1 : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * m + 2)]
      push_cast; nlinarith
    exact le_trans (mul_le_mul_of_nonneg_left ih (by positivity)) hmul

lemma abs_tanh_lt_one (r : ℝ) : |Real.tanh r| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos r), div_lt_one (Real.cosh_pos r)]
  have h1 := Real.cosh_sq_sub_sinh_sq r
  have hpos : 0 < Real.cosh r := Real.cosh_pos r
  have hlt : Real.sinh r ^ 2 < Real.cosh r ^ 2 := by linarith
  rw [← sq_abs (Real.sinh r), ← sq_abs (Real.cosh r)] at hlt
  have habs : |Real.sinh r| < |Real.cosh r| := by nlinarith [abs_nonneg (Real.sinh r), abs_nonneg (Real.cosh r)]
  rwa [abs_of_pos hpos] at habs

lemma squeezedOnePhotonCoeff_memℓp (r : ℝ) : Memℓp (squeezedOnePhotonCoeff r) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have hq : |Real.tanh r| < 1 := abs_tanh_lt_one r
  have hgeom : Summable (fun n : ℕ => ((n : ℝ) + 1) * |Real.tanh r| ^ n) := by
    have h1 : Summable (fun n : ℕ => |Real.tanh r| ^ n) :=
      summable_geometric_of_lt_one (abs_nonneg _) hq
    have h2 : Summable (fun n : ℕ => (n : ℝ) * |Real.tanh r| ^ n) := by
      set q := |Real.tanh r|
      let ρ := (q + 1) / 2
      have hq0 : 0 ≤ q := abs_nonneg _
      have hρ_lt : ρ < 1 := by dsimp [ρ]; linarith
      have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
      by_cases hq_zero : q = 0
      · refine (summable_zero (α := ℝ)).congr (fun n => ?_)
        cases n with
        | zero => simp
        | succ m => simp [hq_zero]
      · have hq_pos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
        have hr_lt : q / ρ < 1 := by rw [div_lt_one hρ_pos]; dsimp [ρ]; linarith
        have hlim : Tendsto (fun n : ℕ => (n : ℝ) * (q / ρ) ^ n) atTop (𝓝 0) :=
          tendsto_self_mul_const_pow_of_lt_one (by positivity) hr_lt
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 (by norm_num)
        have hdom : Summable (fun n : ℕ => ρ ^ n) := summable_geometric_of_lt_one hρ_pos.le hρ_lt
        refine Summable.of_norm_bounded_eventually (g := fun n => ρ ^ n) hdom ?_
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [eventually_ge_atTop N] with n hn
        rw [Real.norm_of_nonneg (by positivity)]
        have hd := hN n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
        have hmul : (n : ℝ) * q ^ n = ((n : ℝ) * (q / ρ) ^ n) * ρ ^ n := by
          rw [div_pow, mul_assoc, div_mul_cancel₀ _ (by positivity)]
        rw [hmul]
        exact le_trans (mul_le_mul_of_nonneg_right hd.le (by positivity)) (by linarith)
    exact (h2.add h1).congr (fun n => by ring)
  -- Shift by 1 so index n = 2k+1 maps to n - 1 = 2k
  have hgeom_shift : Summable (fun n : ℕ => ((n : ℝ) + 1) * |Real.tanh r| ^ (n - 1)) := by
    rw [← summable_nat_add_iff 1]
    have h := (hgeom.mul_left 2)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) h
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hle : (n : ℝ) + 1 + 1 ≤ 2 * ((n : ℝ) + 1) := by linarith
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hle (pow_nonneg (abs_nonneg _) _)
  set C : ℝ := (Real.cosh r) ^ (-(3 : ℝ))
  have hdom : Summable (fun n : ℕ => C * (((n : ℝ) + 1) * |Real.tanh r| ^ (n - 1))) :=
    hgeom_shift.mul_left C
  have hC_nn : 0 ≤ C := Real.rpow_nonneg (Real.cosh_pos r).le _
  refine Summable.of_nonneg_of_le (fun n => by rw [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two]; exact sq_nonneg _) (fun n => ?_) hdom
  have h2 : ((2 : ENNReal).toReal) = (2 : ℝ) := by norm_num
  rw [h2, Real.rpow_two]
  unfold squeezedOnePhotonCoeff
  split_ifs with hodd
  · set k := n / 2
    have hn_eq : 2 * k + 1 = n := by omega
    have hnm1 : n - 1 = 2 * k := by omega
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, ← pow_mul, mul_comm k 2, pow_mul,
        show (2 : ℝ) ^ 2 = 4 by norm_num, ← Real.rpow_natCast ((Real.cosh r) ^ (-(3 / 2 : ℝ))) 2,
        ← Real.rpow_mul (Real.cosh_pos r).le, show -(3 / 2 : ℝ) * (2 : ℕ) = -(3 : ℝ) by push_cast; ring]
    have hrat := odd_factorial_ratio_le k
    have ht_pow : (Real.tanh r ^ k) ^ 2 = |Real.tanh r| ^ (2 * k) := by
      rw [← pow_mul, mul_comm k 2, pow_mul, ← sq_abs, ← pow_mul, mul_comm 2 k]
    rw [ht_pow, hnm1]
    have hC0 : 0 ≤ C := hC_nn
    have hle_n : (2 * k + 1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : ((2 * k + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
      push_cast at this; linarith
    calc C * (Nat.factorial (2 * k + 1) : ℝ) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) * |Real.tanh r| ^ (2 * k)
        = C * ((Nat.factorial (2 * k + 1) : ℝ) / ((4 : ℝ) ^ k * (Nat.factorial k : ℝ) ^ 2) * |Real.tanh r| ^ (2 * k)) := by ring
      _ ≤ C * (((n : ℝ) + 1) * |Real.tanh r| ^ (2 * k)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_trans hrat hle_n) (by positivity)) hC0
  · simp; exact mul_nonneg hC_nn (by positivity)

/-- The squeezed single-photon Fock state `S(r)|1⟩ ∈ ℓ²(ℕ, ℂ)` for any `r ∈ ℝ`. -/
def squeezedOnePhoton (r : ℝ) : FockSpace :=
  ⟨squeezedOnePhotonCoeff r, squeezedOnePhotonCoeff_memℓp r⟩

/-- Exact Bargmann entire function of `S(r)|1⟩`:
    `F_{1,r}(z) = (cosh r)^(-3/2) * z * exp((tanh r / 2) * z²)`. -/
theorem bargmann_squeezedOnePhoton (r : ℝ) (z : ℂ) :
    bargmann (squeezedOnePhoton r) z =
      (((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * z * Complex.exp ((Real.tanh r / 2 : ℂ) * z ^ 2) := by
  unfold bargmann squeezedOnePhoton
  -- Only odd indices n = 2k + 1 contribute; √((2k+1)!) cancels identically!
  have hodd_sum : (∑' n : ℕ, squeezedOnePhotonCoeff r n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) =
      ∑' k : ℕ, squeezedOnePhotonCoeff r (2 * k + 1) * z ^ (2 * k + 1) / (Real.sqrt (Nat.factorial (2 * k + 1)) : ℂ) := by
    have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp only at h; omega
    rw [← tsum_subtype_eq_of_support_subset (s := Set.range (fun k : ℕ => 2 * k + 1))]
    · rw [← (Equiv.ofInjective (fun k : ℕ => 2 * k + 1) hinj).tsum_eq]
      rfl
    · intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      unfold squeezedOnePhotonCoeff at hn
      by_cases hmod : n % 2 = 1
      · exact ⟨n / 2, by dsimp only; omega⟩
      · simp [hmod] at hn
  change (∑' n : ℕ, squeezedOnePhotonCoeff r n * z ^ n / (Real.sqrt (Nat.factorial n) : ℂ)) = _
  rw [hodd_sum]
  have hterm : ∀ k : ℕ,
      squeezedOnePhotonCoeff r (2 * k + 1) * z ^ (2 * k + 1) / (Real.sqrt (Nat.factorial (2 * k + 1)) : ℂ) =
      ((((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * z) * (((Real.tanh r / 2 : ℂ) * z ^ 2) ^ k / (Nat.factorial k : ℂ)) := by
    intro k
    unfold squeezedOnePhotonCoeff
    have hmod : (2 * k + 1) % 2 = 1 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [hmod, ↓reduceIte, hdiv]
    have hsq_ne : (Real.sqrt (Nat.factorial (2 * k + 1)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))
    have hpow_z : z ^ (2 * k + 1) = z * (z ^ 2) ^ k := by rw [pow_succ, pow_mul]; ring
    rw [hpow_z]
    push_cast
    rw [mul_pow, div_pow]
    field_simp [hsq_ne]
  simp_rw [hterm]
  have hexp_sum : (∑' k : ℕ, ((Real.tanh r / 2 : ℂ) * z ^ 2) ^ k / (Nat.factorial k : ℂ)) =
      Complex.exp ((Real.tanh r / 2 : ℂ) * z ^ 2) := by
    rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  rw [tsum_mul_left, hexp_sum]


lemma one_sub_tanh_pos (r : ℝ) : 0 < 1 - Real.tanh r := by
  have h := (abs_lt.mp (abs_tanh_lt_one r)).2; linarith

lemma one_add_tanh_pos (r : ℝ) : 0 < 1 + Real.tanh r := by
  have h := (abs_lt.mp (abs_tanh_lt_one r)).1; linarith

lemma one_sub_tanh_eq (r : ℝ) : 1 - Real.tanh r = Real.exp (-r) / Real.cosh r := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hc : (Real.exp r + Real.exp (-r)) / 2 ≠ 0 := by positivity
  field_simp [hc]; ring

lemma one_add_tanh_eq (r : ℝ) : 1 + Real.tanh r = Real.exp r / Real.cosh r := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hc : (Real.exp r + Real.exp (-r)) / 2 ≠ 0 := by positivity
  field_simp [hc]; ring

lemma one_sub_tanh_mul_one_add_tanh (r : ℝ) :
    (1 - Real.tanh r) * (1 + Real.tanh r) = (Real.cosh r) ^ (-2 : ℤ) := by
  rw [one_sub_tanh_eq, one_add_tanh_eq, zpow_neg, zpow_two]
  have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  have hexp : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  field_simp [hc]; linarith [hexp]

/-- The squeezed single-photon state `S(r)|1⟩ ∈ ℓ²(ℕ, ℂ)` has exact unit norm `‖S(r)|1⟩‖ = 1`. -/
theorem squeezedOnePhoton_norm (r : ℝ) : ‖squeezedOnePhoton r‖ = 1 := by
  have h1 : ‖squeezedOnePhoton r‖ ^ 2 = 1 := by
    have hinner := inner_eq_bargmann_integral (squeezedOnePhoton r) (squeezedOnePhoton r)
    set A : ℝ := 1 - Real.tanh r
    set B : ℝ := 1 + Real.tanh r
    have hA : 0 < A := one_sub_tanh_pos r
    have hB : 0 < B := one_add_tanh_pos r
    have hfactor : ∀ p : ℝ × ℝ,
        (gaussDensity p : ℂ) *
          (starRingEnd ℂ (bargmann (squeezedOnePhoton r) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
            bargmann (squeezedOnePhoton r) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) =
        (((Real.cosh r) ^ (-(3 : ℝ)) / Real.pi : ℝ) : ℂ) *
          (((p.1 : ℂ) ^ 2 * Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + 0 * (p.1 : ℂ))) *
            Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + 0 * (p.2 : ℂ)) +
          Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + 0 * (p.1 : ℂ)) *
            ((p.2 : ℂ) ^ 2 * Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + 0 * (p.2 : ℂ)))) := by
      intro ⟨u, v⟩
      rw [bargmann_squeezedOnePhoton]
      unfold gaussDensity
      have hconj_z : starRingEnd ℂ ((u : ℂ) + (v : ℂ) * Complex.I) = (u : ℂ) - (v : ℂ) * Complex.I := by
        simp [sub_eq_add_neg]
      have hconj_exp : starRingEnd ℂ (Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2)) =
          Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) := by
        rw [← Complex.exp_conj, map_mul, map_pow, hconj_z, map_div₀, Complex.conj_ofReal, map_ofNat]
      have hc3 : (((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
          (((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (Real.cosh_pos r)]
        congr 2; norm_num
      have hzz : ((u : ℂ) - (v : ℂ) * Complex.I) * ((u : ℂ) + (v : ℂ) * Complex.I) = (u : ℂ) ^ 2 + (v : ℂ) ^ 2 := by
        ring_nf; rw [Complex.I_sq]; ring
      have hexp_comb : (Real.exp (-(u ^ 2 + v ^ 2)) : ℂ) *
          (Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) *
            Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2)) =
          Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + 0 * (u : ℂ)) *
            Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + 0 * (v : ℂ)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1
        dsimp only [A, B]; push_cast
        ring_nf; rw [Complex.I_sq]; ring
      simp only [map_mul, Complex.conj_ofReal, hconj_z, hconj_exp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
      calc (1 / (Real.pi : ℂ) * (Real.exp (-(u ^ 2 + v ^ 2)) : ℂ)) *
            ((((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) *
              Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) *
              ((((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) *
                Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2)))
          = ((((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) / (Real.pi : ℂ)) *
            (((u : ℂ) - (v : ℂ) * Complex.I) * ((u : ℂ) + (v : ℂ) * Complex.I)) *
            ((Real.exp (-(u ^ 2 + v ^ 2)) : ℂ) *
              (Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) *
                Complex.exp ((Real.tanh r / 2 : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2))) := by ring
        _ = ((((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) / (Real.pi : ℂ)) * ((u : ℂ) ^ 2 + (v : ℂ) ^ 2) *
            (Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + 0 * (u : ℂ)) *
              Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + 0 * (v : ℂ))) := by rw [hc3, hzz, hexp_comb]
        _ = _ := by ring
    simp_rw [hfactor] at hinner
    rw [integral_const_mul] at hinner
    have hintA0 := integrable_pow_mul_cexp_neg_sq_add hA 0 0
    have hintA2 := integrable_pow_mul_cexp_neg_sq_add hA 0 2
    have hintB0 := integrable_pow_mul_cexp_neg_sq_add hB 0 0
    have hintB2 := integrable_pow_mul_cexp_neg_sq_add hB 0 2
    simp only [pow_zero, one_mul] at hintA0 hintB0
    have hprod1 : Integrable (fun p : ℝ × ℝ =>
        ((p.1 : ℂ) ^ 2 * Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + 0 * (p.1 : ℂ))) *
          Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + 0 * (p.2 : ℂ))) volume := by
      rw [Measure.volume_eq_prod]; exact hintA2.mul_prod hintB0
    have hprod2 : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + 0 * (p.1 : ℂ)) *
          ((p.2 : ℂ) ^ 2 * Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + 0 * (p.2 : ℂ)))) volume := by
      rw [Measure.volume_eq_prod]; exact hintA0.mul_prod hintB2
    rw [integral_add hprod1 hprod2, Measure.volume_eq_prod,
        integral_prod_mul (f := fun u : ℝ => (u : ℂ) ^ 2 * Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + 0 * (u : ℂ)))
          (g := fun v : ℝ => Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + 0 * (v : ℂ))),
        integral_prod_mul (f := fun u : ℝ => Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + 0 * (u : ℂ)))
          (g := fun v : ℝ => (v : ℂ) ^ 2 * Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + 0 * (v : ℂ))),
        integral_sq_mul_cexp_neg_real_sq_add hA 0, integral_cexp_neg_real_sq_add hB 0,
        integral_cexp_neg_real_sq_add hA 0, integral_sq_mul_cexp_neg_real_sq_add hB 0] at hinner
    have heval : (((Real.cosh r) ^ (-(3 : ℝ)) / Real.pi : ℝ) : ℂ) *
        ((1 / (2 * (A : ℂ)) + 0 ^ 2 / (4 * (A : ℂ) ^ 2)) * ((Real.sqrt (Real.pi / A) : ℂ) * Complex.exp (0 ^ 2 / (4 * (A : ℂ)))) *
          ((Real.sqrt (Real.pi / B) : ℂ) * Complex.exp (0 ^ 2 / (4 * (B : ℂ)))) +
        (Real.sqrt (Real.pi / A) : ℂ) * Complex.exp (0 ^ 2 / (4 * (A : ℂ))) *
          ((1 / (2 * (B : ℂ)) + 0 ^ 2 / (4 * (B : ℂ) ^ 2)) * ((Real.sqrt (Real.pi / B) : ℂ) * Complex.exp (0 ^ 2 / (4 * (B : ℂ)))))) = 1 := by
      simp only [zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, Complex.exp_zero, mul_one]
      have hsq_prod : Real.sqrt (Real.pi / A) * Real.sqrt (Real.pi / B) = Real.pi * Real.cosh r := by
        rw [← Real.sqrt_mul (by positivity)]
        have hab : (Real.pi / A) * (Real.pi / B) = (Real.pi * Real.cosh r) ^ 2 := by
          have hAB := one_sub_tanh_mul_one_add_tanh r
          rw [zpow_neg, zpow_two] at hAB
          have hAB' : A * B = (Real.cosh r * Real.cosh r)⁻¹ := hAB
          have hA_ne : A ≠ 0 := hA.ne'
          have hB_ne : B ≠ 0 := hB.ne'
          have hc_ne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
          calc (Real.pi / A) * (Real.pi / B)
              = Real.pi ^ 2 / (A * B) := by rw [div_mul_div_comm, sq]
            _ = Real.pi ^ 2 / (Real.cosh r * Real.cosh r)⁻¹ := by rw [hAB']
            _ = (Real.pi * Real.cosh r) ^ 2 := by field_simp [hc_ne]
        rw [hab, Real.sqrt_sq (by positivity)]
      have hsum_inv : 1 / (2 * A) + 1 / (2 * B) = Real.cosh r ^ 2 := by
        have hAB := one_sub_tanh_mul_one_add_tanh r
        rw [zpow_neg, zpow_two] at hAB
        have hAB' : A * B = (Real.cosh r * Real.cosh r)⁻¹ := hAB
        have hA_ne : A ≠ 0 := hA.ne'
        have hB_ne : B ≠ 0 := hB.ne'
        have hadd : A + B = 2 := by dsimp [A, B]; ring
        have hc_ne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
        calc 1 / (2 * A) + 1 / (2 * B)
            = (A + B) / (2 * (A * B)) := by field_simp [hA_ne, hB_ne]; ring
          _ = 2 / (2 * (Real.cosh r * Real.cosh r)⁻¹) := by rw [hadd, hAB']
          _ = Real.cosh r ^ 2 := by field_simp [hc_ne]
      have hc3_mul : (Real.cosh r) ^ (-(3 : ℝ)) * (Real.cosh r ^ 2 * Real.cosh r) = 1 := by
        rw [← pow_succ, ← Real.rpow_natCast (Real.cosh r) 3, ← Real.rpow_add (Real.cosh_pos r)]
        norm_num
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hreal : ((Real.cosh r) ^ (-(3 : ℝ)) / Real.pi) * ((1 / (2 * A) + 1 / (2 * B)) * (Real.sqrt (Real.pi / A) * Real.sqrt (Real.pi / B))) = 1 := by
        rw [hsq_prod, hsum_inv]
        field_simp [Real.pi_ne_zero]
        exact hc3_mul
      have hcast := congrArg (fun x : ℝ => (x : ℂ)) hreal
      push_cast at hcast
      rw [Complex.ofReal_div]
      convert hcast using 1; ring
    rw [heval] at hinner
    have hre := congrArg RCLike.re hinner
    rw [inner_self_eq_norm_sq] at hre
    simpa using hre
  nlinarith [norm_nonneg (squeezedOnePhoton r)]

/-- Exact symplectic Wigner function of `S(r)|1⟩` at `(x, p) ∈ ℝ²`:
    `W_{S(r)|1⟩}(x, p) = (1/π) * (2(e^{-2r} x² + e^{2r} p²) - 1) * exp(-(e^{-2r} x² + e^{2r} p²))`. -/
theorem wignerW_squeezedOnePhoton (r : ℝ) (q : ℝ × ℝ) :
    wignerW (squeezedOnePhoton r) q =
      (1 / Real.pi) * (2 * (Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2) - 1) *
        Real.exp (-(Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2)) := by
  unfold wignerW
  rw [wignerInner_eq_bargmann_integral]
  set α : ℂ := phaseToComplex q
  set a : ℝ := q.1 / Real.sqrt 2
  set b : ℝ := q.2 / Real.sqrt 2
  have hα : α = (a : ℂ) + (b : ℂ) * Complex.I := by
    unfold α phaseToComplex a b; push_cast; ring
  have hα_conj : starRingEnd ℂ α = (a : ℂ) - (b : ℂ) * Complex.I := by
    rw [hα]; simp [sub_eq_add_neg]
  have hα_norm : ‖α‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [hα, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]
  set t : ℝ := Real.tanh r
  set A : ℝ := 1 - t
  set B : ℝ := 1 + t
  have hA : 0 < A := one_sub_tanh_pos r
  have hB : 0 < B := one_add_tanh_pos r
  set Cu : ℂ := 2 * (A : ℂ) * (a : ℂ) + 2 * Complex.I * (B : ℂ) * (b : ℂ)
  set Cv : ℂ := -2 * (B : ℂ) * (b : ℂ) + 2 * Complex.I * (A : ℂ) * (a : ℂ)
  set K₀ : ℂ := 2 * (a : ℂ) ^ 2 * (t : ℂ) - 2 * (a : ℂ) ^ 2 - 4 * Complex.I * (a : ℂ) * (b : ℂ) * (t : ℂ) -
    2 * (b : ℂ) ^ 2 * (t : ℂ) - 2 * (b : ℂ) ^ 2
  set Cpref : ℂ := (((Real.cosh r) ^ (-(3 : ℝ)) / Real.pi : ℝ) : ℂ) * Complex.exp K₀
  have hfactor : ∀ p : ℝ × ℝ,
      (gaussDensity p : ℂ) *
        (starRingEnd ℂ (bargmann (squeezedOnePhoton r) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
          ((Real.exp (-2 * ‖α‖ ^ 2) : ℂ) * Complex.exp (2 * α * ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)) *
            bargmann (squeezedOnePhoton r) (2 * starRingEnd ℂ α - ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)))) =
      Cpref *
        ((((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * ((p.1 : ℂ) * Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + Cu * (p.1 : ℂ))) -
            ((p.1 : ℂ) ^ 2 * Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + Cu * (p.1 : ℂ)))) *
            Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + Cv * (p.2 : ℂ))) +
         (Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + Cu * (p.1 : ℂ)) *
            ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * ((p.2 : ℂ) * Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + Cv * (p.2 : ℂ))) -
            ((p.2 : ℂ) ^ 2 * Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + Cv * (p.2 : ℂ)))))) := by
    intro ⟨u, v⟩
    rw [bargmann_squeezedOnePhoton, bargmann_squeezedOnePhoton]
    unfold gaussDensity
    have hconj_z : starRingEnd ℂ ((u : ℂ) + (v : ℂ) * Complex.I) = (u : ℂ) - (v : ℂ) * Complex.I := by
      simp [sub_eq_add_neg]
    have hconj_exp : starRingEnd ℂ (Complex.exp ((t / 2 : ℂ) * ((u : ℂ) + (v : ℂ) * Complex.I) ^ 2)) =
        Complex.exp ((t / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) := by
      rw [← Complex.exp_conj, map_mul, map_pow, hconj_z, map_div₀, Complex.conj_ofReal, map_ofNat]
    have hc3 : (((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) =
        (((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← Real.rpow_add (Real.cosh_pos r)]; congr 2; norm_num
    have hpoly : ((u : ℂ) - (v : ℂ) * Complex.I) * (2 * ((a : ℂ) - (b : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I)) =
        ((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * (u : ℂ) - (u : ℂ) ^ 2) +
        ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * (v : ℂ) - (v : ℂ) ^ 2) := by
      ring_nf; rw [Complex.I_sq]; ring
    have hexp_all : (Real.exp (-(u ^ 2 + v ^ 2)) : ℂ) * (Real.exp (-2 * (a ^ 2 + b ^ 2)) : ℂ) *
        Complex.exp (2 * ((a : ℂ) + (b : ℂ) * Complex.I) * ((u : ℂ) + (v : ℂ) * Complex.I)) *
        Complex.exp ((t / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) *
        Complex.exp ((t / 2 : ℂ) * (2 * ((a : ℂ) - (b : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I)) ^ 2) =
        Complex.exp K₀ * Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + Cu * (u : ℂ)) *
          Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + Cv * (v : ℂ)) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
          ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      dsimp only [K₀, Cu, Cv, A, B]; push_cast
      ring_nf; rw [Complex.I_sq]; ring
    simp only [map_mul, Complex.conj_ofReal, hconj_z, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_one]
    rw [hα_conj, hα_norm, hα]
    change _ = _
    rw [show (Real.tanh r : ℂ) = (t : ℂ) from rfl, hconj_exp]
    dsimp only [Cpref]
    rw [show (((Real.cosh r) ^ (-(3 : ℝ)) / Real.pi : ℝ) : ℂ) = (((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) / (Real.pi : ℂ) from Complex.ofReal_div _ _]
    calc (1 / (Real.pi : ℂ) * (Real.exp (-(u ^ 2 + v ^ 2)) : ℂ)) *
          ((((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) *
            Complex.exp ((t / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) *
            ((Real.exp (-2 * (a ^ 2 + b ^ 2)) : ℂ) *
              Complex.exp (2 * ((a : ℂ) + (b : ℂ) * Complex.I) * ((u : ℂ) + (v : ℂ) * Complex.I)) *
              ((((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) *
                (2 * ((a : ℂ) - (b : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I)) *
                Complex.exp ((t / 2 : ℂ) * (2 * ((a : ℂ) - (b : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I)) ^ 2))))
        = ((((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * (((Real.cosh r) ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) / (Real.pi : ℂ)) *
          (((u : ℂ) - (v : ℂ) * Complex.I) * (2 * ((a : ℂ) - (b : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I))) *
          ((Real.exp (-(u ^ 2 + v ^ 2)) : ℂ) * (Real.exp (-2 * (a ^ 2 + b ^ 2)) : ℂ) *
            Complex.exp (2 * ((a : ℂ) + (b : ℂ) * Complex.I) * ((u : ℂ) + (v : ℂ) * Complex.I)) *
            Complex.exp ((t / 2 : ℂ) * ((u : ℂ) - (v : ℂ) * Complex.I) ^ 2) *
            Complex.exp ((t / 2 : ℂ) * (2 * ((a : ℂ) - (b : ℂ) * Complex.I) - ((u : ℂ) + (v : ℂ) * Complex.I)) ^ 2)) := by ring
      _ = ((((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) / (Real.pi : ℂ)) *
          (((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * (u : ℂ) - (u : ℂ) ^ 2) +
            ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * (v : ℂ) - (v : ℂ) ^ 2)) *
          (Complex.exp K₀ * Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + Cu * (u : ℂ)) *
            Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + Cv * (v : ℂ))) := by rw [hc3, hpoly, hexp_all]
      _ = _ := by ring
  simp_rw [hfactor]
  rw [integral_const_mul]
  have hintA0 := integrable_pow_mul_cexp_neg_sq_add hA Cu 0
  have hintA1 := integrable_pow_mul_cexp_neg_sq_add hA Cu 1
  have hintA2 := integrable_pow_mul_cexp_neg_sq_add hA Cu 2
  have hintB0 := integrable_pow_mul_cexp_neg_sq_add hB Cv 0
  have hintB1 := integrable_pow_mul_cexp_neg_sq_add hB Cv 1
  have hintB2 := integrable_pow_mul_cexp_neg_sq_add hB Cv 2
  simp only [pow_zero, one_mul] at hintA0 hintB0
  simp only [pow_one] at hintA1 hintB1
  have hu_int : Integrable (fun u : ℝ =>
      (2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * ((u : ℂ) * Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + Cu * (u : ℂ))) -
        ((u : ℂ) ^ 2 * Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + Cu * (u : ℂ)))) volume :=
    (hintA1.const_mul _).sub hintA2
  have hv_int : Integrable (fun v : ℝ =>
      (-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * ((v : ℂ) * Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + Cv * (v : ℂ))) -
        ((v : ℂ) ^ 2 * Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + Cv * (v : ℂ)))) volume :=
    (hintB1.const_mul _).sub hintB2
  have hprod1 : Integrable (fun p : ℝ × ℝ =>
      ((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * ((p.1 : ℂ) * Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + Cu * (p.1 : ℂ))) -
        ((p.1 : ℂ) ^ 2 * Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + Cu * (p.1 : ℂ)))) *
        Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + Cv * (p.2 : ℂ))) volume := by
    rw [Measure.volume_eq_prod]; exact hu_int.mul_prod hintB0
  have hprod2 : Integrable (fun p : ℝ × ℝ =>
      Complex.exp (-(A : ℂ) * (p.1 : ℂ) ^ 2 + Cu * (p.1 : ℂ)) *
        ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * ((p.2 : ℂ) * Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + Cv * (p.2 : ℂ))) -
          ((p.2 : ℂ) ^ 2 * Complex.exp (-(B : ℂ) * (p.2 : ℂ) ^ 2 + Cv * (p.2 : ℂ))))) volume := by
    rw [Measure.volume_eq_prod]; exact hintA0.mul_prod hv_int
  rw [integral_add hprod1 hprod2, Measure.volume_eq_prod,
      integral_prod_mul (f := fun u : ℝ =>
        (2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * ((u : ℂ) * Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + Cu * (u : ℂ))) -
          ((u : ℂ) ^ 2 * Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + Cu * (u : ℂ))))
        (g := fun v : ℝ => Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + Cv * (v : ℂ))),
      integral_prod_mul (f := fun u : ℝ => Complex.exp (-(A : ℂ) * (u : ℂ) ^ 2 + Cu * (u : ℂ)))
        (g := fun v : ℝ =>
          (-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * ((v : ℂ) * Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + Cv * (v : ℂ))) -
            ((v : ℂ) ^ 2 * Complex.exp (-(B : ℂ) * (v : ℂ) ^ 2 + Cv * (v : ℂ)))),
      integral_sub (hintA1.const_mul _) hintA2, integral_const_mul,
      integral_sub (hintB1.const_mul _) hintB2, integral_const_mul,
      integral_cexp_neg_real_sq_add hA Cu, integral_mul_cexp_neg_real_sq_add hA Cu,
      integral_sq_mul_cexp_neg_real_sq_add hA Cu,
      integral_cexp_neg_real_sq_add hB Cv, integral_mul_cexp_neg_real_sq_add hB Cv,
      integral_sq_mul_cexp_neg_real_sq_add hB Cv]
  -- Algebraic simplification matching SymPy verification
  have hA_ne : (A : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hA.ne'
  have hB_ne : (B : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hB.ne'
  have hcosh_ne : (Real.cosh r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.cosh_pos r).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hA_eq : (A : ℂ) = (Real.exp (-r) : ℂ) / (Real.cosh r : ℂ) := by
    dsimp [A, t]; rw [one_sub_tanh_eq, Complex.ofReal_div]
  have hB_eq : (B : ℂ) = (Real.exp r : ℂ) / (Real.cosh r : ℂ) := by
    dsimp [B, t]; rw [one_add_tanh_eq, Complex.ofReal_div]
  have hEtot : K₀ + Cu ^ 2 / (4 * (A : ℂ)) + Cv ^ 2 / (4 * (B : ℂ)) =
      ((-(Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2) : ℝ) : ℂ) := by
    have hAB_sum : (A : ℂ) + (B : ℂ) = 2 := by dsimp [A, B]; push_cast; ring
    have hBA_sub : (B : ℂ) - (A : ℂ) = 2 * (t : ℂ) := by dsimp [A, B]; push_cast; ring
    have h2a2 : (a : ℂ) ^ 2 = (q.1 : ℂ) ^ 2 / 2 := by
      dsimp [a]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_div, Complex.ofReal_pow]; norm_num
    have h2b2 : (b : ℂ) ^ 2 = (q.2 : ℂ) ^ 2 / 2 := by
      dsimp [b]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_div, Complex.ofReal_pow]; norm_num
    have hratio1 : (A : ℂ) / (B : ℂ) = (Real.exp (-2 * r) : ℂ) := by
      rw [hA_eq, hB_eq, div_div_div_cancel_right₀ hcosh_ne, ← Complex.ofReal_div, ← Real.exp_sub]
      congr 2; ring
    have hratio2 : (B : ℂ) / (A : ℂ) = (Real.exp (2 * r) : ℂ) := by
      rw [hA_eq, hB_eq, div_div_div_cancel_right₀ hcosh_ne, ← Complex.ofReal_div, ← Real.exp_sub]
      congr 2; ring
    have hstep1 : K₀ + Cu ^ 2 / (4 * (A : ℂ)) + Cv ^ 2 / (4 * (B : ℂ)) =
        -2 * (a : ℂ) ^ 2 * ((A : ℂ) / (B : ℂ)) - 2 * (b : ℂ) ^ 2 * ((B : ℂ) / (A : ℂ)) := by
      dsimp only [K₀, Cu, Cv, A, B]
      push_cast
      have h1mt : (1 : ℂ) - (t : ℂ) ≠ 0 := by simpa [A] using hA_ne
      have h1pt : (1 : ℂ) + (t : ℂ) ≠ 0 := by simpa [B] using hB_ne
      field_simp [h1mt, h1pt]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hstep1, hratio1, hratio2, h2a2, h2b2]
    push_cast; ring
  have hsq_prod : (Real.sqrt (Real.pi / A) : ℂ) * (Real.sqrt (Real.pi / B) : ℂ) =
      (Real.pi : ℂ) * (Real.cosh r : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.sqrt_mul (by positivity)]
    have hab : (Real.pi / A) * (Real.pi / B) = (Real.pi * Real.cosh r) ^ 2 := by
      have hAB := one_sub_tanh_mul_one_add_tanh r
      rw [zpow_neg, zpow_two] at hAB
      have hAB' : A * B = (Real.cosh r * Real.cosh r)⁻¹ := hAB
      calc (Real.pi / A) * (Real.pi / B) = Real.pi ^ 2 / (A * B) := by rw [div_mul_div_comm, sq]
        _ = Real.pi ^ 2 / (Real.cosh r * Real.cosh r)⁻¹ := by rw [hAB']
        _ = (Real.pi * Real.cosh r) ^ 2 := by field_simp [(Real.cosh_pos r).ne']
    rw [hab, Real.sqrt_sq (by positivity), Complex.ofReal_mul]
  have hpoly_val : (((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (Real.cosh r : ℂ) *
      (((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * (Cu / (2 * (A : ℂ))) -
          (1 / (2 * (A : ℂ)) + Cu ^ 2 / (4 * (A : ℂ) ^ 2))) +
        ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * (Cv / (2 * (B : ℂ))) -
          (1 / (2 * (B : ℂ)) + Cv ^ 2 / (4 * (B : ℂ) ^ 2)))) =
      ((2 * (Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2) - 1 : ℝ) : ℂ) := by
    have hc2 : (((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (Real.cosh r : ℂ) = ((A : ℂ) * (B : ℂ)) := by
      have hAB := one_sub_tanh_mul_one_add_tanh r
      rw [zpow_neg, zpow_two] at hAB
      have hreal : (Real.cosh r) ^ (-(3 : ℝ)) * Real.cosh r = A * B := by
        rw [← Real.rpow_add_one (Real.cosh_pos r).ne', show -(3 : ℝ) + 1 = -2 by norm_num]
        have hz : (Real.cosh r) ^ (-2 : ℝ) = (Real.cosh r * Real.cosh r)⁻¹ := by
          rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_two]
        rw [hz, hAB]
      exact_mod_cast hreal
    rw [hc2]
    have h2a2 : (a : ℂ) ^ 2 = (q.1 : ℂ) ^ 2 / 2 := by
      dsimp [a]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_div, Complex.ofReal_pow]; norm_num
    have h2b2 : (b : ℂ) ^ 2 = (q.2 : ℂ) ^ 2 / 2 := by
      dsimp [b]; rw [← Complex.ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Complex.ofReal_div, Complex.ofReal_pow]; norm_num
    have hratio1 : (A : ℂ) / (B : ℂ) = (Real.exp (-2 * r) : ℂ) := by
      rw [hA_eq, hB_eq, div_div_div_cancel_right₀ hcosh_ne, ← Complex.ofReal_div, ← Real.exp_sub]
      congr 2; ring
    have hratio2 : (B : ℂ) / (A : ℂ) = (Real.exp (2 * r) : ℂ) := by
      rw [hA_eq, hB_eq, div_div_div_cancel_right₀ hcosh_ne, ← Complex.ofReal_div, ← Real.exp_sub]
      congr 2; ring
    have hstep : (A : ℂ) * (B : ℂ) *
        (((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * (Cu / (2 * (A : ℂ))) -
            (1 / (2 * (A : ℂ)) + Cu ^ 2 / (4 * (A : ℂ) ^ 2))) +
          ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * (Cv / (2 * (B : ℂ))) -
            (1 / (2 * (B : ℂ)) + Cv ^ 2 / (4 * (B : ℂ) ^ 2)))) =
        4 * (a : ℂ) ^ 2 * ((A : ℂ) / (B : ℂ)) + 4 * (b : ℂ) ^ 2 * ((B : ℂ) / (A : ℂ)) - 1 := by
      dsimp only [Cu, Cv, A, B]
      push_cast
      have h1mt : (1 : ℂ) - (t : ℂ) ≠ 0 := by simpa [A] using hA_ne
      have h1pt : (1 : ℂ) + (t : ℂ) ≠ 0 := by simpa [B] using hB_ne
      field_simp [h1mt, h1pt]
      ring_nf; rw [Complex.I_sq]; ring
    rw [hstep, hratio1, hratio2, h2a2, h2b2]
    push_cast; ring
  have hval : Cpref *
      (((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * (Cu / (2 * (A : ℂ)) * ((Real.sqrt (Real.pi / A) : ℂ) * Complex.exp (Cu ^ 2 / (4 * (A : ℂ))))) -
        (1 / (2 * (A : ℂ)) + Cu ^ 2 / (4 * (A : ℂ) ^ 2)) * ((Real.sqrt (Real.pi / A) : ℂ) * Complex.exp (Cu ^ 2 / (4 * (A : ℂ))))) *
        ((Real.sqrt (Real.pi / B) : ℂ) * Complex.exp (Cv ^ 2 / (4 * (B : ℂ)))) +
      (Real.sqrt (Real.pi / A) : ℂ) * Complex.exp (Cu ^ 2 / (4 * (A : ℂ))) *
        ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * (Cv / (2 * (B : ℂ)) * ((Real.sqrt (Real.pi / B) : ℂ) * Complex.exp (Cv ^ 2 / (4 * (B : ℂ))))) -
          (1 / (2 * (B : ℂ)) + Cv ^ 2 / (4 * (B : ℂ) ^ 2)) * ((Real.sqrt (Real.pi / B) : ℂ) * Complex.exp (Cv ^ 2 / (4 * (B : ℂ)))))) =
      ((2 * (Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2) - 1 : ℝ) : ℂ) *
        (Real.exp (-(Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2)) : ℂ) := by
    calc _ = ((((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) / (Real.pi : ℂ)) *
          ((Real.sqrt (Real.pi / A) : ℂ) * (Real.sqrt (Real.pi / B) : ℂ)) *
          (((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * (Cu / (2 * (A : ℂ))) -
              (1 / (2 * (A : ℂ)) + Cu ^ 2 / (4 * (A : ℂ) ^ 2))) +
            ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * (Cv / (2 * (B : ℂ))) -
              (1 / (2 * (B : ℂ)) + Cv ^ 2 / (4 * (B : ℂ) ^ 2)))) *
          (Complex.exp K₀ * Complex.exp (Cu ^ 2 / (4 * (A : ℂ))) * Complex.exp (Cv ^ 2 / (4 * (B : ℂ)))) := by
            dsimp only [Cpref]; push_cast; ring
      _ = (((Real.cosh r) ^ (-(3 : ℝ)) : ℝ) : ℂ) * (Real.cosh r : ℂ) *
          (((2 * (a : ℂ) - 2 * Complex.I * (b : ℂ)) * (Cu / (2 * (A : ℂ))) -
              (1 / (2 * (A : ℂ)) + Cu ^ 2 / (4 * (A : ℂ) ^ 2))) +
            ((-2 * (b : ℂ) - 2 * Complex.I * (a : ℂ)) * (Cv / (2 * (B : ℂ))) -
              (1 / (2 * (B : ℂ)) + Cv ^ 2 / (4 * (B : ℂ) ^ 2)))) *
          Complex.exp (K₀ + Cu ^ 2 / (4 * (A : ℂ)) + Cv ^ 2 / (4 * (B : ℂ))) := by
            rw [hsq_prod, ← Complex.exp_add, ← Complex.exp_add]
            field_simp [hpi_ne]
      _ = ((2 * (Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2) - 1 : ℝ) : ℂ) *
            (Real.exp (-(Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2)) : ℂ) := by
            rw [hpoly_val, hEtot, ← Complex.ofReal_exp]
  rw [hval, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring


/-- Exact symplectic invariance of the Wigner `L¹` norm of `S(r)|1⟩`: `‖W_{S(r)|1⟩}‖₁ = A₁`. -/
theorem wignerL1Norm_squeezedOnePhoton (r : ℝ) :
    wignerL1Norm (squeezedOnePhoton r) = onePhotonWignerNorm := by
  unfold wignerL1Norm onePhotonWignerNorm
  simp_rw [wignerW_squeezedOnePhoton]
  -- Step 1: Symplectic linear change of variables (x, p) ↦ (e^{-r} x, e^r p), Jacobian = 1
  set f : ℝ × ℝ → ℝ := fun q =>
    |(1 / Real.pi) * (2 * (q.1 ^ 2 + q.2 ^ 2) - 1) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2))|
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.mulLeft₀ (Real.exp (-r)) (Real.exp_pos _).ne').prodCongr
      (MeasurableEquiv.mulLeft₀ (Real.exp r) (Real.exp_pos _).ne')
  have hmap : Measure.map e (volume : Measure (ℝ × ℝ)) = (volume : Measure (ℝ × ℝ)) := by
    have h1 : Measure.map (fun x : ℝ => Real.exp (-r) * x) volume =
        ENNReal.ofReal |(Real.exp (-r))⁻¹| • (volume : Measure ℝ) :=
      Real.map_volume_mul_left (Real.exp_pos _).ne'
    have h2 : Measure.map (fun y : ℝ => Real.exp r * y) volume =
        ENNReal.ofReal |(Real.exp r)⁻¹| • (volume : Measure ℝ) :=
      Real.map_volume_mul_left (Real.exp_pos _).ne'
    have hprod : Measure.map e (volume.prod volume) =
        (Measure.map (fun x : ℝ => Real.exp (-r) * x) volume).prod
        (Measure.map (fun y : ℝ => Real.exp r * y) volume) :=
      (Measure.map_prod_map volume volume
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)).symm
    change Measure.map e (volume.prod volume) = volume.prod volume
    rw [hprod, h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, abs_inv,
        abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _), ← mul_inv,
        ← Real.exp_add, neg_add_cancel, Real.exp_zero, inv_one, ENNReal.ofReal_one, one_smul]
  have heval : ∀ q : ℝ × ℝ,
      |(1 / Real.pi) * (2 * (Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2) - 1) *
        Real.exp (-(Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2))| = f (e q) := by
    intro ⟨x, p⟩
    have h1 : Real.exp (-2 * r) * x ^ 2 = (Real.exp (-r) * x) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have h2 : Real.exp (2 * r) * p ^ 2 = (Real.exp r * p) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; congr 2
    change |(1 / Real.pi) * (2 * (Real.exp (-2 * r) * x ^ 2 + Real.exp (2 * r) * p ^ 2) - 1) *
      Real.exp (-(Real.exp (-2 * r) * x ^ 2 + Real.exp (2 * r) * p ^ 2))| =
      |(1 / Real.pi) * (2 * ((Real.exp (-r) * x) ^ 2 + (Real.exp r * p) ^ 2) - 1) *
        Real.exp (-((Real.exp (-r) * x) ^ 2 + (Real.exp r * p) ^ 2))|
    rw [h1, h2]
  simp_rw [heval]
  rw [← integral_map_equiv e f, hmap]
  -- Step 2: Polar coordinates (x, p) = (ρ cos θ, ρ sin θ)
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hpol : ∀ q : ℝ × ℝ,
      q.1 • f (polarCoord.symm q) =
      ((1 / Real.pi) * (q.1 * (Real.exp (-(q.1 ^ 2)) * |1 - 2 * q.1 ^ 2|))) * (1 : ℝ) := by
    intro ⟨ρ, θ⟩
    simp only [polarCoord_symm_apply, f, smul_eq_mul, mul_one]
    have hcs : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ; nlinarith [sq_nonneg ρ]
    rw [hcs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi),
        abs_of_pos (Real.exp_pos _), abs_sub_comm (2 * ρ ^ 2) 1]
    ring
  simp_rw [hpol]
  rw [Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod_mul
        (f := fun ρ : ℝ => (1 / Real.pi) * (ρ * (Real.exp (-(ρ ^ 2)) * |1 - 2 * ρ ^ 2|)))
        (g := fun _ : ℝ => (1 : ℝ))]
  have hθ : (∫ _ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le (by linarith [Real.pi_pos])]; ring
  rw [hθ, integral_const_mul]
  -- Step 3: Substitution u = ρ² (du = 2 ρ dρ) on (0, ∞)
  have hsub : 2 * (∫ ρ in Set.Ioi (0 : ℝ), ρ * (Real.exp (-(ρ ^ 2)) * |1 - 2 * ρ ^ 2|)) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * |1 - 2 * u| := by
    have hderiv : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => t ^ 2) (2 * ρ) (Set.Ioi 0) ρ := by
      intro ρ _
      have hd := (hasDerivAt_pow 2 ρ).hasDerivWithinAt (s := Set.Ioi 0)
      rwa [show (2 : ℕ) * ρ ^ (2 - 1) = 2 * ρ by norm_num] at hd
    have hinj : Set.InjOn (fun t : ℝ => t ^ 2) (Set.Ioi 0) := by
      intro a ha b hb hab
      have ha' : 0 < a := ha
      have hb' : 0 < b := hb
      nlinarith
    have himg : (fun t : ℝ => t ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
      ext u; simp only [Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨t, ht, rfl⟩; positivity
      · intro hu; exact ⟨Real.sqrt u, Real.sqrt_pos.mpr hu, Real.sq_sqrt hu.le⟩
    have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (fun u : ℝ => Real.exp (-u) * |1 - 2 * u|)
    rw [himg] at hchg
    rw [hchg, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
    have hρ' : 0 < ρ := hρ
    rw [smul_eq_mul, abs_of_pos (by linarith : 0 < 2 * ρ)]
    ring
  rw [← hsub]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  congr 1; ext a; rw [mul_comm (a ^ 2) 2]

/-- Exact Bargmann Husimi integral of `S(r)|1⟩`: `H(S(r)|1⟩) = √(π/2) K(r)`. -/
theorem bargmannHusimi_squeezedOnePhoton (r : ℝ) :
    bargmannHusimi (squeezedOnePhoton r) = squeezedOnePhotonHusimi r := by
  unfold bargmannHusimi squeezedOnePhotonHusimi squeezedOnePhotonFactor
  -- Step 1: Simplify |F_{1,r}(x + i y)| exp(-(x² + y²)/2)
  have hnorm : ∀ p : ℝ × ℝ,
      ‖bargmann (squeezedOnePhoton r) ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)‖ *
        Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / 2) =
      (Real.cosh r) ^ (-(3 / 2 : ℝ)) * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) *
        Real.exp (-((Real.exp (-r) / Real.cosh r) * p.1 ^ 2 + (Real.exp r / Real.cosh r) * p.2 ^ 2) / 2) := by
    intro ⟨x, y⟩
    rw [bargmann_squeezedOnePhoton, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg (Real.cosh_pos r).le _), Complex.norm_exp]
    have hnz : ‖(x : ℂ) + (y : ℂ) * Complex.I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq]
      simp [Complex.normSq_apply, sq]
    have hre : ((Real.tanh r / 2 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2).re =
        (Real.tanh r / 2) * (x ^ 2 - y ^ 2) := by
      have hsq : ((x : ℂ) + (y : ℂ) * Complex.I) ^ 2 = ((x ^ 2 - y ^ 2 : ℝ) : ℂ) + ((2 * x * y : ℝ) : ℂ) * Complex.I := by
        push_cast; ring_nf; rw [Complex.I_sq]; ring
      have ht : ((Real.tanh r : ℂ) / 2) = (((Real.tanh r / 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_div]; norm_num
      rw [hsq, ht]
      simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero]
    rw [hnz, hre, mul_assoc, ← Real.exp_add, ← one_sub_tanh_eq r, ← one_add_tanh_eq r]
    congr 1; congr 1; ring
  simp_rw [hnorm]
  -- Step 2: Bargmann linear change of variables (x, y) = (√(cosh r) e^{r/2} u, √(cosh r) e^{-r/2} v), Jacobian = cosh r
  set sx : ℝ := Real.sqrt (Real.cosh r) * Real.exp (r / 2)
  set sy : ℝ := Real.sqrt (Real.cosh r) * Real.exp (-(r / 2))
  have hsx : 0 < sx := mul_pos (Real.sqrt_pos.mpr (Real.cosh_pos r)) (Real.exp_pos _)
  have hsy : 0 < sy := mul_pos (Real.sqrt_pos.mpr (Real.cosh_pos r)) (Real.exp_pos _)
  let e : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
    (MeasurableEquiv.mulLeft₀ sx hsx.ne').prodCongr (MeasurableEquiv.mulLeft₀ sy hsy.ne')
  have hmap : Measure.map e (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal (Real.cosh r)⁻¹ • (volume : Measure (ℝ × ℝ)) := by
    have h1 : Measure.map (fun u : ℝ => sx * u) volume = ENNReal.ofReal |sx⁻¹| • (volume : Measure ℝ) :=
      Real.map_volume_mul_left hsx.ne'
    have h2 : Measure.map (fun v : ℝ => sy * v) volume = ENNReal.ofReal |sy⁻¹| • (volume : Measure ℝ) :=
      Real.map_volume_mul_left hsy.ne'
    have hprod : Measure.map e (volume.prod volume) =
        (Measure.map (fun u : ℝ => sx * u) volume).prod (Measure.map (fun v : ℝ => sy * v) volume) :=
      (Measure.map_prod_map volume volume
        (measurable_const.mul measurable_id) (measurable_const.mul measurable_id)).symm
    change Measure.map e (volume.prod volume) = _
    rw [hprod, h1, h2, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.ofReal_mul (abs_nonneg _), abs_inv, abs_inv, abs_of_pos hsx, abs_of_pos hsy, ← mul_inv]
    congr 3
    dsimp only [sx, sy]
    calc Real.sqrt (Real.cosh r) * Real.exp (r / 2) * (Real.sqrt (Real.cosh r) * Real.exp (-(r / 2)))
        = (Real.sqrt (Real.cosh r) * Real.sqrt (Real.cosh r)) * (Real.exp (r / 2) * Real.exp (-(r / 2))) := by ring
      _ = Real.cosh r := by rw [Real.mul_self_sqrt (Real.cosh_pos r).le, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  set F : ℝ × ℝ → ℝ := fun p =>
    (Real.cosh r) ^ (-(3 / 2 : ℝ)) * Real.sqrt (p.1 ^ 2 + p.2 ^ 2) *
      Real.exp (-((Real.exp (-r) / Real.cosh r) * p.1 ^ 2 + (Real.exp r / Real.cosh r) * p.2 ^ 2) / 2)
  have hchg : ∫ p : ℝ × ℝ, F p = Real.cosh r * ∫ q : ℝ × ℝ, F (e q) := by
    have h := integral_map_equiv (μ := (volume : Measure (ℝ × ℝ))) e F
    rw [hmap, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.cosh_pos r).le), smul_eq_mul] at h
    have hc_ne : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
    calc ∫ p : ℝ × ℝ, F p = Real.cosh r * ((Real.cosh r)⁻¹ * ∫ p : ℝ × ℝ, F p) := by field_simp [hc_ne]
      _ = Real.cosh r * ∫ q : ℝ × ℝ, F (e q) := by rw [← h]
  change (1 / (2 * Real.pi)) * ∫ p : ℝ × ℝ, F p = _
  rw [hchg]
  have heval : ∀ q : ℝ × ℝ, Real.cosh r * F (e q) =
      Real.sqrt (Real.exp r * q.1 ^ 2 + Real.exp (-r) * q.2 ^ 2) * Real.exp (-(q.1 ^ 2 + q.2 ^ 2) / 2) := by
    intro ⟨u, v⟩
    change Real.cosh r * ((Real.cosh r) ^ (-(3 / 2 : ℝ)) * Real.sqrt ((sx * u) ^ 2 + (sy * v) ^ 2) *
      Real.exp (-((Real.exp (-r) / Real.cosh r) * (sx * u) ^ 2 + (Real.exp r / Real.cosh r) * (sy * v) ^ 2) / 2)) = _
    have hsq1 : (sx * u) ^ 2 = Real.cosh r * Real.exp r * u ^ 2 := by
      dsimp only [sx]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Real.cosh_pos r).le, ← Real.exp_nat_mul,
          show (2 : ℕ) * (r / 2) = r by push_cast; ring]
    have hsq2 : (sy * v) ^ 2 = Real.cosh r * Real.exp (-r) * v ^ 2 := by
      dsimp only [sy]
      rw [mul_pow, mul_pow, Real.sq_sqrt (Real.cosh_pos r).le, ← Real.exp_nat_mul,
          show (2 : ℕ) * -(r / 2) = -r by push_cast; ring]
    rw [hsq1, hsq2]
    have hexp_arg : (Real.exp (-r) / Real.cosh r) * (Real.cosh r * Real.exp r * u ^ 2) +
        (Real.exp r / Real.cosh r) * (Real.cosh r * Real.exp (-r) * v ^ 2) = u ^ 2 + v ^ 2 := by
      have hc : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
      have he1 : Real.exp (-r) * Real.exp r = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have he2 : Real.exp r * Real.exp (-r) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      field_simp [hc]
      nlinarith [he1, he2]
    rw [hexp_arg]
    have hfac : Real.cosh r * Real.exp r * u ^ 2 + Real.cosh r * Real.exp (-r) * v ^ 2 =
        Real.cosh r * (Real.exp r * u ^ 2 + Real.exp (-r) * v ^ 2) := by ring
    rw [hfac, Real.sqrt_mul (Real.cosh_pos r).le]
    have hc_cancel : Real.cosh r * (Real.cosh r) ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.cosh r) = 1 := by
      rw [Real.sqrt_eq_rpow, mul_comm (Real.cosh r), mul_assoc, mul_comm (Real.cosh r),
          ← Real.rpow_add_one (Real.cosh_pos r).ne', ← Real.rpow_add (Real.cosh_pos r)]
      norm_num
    calc Real.cosh r * ((Real.cosh r) ^ (-(3 / 2 : ℝ)) *
          (Real.sqrt (Real.cosh r) * Real.sqrt (Real.exp r * u ^ 2 + Real.exp (-r) * v ^ 2)) *
          Real.exp (-(u ^ 2 + v ^ 2) / 2))
        = (Real.cosh r * (Real.cosh r) ^ (-(3 / 2 : ℝ)) * Real.sqrt (Real.cosh r)) *
          (Real.sqrt (Real.exp r * u ^ 2 + Real.exp (-r) * v ^ 2) * Real.exp (-(u ^ 2 + v ^ 2) / 2)) := by ring
      _ = Real.sqrt (Real.exp r * u ^ 2 + Real.exp (-r) * v ^ 2) * Real.exp (-(u ^ 2 + v ^ 2) / 2) := by
          rw [hc_cancel, one_mul]
  rw [← integral_const_mul]
  simp_rw [heval]
  -- Step 3: Polar coordinates (u, v) = (ρ cos θ, ρ sin θ)
  rw [← integral_comp_polarCoord_symm, polarCoord_target]
  have hpol : ∀ q : ℝ × ℝ,
      q.1 • (Real.sqrt (Real.exp r * (polarCoord.symm q).1 ^ 2 + Real.exp (-r) * (polarCoord.symm q).2 ^ 2) *
        Real.exp (-((polarCoord.symm q).1 ^ 2 + (polarCoord.symm q).2 ^ 2) / 2)) =
      (q.1 * |q.1| * Real.exp (-(q.1 ^ 2) / 2)) *
        Real.sqrt (Real.exp r * Real.cos q.2 ^ 2 + Real.exp (-r) * Real.sin q.2 ^ 2) := by
    intro ⟨ρ, θ⟩
    simp only [polarCoord_symm_apply, smul_eq_mul]
    have hcs : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ; nlinarith [sq_nonneg ρ]
    have hfac : Real.exp r * (ρ * Real.cos θ) ^ 2 + Real.exp (-r) * (ρ * Real.sin θ) ^ 2 =
        ρ ^ 2 * (Real.exp r * Real.cos θ ^ 2 + Real.exp (-r) * Real.sin θ ^ 2) := by ring
    rw [hcs, hfac, Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq_eq_abs]
    ring
  simp_rw [hpol]
  rw [Measure.volume_eq_prod,
      MeasureTheory.setIntegral_prod_mul
        (f := fun ρ : ℝ => ρ * |ρ| * Real.exp (-(ρ ^ 2) / 2))
        (g := fun θ : ℝ => Real.sqrt (Real.exp r * Real.cos θ ^ 2 + Real.exp (-r) * Real.sin θ ^ 2))]
  -- Radial integral: ∫_{ρ > 0} ρ² exp(-ρ²/2) dρ = √(π/2)
  have hrad : (∫ ρ in Set.Ioi (0 : ℝ), ρ * |ρ| * Real.exp (-(ρ ^ 2) / 2)) = Real.sqrt (Real.pi / 2) := by
    have hcongr : ∫ ρ in Set.Ioi (0 : ℝ), ρ * |ρ| * Real.exp (-(ρ ^ 2) / 2) =
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi (fun ρ hρ => ?_)
      rw [abs_of_pos hρ]; ring_nf
    rw [hcongr]
    -- By symmetry, ∫_{ρ > 0} ρ² exp(-ρ²/2) = (1/2) * ∫_{ℝ} ρ² exp(-ρ²/2) = (1/2) * √(2π) = √(π/2)
    have hfull : ∫ ρ : ℝ, ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) = Real.sqrt (2 * Real.pi) := by
      have hc := integral_sq_mul_cexp_neg_real_sq_add (a := 1 / 2) (by norm_num) 0
      simp only [zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, Complex.exp_zero, mul_one] at hc
      have hre := congrArg Complex.re hc
      have hlhs : (∫ x : ℝ, (x : ℂ) ^ 2 * Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)).re =
          ∫ x : ℝ, x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
        have hcast : (fun x : ℝ => (x : ℂ) ^ 2 * Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)) =
            fun x : ℝ => ((x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2) : ℝ) : ℂ) := by
          ext x; rw [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp]; push_cast; rfl
        rw [hcast]
        have hint : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) volume := by
          have hc_int := integrable_pow_mul_cexp_neg_sq_add (a := 1 / 2) (by norm_num) 0 2
          have hnorm_eq : (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
              fun x : ℝ => ‖(x : ℂ) ^ 2 * Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 + 0 * (x : ℂ))‖ := by
            ext x; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp]
            congr 2; simp [Complex.mul_re, sq]
          rw [hnorm_eq]; exact hc_int.norm
        have hcomm := Complex.ofRealCLM.integral_comp_comm hint
        change (∫ x : ℝ, (Complex.ofRealCLM (x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)))).re = _
        rw [hcomm]; simp
      rw [hlhs] at hre
      rw [hre]
      have hdiv : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
      rw [hdiv]
      norm_num
    have hint_full : Integrable (fun ρ : ℝ => ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2)) volume := by
      have hc_int := integrable_pow_mul_cexp_neg_sq_add (a := 1 / 2) (by norm_num) 0 2
      have hnorm_eq : (fun x : ℝ => x ^ 2 * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) =
          fun x : ℝ => ‖(x : ℂ) ^ 2 * Complex.exp (-((1 / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2 + 0 * (x : ℂ))‖ := by
        ext x; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_exp]
        congr 2; simp [Complex.mul_re, sq]
      rw [hnorm_eq]; exact hc_int.norm
    have hsym : ∫ ρ in Set.Iio (0 : ℝ), ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) =
        ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) := by
      have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun t : ℝ => -t) (-1) (Set.Ioi 0) x :=
        fun x _ => (hasDerivAt_neg x).hasDerivWithinAt
      have hinj : Set.InjOn (fun t : ℝ => -t) (Set.Ioi 0) := fun a _ b _ h => neg_inj.mp h
      have himg : (fun t : ℝ => -t) '' Set.Ioi (0 : ℝ) = Set.Iio (0 : ℝ) := by
        ext y; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Iio]
        exact ⟨fun ⟨t, ht, h⟩ => by linarith, fun hy => ⟨-y, by linarith, by ring⟩⟩
      have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
        (fun ρ : ℝ => ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2))
      rw [himg] at hchg
      rw [hchg]
      refine setIntegral_congr_fun measurableSet_Ioi (fun ρ _ => ?_)
      simp
    have hsplit : ∫ ρ : ℝ, ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) =
        (∫ ρ in Set.Iio (0 : ℝ), ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2)) +
        (∫ ρ in Set.Ioi (0 : ℝ), ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2)) := by
      have hdisj : Disjoint (Set.Iio (0 : ℝ)) (Set.Ioi 0) := Set.disjoint_iff.mpr (fun x ⟨h1, h2⟩ => lt_asymm (Set.mem_Iio.mp h1) (Set.mem_Ioi.mp h2))
      rw [← setIntegral_union hdisj measurableSet_Ioi hint_full.integrableOn hint_full.integrableOn]
      rw [← setIntegral_univ]
      refine setIntegral_congr_set ?_
      have hdiff : (Set.univ : Set ℝ) \ (Set.Iio 0 ∪ Set.Ioi 0) = {0} := by
        ext x; simp only [Set.mem_sdiff, Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
          Set.mem_singleton_iff, true_and, not_or, not_lt]
        exact ⟨fun ⟨h1, h2⟩ => le_antisymm h2 h1, fun h => by subst h; exact ⟨le_rfl, le_rfl⟩⟩
      exact ae_eq_set.mpr ⟨by rw [hdiff]; simp, by simp⟩
    have hhalf : ∫ ρ in Set.Ioi (0 : ℝ), ρ ^ 2 * Real.exp (-(1 / 2 : ℝ) * ρ ^ 2) = Real.sqrt (2 * Real.pi) / 2 := by
      linarith [hfull, hsym, hsplit]
    rw [hhalf]
    have hsq : Real.sqrt (2 * Real.pi) / 2 = Real.sqrt (Real.pi / 2) := by
      rw [div_eq_iff (by norm_num : (2 : ℝ) ≠ 0), ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    exact hsq
  -- Angular integral: ∫_{(-π, π)} = ∫_{0}^{2π} by 2π-periodicity
  have hang : (∫ θ in Set.Ioo (-Real.pi) Real.pi,
      Real.sqrt (Real.exp r * Real.cos θ ^ 2 + Real.exp (-r) * Real.sin θ ^ 2)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sqrt (Real.exp r * Real.cos θ ^ 2 + Real.exp (-r) * Real.sin θ ^ 2) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ : ℝ =>
        Real.sqrt (Real.exp r * Real.cos θ ^ 2 + Real.exp (-r) * Real.sin θ ^ 2)) (2 * Real.pi) := by
      intro θ; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
    have h := hper.intervalIntegral_add_eq (-Real.pi) 0
    have h1 : -Real.pi + 2 * Real.pi = Real.pi := by ring
    have h2 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rw [h1, h2] at h
    exact h
  rw [hrad, hang]
  ring

/-- **Headline Operator-Level Theorem 1 (Displaced Squeezed Single-Photon States)**:
    For every displacement `α ∈ ℂ` and every squeezing parameter `r ∈ ℝ`,
    the normalized Hilbert-space state `D(α) S(r) |1⟩ ∈ ℓ²(ℕ, ℂ)` satisfies the exact
    operator-level sharp constant-one F19 inequality with strictness:
    `‖W_{D(α)S(r)|1⟩}‖₁ < (1/(8π)) (∬ √Q_{D(α)S(r)|1⟩})²`. -/
theorem operator_displaced_squeezedOnePhoton_sharp_f19 (α : ℂ) (r : ℝ) :
    ‖weylDisplacement α (squeezedOnePhoton r)‖ = 1 ∧
    wignerL1Norm (weylDisplacement α (squeezedOnePhoton r)) <
      husimiBound (weylDisplacement α (squeezedOnePhoton r)) := by
  refine ⟨?_, ?_⟩
  · rw [(weylDisplacement α).norm_map, squeezedOnePhoton_norm]
  · rw [wignerL1Norm_weylDisplacement, husimiBound_weylDisplacement,
        husimiBound_eq_bargmann_sq, wignerL1Norm_squeezedOnePhoton,
        bargmannHusimi_squeezedOnePhoton]
    exact squeezedOnePhoton_sharp_f19 r

/-! ### Section 4: Extended-Real Wigner `L¹` Norm and Integrability Interface -/

/-- Extended-real (`ENNReal`) Wigner `L¹` norm `∫⁻ r, ENNReal.ofReal |W_ψ(r)|`,
    well-defined unconditionally for every `ψ ∈ ℓ²(ℕ, ℂ)` without Bochner `0`-defaulting. -/
def wignerL1NormENNReal (ψ : FockSpace) : ENNReal :=
  ∫⁻ r : ℝ × ℝ, ENNReal.ofReal |wignerW ψ r|

/-- Unconditional displacement invariance of the extended-real Wigner `L¹` norm for ALL `ψ ∈ ℓ²(ℕ, ℂ)`. -/
theorem wignerL1NormENNReal_weylDisplacement (α : ℂ) (ψ : FockSpace) :
    wignerL1NormENNReal (weylDisplacement α ψ) = wignerL1NormENNReal ψ := by
  unfold wignerL1NormENNReal
  simp_rw [wignerW_weylDisplacement]
  have heq : (fun r : ℝ × ℝ => ENNReal.ofReal |wignerW ψ (r.1 - Real.sqrt 2 * α.re, r.2 - Real.sqrt 2 * α.im)|) =
      fun r : ℝ × ℝ => ENNReal.ofReal |wignerW ψ (r + (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im)))| := by
    ext ⟨x, y⟩; simp only [Prod.mk_add_mk, sub_eq_add_neg]
  rw [heq]
  exact lintegral_add_right_eq_self (fun r : ℝ × ℝ => ENNReal.ofReal |wignerW ψ r|)
    (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im))

/-- Whenever `wignerW ψ` is integrable on `ℝ²`, the extended-real and Bochner `L¹` norms agree identically. -/
theorem wignerL1NormENNReal_eq_ofReal {ψ : FockSpace} (hψ : Integrable (wignerW ψ) volume) :
    wignerL1NormENNReal ψ = ENNReal.ofReal (wignerL1Norm ψ) := by
  unfold wignerL1NormENNReal wignerL1Norm
  exact (ofReal_integral_eq_lintegral_ofReal hψ.abs (ae_of_all _ (fun _ => abs_nonneg _))).symm

/-- Weyl displacement preserves integrability of `wignerW ψ` on `ℝ²`. -/
theorem wignerW_weylDisplacement_integrable (α : ℂ) {ψ : FockSpace}
    (hψ : Integrable (wignerW ψ) volume) :
    Integrable (wignerW (weylDisplacement α ψ)) volume := by
  have heq : wignerW (weylDisplacement α ψ) =
      fun r : ℝ × ℝ => wignerW ψ (r + (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im))) := by
    ext ⟨x, y⟩
    rw [wignerW_weylDisplacement]
    simp only [Prod.mk_add_mk, sub_eq_add_neg]
  rw [heq]
  exact hψ.comp_add_right (-(Real.sqrt 2 * α.re), -(Real.sqrt 2 * α.im))

/-- Explicit integrability of `wignerW (squeezedOnePhoton r)` on `ℝ²` for every `r ∈ ℝ`. -/
theorem wignerW_squeezedOnePhoton_integrable (r : ℝ) :
    Integrable (wignerW (squeezedOnePhoton r)) volume := by
  have heq : wignerW (squeezedOnePhoton r) = fun q : ℝ × ℝ =>
      (1 / Real.pi) * (2 * (Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2) - 1) *
        Real.exp (-(Real.exp (-2 * r) * q.1 ^ 2 + Real.exp (2 * r) * q.2 ^ 2)) :=
    funext (wignerW_squeezedOnePhoton r)
  rw [heq]
  set a : ℝ := Real.exp (-2 * r)
  set b : ℝ := Real.exp (2 * r)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have h1d : ∀ (c : ℝ), 0 < c → ∀ k : ℕ, Integrable (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) volume := by
    intro c hc k
    have hint := (integrable_pow_mul_cexp_neg_sq_add hc 0 k).norm
    have hcont : Continuous (fun x : ℝ => x ^ k * Real.exp (-c * x ^ 2)) :=
      (continuous_pow k).mul (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2)))
    refine hint.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
        norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-(c : ℂ) * (x : ℂ) ^ 2 + 0 * (x : ℂ)).re = -c * x ^ 2 := by
      simp [Complex.mul_re, sq]
    rw [hre]
  have hA0 : Integrable (fun x : ℝ => Real.exp (-a * x ^ 2)) volume := by simpa using h1d a ha 0
  have hA2 : Integrable (fun x : ℝ => x ^ 2 * Real.exp (-a * x ^ 2)) volume := h1d a ha 2
  have hB0 : Integrable (fun y : ℝ => Real.exp (-b * y ^ 2)) volume := by simpa using h1d b hb 0
  have hB2 : Integrable (fun y : ℝ => y ^ 2 * Real.exp (-b * y ^ 2)) volume := h1d b hb 2
  have hp1 : Integrable (fun q : ℝ × ℝ => (q.1 ^ 2 * Real.exp (-a * q.1 ^ 2)) * Real.exp (-b * q.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]; exact hA2.mul_prod hB0
  have hp2 : Integrable (fun q : ℝ × ℝ => Real.exp (-a * q.1 ^ 2) * (q.2 ^ 2 * Real.exp (-b * q.2 ^ 2))) volume := by
    rw [Measure.volume_eq_prod]; exact hA0.mul_prod hB2
  have hp0 : Integrable (fun q : ℝ × ℝ => Real.exp (-a * q.1 ^ 2) * Real.exp (-b * q.2 ^ 2)) volume := by
    rw [Measure.volume_eq_prod]; exact hA0.mul_prod hB0
  have hcomb : Integrable (fun q : ℝ × ℝ =>
      (2 * a / Real.pi) * ((q.1 ^ 2 * Real.exp (-a * q.1 ^ 2)) * Real.exp (-b * q.2 ^ 2)) +
      (2 * b / Real.pi) * (Real.exp (-a * q.1 ^ 2) * (q.2 ^ 2 * Real.exp (-b * q.2 ^ 2))) -
      (1 / Real.pi) * (Real.exp (-a * q.1 ^ 2) * Real.exp (-b * q.2 ^ 2))) volume :=
    ((hp1.const_mul _).add (hp2.const_mul _)).sub (hp0.const_mul _)
  refine hcomb.congr (ae_of_all _ fun ⟨x, y⟩ => ?_)
  have hexp : Real.exp (-(a * x ^ 2 + b * y ^ 2)) = Real.exp (-a * x ^ 2) * Real.exp (-b * y ^ 2) := by
    rw [← Real.exp_add]; congr 1; ring
  dsimp only; rw [hexp]; ring

theorem wignerW_displaced_squeezedOnePhoton_integrable (α : ℂ) (r : ℝ) :
    Integrable (wignerW (weylDisplacement α (squeezedOnePhoton r))) volume :=
  wignerW_weylDisplacement_integrable α (wignerW_squeezedOnePhoton_integrable r)

end F19

#print axioms F19.wignerInner_self_im_eq_zero
#print axioms F19.wignerW_weylDisplacement
#print axioms F19.wignerL1Norm_weylDisplacement
#print axioms F19.bargmann_wignerOp
#print axioms F19.wignerInner_eq_bargmann_integral
#print axioms F19.bargmann_squeezedOnePhoton
#print axioms F19.squeezedOnePhoton_norm
#print axioms F19.wignerW_squeezedOnePhoton
#print axioms F19.wignerL1Norm_squeezedOnePhoton
#print axioms F19.bargmannHusimi_squeezedOnePhoton
#print axioms F19.operator_displaced_squeezedOnePhoton_sharp_f19
#print axioms F19.wignerL1NormENNReal_weylDisplacement
#print axioms F19.wignerL1NormENNReal_eq_ofReal
#print axioms F19.wignerW_weylDisplacement_integrable
#print axioms F19.wignerW_squeezedOnePhoton_integrable
#print axioms F19.wignerW_displaced_squeezedOnePhoton_integrable
