import C1HopfImplicitRoots
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

namespace KiteDynamics

open Real Set
open scoped Topology ContDiff Interval

/-- Negative outer, inner, and positive outer turning roots, in that order. -/
abbrev C1HopfRootCoordinates := ℝ × ℝ × ℝ

/-- Open root box containing the zero-centrifugal limit (−1, 0, 1). -/
def c1_hopf_regular_domain : Set C1HopfRootCoordinates :=
  {p | p.1 < -(1/2 : ℝ) ∧ -(1/4 : ℝ) < p.2.1 ∧ -(1/4 : ℝ) < p.2.2}

private theorem c1_regular_domain_open : IsOpen c1_hopf_regular_domain := by
  have h₀ : Continuous (fun p : C1HopfRootCoordinates => p.1) := continuous_fst
  have h₁ : Continuous (fun p : C1HopfRootCoordinates => p.2.1) := continuous_snd.fst
  have h₂ : Continuous (fun p : C1HopfRootCoordinates => p.2.2) := continuous_snd.snd
  change IsOpen ({p : C1HopfRootCoordinates | p.1 < -(1/2 : ℝ)} ∩
    ({p : C1HopfRootCoordinates | -(1/4 : ℝ) < p.2.1} ∩
     {p : C1HopfRootCoordinates | -(1/4 : ℝ) < p.2.2}))
  exact (isOpen_lt h₀ continuous_const).inter
    ((isOpen_lt continuous_const h₁).inter (isOpen_lt continuous_const h₂))

noncomputable def c1_hopf_regular_u (p : C1HopfRootCoordinates) (t : ℝ) : ℝ :=
  p.2.1 * cos t ^ 2 + p.2.2 * sin t ^ 2

private theorem c1_regular_gap {p : C1HopfRootCoordinates}
    (hp : p ∈ c1_hopf_regular_domain) (t : ℝ) :
    (1/4 : ℝ) < c1_hopf_regular_u p t-p.1 := by
  change p.1 < -(1/2 : ℝ) ∧ -(1/4 : ℝ) < p.2.1 ∧ -(1/4 : ℝ) < p.2.2 at hp
  have hcos := mul_nonneg (show 0 ≤ p.2.1+1/4 by linarith [hp.2.1]) (sq_nonneg (cos t))
  have hsin := mul_nonneg (show 0 ≤ p.2.2+1/4 by linarith [hp.2.2]) (sq_nonneg (sin t))
  unfold c1_hopf_regular_u
  nlinarith [hp.1, sin_sq_add_cos_sq t]

/-- The three nonsingular kernels after subtracting the centrifugal pole. -/
inductive C1HopfRegularWeight where
  | period
  | radius
  | poleRemainder

noncomputable def c1_hopf_regular_kernel (k : C1HopfRegularWeight)
    (p : C1HopfRootCoordinates) (t : ℝ) : ℝ :=
  let U := c1_hopf_regular_u p t
  let A := sqrt (U-p.1)
  let B := sqrt (-p.1)
  match k with
  | .period => 1/A
  | .radius => U/A
  | .poleRemainder => -1/(A*B*(A+B))

private theorem c1_regular_kernel_joint {q : C1HopfRootCoordinates × ℝ}
    (hq : q.1 ∈ c1_hopf_regular_domain) (k : C1HopfRegularWeight) (n : ℕ∞ω) :
    ContDiffAt ℝ n (Function.uncurry (c1_hopf_regular_kernel k)) q := by
  let u : C1HopfRootCoordinates × ℝ → ℝ := fun q => c1_hopf_regular_u q.1 q.2
  have hu : ContDiffAt ℝ n u q := by
    unfold u c1_hopf_regular_u
    fun_prop
  have hx : ContDiffAt ℝ n (fun q : C1HopfRootCoordinates × ℝ => q.1.1) q := by
    fun_prop
  have g : 0 < u q - q.1.1 := lt_trans (by norm_num) (c1_regular_gap hq q.2)
  have gx : 0 < -q.1.1 := by
    have hh : q.1.1 < -(1/2 : ℝ) := hq.1
    linarith
  have hA := (hu.sub hx).sqrt g.ne'
  have hB := hx.neg.sqrt gx.ne'
  have pA := sqrt_pos.2 g
  have pB := sqrt_pos.2 gx
  cases k with
  | period =>
    exact (contDiffAt_const (c := (1 : ℝ))).div hA pA.ne'
  | radius =>
    exact hu.div hA pA.ne'
  | poleRemainder =>
    exact (contDiffAt_const (c := (-1 : ℝ))).div
      ((hA.mul hB).mul (hA.add hB))
      (mul_pos (mul_pos pA pB) (add_pos pA pB)).ne'

noncomputable def c1_hopf_regular_integral (k : C1HopfRegularWeight)
    (p : C1HopfRootCoordinates) : ℝ :=
  ∫ t in 0..π/2, c1_hopf_regular_kernel k p t

/-- All three regularized integrals have arbitrary smooth order on the full
root box, including zero inner root and a negative inner root. -/
theorem c1_hopf_regular_integral_contDiffOn (k : C1HopfRegularWeight) (n : ℕ∞) :
    ContDiffOn ℝ n (c1_hopf_regular_integral k) c1_hopf_regular_domain := by
  unfold c1_hopf_regular_integral
  apply ContDiffOn.parametric_intervalIntegral c1_regular_domain_open
  intro q hq
  exact (c1_regular_kernel_joint hq.1 k n).contDiffWithinAt

/-- The derivative is obtained by differentiating the regular kernel on the
fixed interval; no singular endpoint term occurs. -/
theorem c1_hopf_regular_integral_fderiv (k : C1HopfRegularWeight)
    {p : C1HopfRootCoordinates} (hp : p ∈ c1_hopf_regular_domain) :
    HasFDerivAt (c1_hopf_regular_integral k)
      (∫ t in 0..π/2, fderiv ℝ (fun q => c1_hopf_regular_kernel k q t) p) p := by
  unfold c1_hopf_regular_integral
  apply intervalIntegral.hasFDerivAt_integral_of_contDiffOn (c1_regular_domain_open.mem_nhds hp)
  intro q hq
  exact (c1_regular_kernel_joint hq.1 k 1).contDiffWithinAt

/-- The leading period integral is strictly positive over the root box. -/
theorem c1_hopf_regular_period_pos {p : C1HopfRootCoordinates}
    (hp : p ∈ c1_hopf_regular_domain) :
    0 < c1_hopf_regular_integral .period p := by
  have hs (t : ℝ) : 0 < sqrt (c1_hopf_regular_u p t-p.1) :=
    sqrt_pos.2 ((by norm_num : (0 : ℝ) < 1/4).trans (c1_regular_gap hp t))
  have hp' (t : ℝ) : 0 < c1_hopf_regular_kernel .period p t :=
    one_div_pos.mpr (hs t)
  have hcU : Continuous (c1_hopf_regular_u p) := by
    unfold c1_hopf_regular_u
    exact (continuous_const.mul (continuous_cos.pow 2)).add
      (continuous_const.mul (continuous_sin.pow 2))
  have hc : Continuous (c1_hopf_regular_kernel .period p) :=
    continuous_const.div (continuous_sqrt.comp (hcU.sub continuous_const))
      (fun t => (hs t).ne')
  have hπ : 0 < π/2 := half_pos pi_pos
  exact intervalIntegral.integral_pos hπ hc.continuousOn
    (fun t _ => (hp' t).le) ⟨0, ⟨le_rfl, hπ.le⟩, hp' 0⟩

/-- The regularized integrals are C¹ in the actual two cubic coefficients
at the zero-centrifugal limit, and the limiting period is strictly positive. -/
theorem c1_hopf_regular_integrals_at_zero :
    ∃ lo mid hi : ℝ × ℝ → ℝ,
      lo (0,0) = -1 ∧ mid (0,0) = 0 ∧ hi (0,0) = 1 ∧
      (∀ᶠ q in 𝓝 ((0,0) : ℝ × ℝ),
        c1_hopf_turning_cubic q.1 q.2 (lo q) = 0 ∧
        c1_hopf_turning_cubic q.1 q.2 (mid q) = 0 ∧
        c1_hopf_turning_cubic q.1 q.2 (hi q) = 0) ∧
      (∀ k, ContDiffAt ℝ (1 : ℕ∞ω)
        (fun q => c1_hopf_regular_integral k (lo q, mid q, hi q)) (0,0)) ∧
      0 < c1_hopf_regular_integral .period (-1,0,1) := by
  obtain ⟨lo, mid, hi, el, em, eh, dl, dm, dh, er⟩ := c1_hopf_turning_zero_branches
  have hc : (-1,0,1) ∈ c1_hopf_regular_domain := by
    norm_num [c1_hopf_regular_domain]
  refine ⟨lo, mid, hi, el, em, eh, ?_, ?_, c1_hopf_regular_period_pos hc⟩
  · filter_upwards [er] with q h
    exact ⟨h.1, h.2.1, h.2.2.1⟩
  · intro k
    have hmap := dl.prodMk (dm.prodMk dh)
    have hp : (lo (0,0), mid (0,0), hi (0,0)) ∈ c1_hopf_regular_domain := by
      simpa only [el, em, eh] using hc
    have hd : ContDiffAt ℝ (1 : ℕ∞ω) (c1_hopf_regular_integral k)
        (lo (0,0), mid (0,0), hi (0,0)) :=
      (c1_hopf_regular_integral_contDiffOn k 1).contDiffAt (c1_regular_domain_open.mem_nhds hp)
    have hh := hd.comp (0,0) hmap
    exact hh

end KiteDynamics
