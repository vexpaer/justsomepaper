import C1HopfTurningRoots
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace KiteDynamics

open scoped Topology ContDiff
open Filter

private def turningFamily (v : (ℝ × ℝ) × ℝ) : ℝ :=
  c1_hopf_turning_cubic v.1.1 v.1.2 v.2

private theorem turningFamily_contDiff : ContDiff ℝ (1 : ℕ∞ω) turningFamily := by
  unfold turningFamily c1_hopf_turning_cubic
  fun_prop

private theorem turningFamily_rightDeriv (p : ℝ × ℝ) (r : ℝ) :
    HasDerivAt (fun t : ℝ => turningFamily (p,t)) (3*r^2+2*p.1*r-1) r := by
  have hid := hasDerivAt_id' r
  have h := (((hid.pow 3).add ((hid.pow 2).const_mul p.1)).sub hid).add_const p.2
  convert h using 1 <;> (simp [turningFamily, c1_hopf_turning_cubic] <;> ring)

private theorem turningFamily_rightInvertible (p : ℝ × ℝ) (r : ℝ)
    (hd : 3*r^2+2*p.1*r-1 ≠ 0) :
    (fderiv ℝ turningFamily (p,r) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
  let L := fderiv ℝ turningFamily (p,r) ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ
  let d : ℝ := 3*r^2+2*p.1*r-1
  let inv : ℝ →L[ℝ] ℝ := d⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have h0 : HasFDerivAt turningFamily (fderiv ℝ turningFamily (p,r)) (p,r) :=
    (turningFamily_contDiff.differentiable (by simp) _).hasFDerivAt
  have h1 : HasFDerivAt (fun t : ℝ => turningFamily (p,t)) L r :=
    h0.comp r (hasFDerivAt_prodMk_right p r)
  have hL1 : L 1 = d := h1.hasDerivAt.unique (turningFamily_rightDeriv p r)
  have hLt (t : ℝ) : L t = t*d := by
    calc
      L t = L (t • (1 : ℝ)) := by simp
      _ = t*d := by rw [map_smul, hL1, smul_eq_mul]
  have hInv (t : ℝ) : inv t = d⁻¹*t := rfl
  change L.IsInvertible
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := inv)
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hLt, hInv]
    field_simp [show d ≠ 0 from hd]
  · apply ContinuousLinearMap.ext
    intro t
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hInv, hLt]
    field_simp [show d ≠ 0 from hd]

/-- Every simple turning root persists as a continuously differentiable
root function of both cubic coefficients in a neighborhood. -/
theorem c1_hopf_turning_local_root {p : ℝ × ℝ} {r : ℝ}
    (hr : c1_hopf_turning_cubic p.1 p.2 r = 0)
    (hd : 3*r^2+2*p.1*r-1 ≠ 0) :
    ∃ g : ℝ × ℝ → ℝ, g p = r ∧ ContDiffAt ℝ (1 : ℕ∞ω) g p ∧
      ∀ᶠ q in 𝓝 p, c1_hopf_turning_cubic q.1 q.2 (g q) = 0 := by
  have h := turningFamily_contDiff.contDiffAt (x := (p,r))
  have hi := turningFamily_rightInvertible p r hd
  refine ⟨h.implicitFunction (by simp) hi, h.implicitFunction_apply_self _ _,
    h.contDiffAt_implicitFunction _ _, ?_⟩
  simpa only [turningFamily, hr] using h.eventually_apply_implicitFunction (by simp) hi

/-- Three local smooth branches extend jointly through the zero-centrifugal limit. -/
theorem c1_hopf_turning_zero_branches :
    ∃ lo mid hi : ℝ × ℝ → ℝ,
      lo (0,0) = -1 ∧ mid (0,0) = 0 ∧ hi (0,0) = 1 ∧
      ContDiffAt ℝ (1 : ℕ∞ω) lo (0,0) ∧
      ContDiffAt ℝ (1 : ℕ∞ω) mid (0,0) ∧
      ContDiffAt ℝ (1 : ℕ∞ω) hi (0,0) ∧
      ∀ᶠ q in 𝓝 ((0,0) : ℝ × ℝ),
        c1_hopf_turning_cubic q.1 q.2 (lo q) = 0 ∧
        c1_hopf_turning_cubic q.1 q.2 (mid q) = 0 ∧
        c1_hopf_turning_cubic q.1 q.2 (hi q) = 0 ∧
        lo q ∈ Set.Ioo (-(3/2 : ℝ)) (-(1/2 : ℝ)) ∧
        mid q ∈ Set.Ioo (-(1/4 : ℝ)) (1/4) ∧
        hi q ∈ Set.Ioo (1/2 : ℝ) (3/2) ∧
        (0 < q.2 → 0 < mid q) ∧
        ∀ w ∈ Set.Icc (0 : ℝ) 1,
          (1/4 : ℝ) < (1-w)*mid q + w*hi q - lo q := by
  obtain ⟨lo, hlo, hdl, hel⟩ := c1_hopf_turning_local_root (p := (0,0)) (r := -1)
    (by norm_num [c1_hopf_turning_cubic]) (by norm_num)
  obtain ⟨mid, hm, hdm, hem⟩ := c1_hopf_turning_local_root (p := (0,0)) (r := 0)
    (by norm_num [c1_hopf_turning_cubic]) (by norm_num)
  obtain ⟨hi, hhi, hdh, heh⟩ := c1_hopf_turning_local_root (p := (0,0)) (r := 1)
    (by norm_num [c1_hopf_turning_cubic]) (by norm_num)
  have hLoc : Tendsto lo (𝓝 (0,0)) (𝓝 (-1)) := hlo ▸ hdl.continuousAt
  have hMid : Tendsto mid (𝓝 (0,0)) (𝓝 0) := by simpa only [ContinuousAt, hm] using hdm.continuousAt
  have hHi : Tendsto hi (𝓝 (0,0)) (𝓝 1) := hhi ▸ hdh.continuousAt
  have L := hLoc.eventually (Ioo_mem_nhds (show -(3/2 : ℝ) < -1 by norm_num)
    (show (-1 : ℝ) < -(1/2 : ℝ) by norm_num))
  have M := hMid.eventually (Ioo_mem_nhds (show -(1/4 : ℝ) < 0 by norm_num)
    (show (0 : ℝ) < 1/4 by norm_num))
  have H := hHi.eventually (Ioo_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) < 3/2 by norm_num))
  refine ⟨lo, mid, hi, hlo, hm, hhi, hdl, hdm, hdh, ?_⟩
  filter_upwards [hel, hem, heh, L, M, H] with q eql eqm eqh bl bm bh
  refine ⟨eql, eqm, eqh, bl, bm, bh, ?_, ?_⟩
  · intro hβ
    have h₁ : lo q < mid q := by linarith [bl.2, bm.1]
    have h₂ : mid q < hi q := by linarith [bm.2, bh.1]
    have hlo' : lo q < 0 := by linarith [bl.2]
    have hhi' : 0 < hi q := by linarith [bh.1]
    have hP := (c1_hopf_turning_factor h₁ h₂ eql eqm eqh).2.2.1
    by_contra! h
    have nn := mul_nonneg (mul_nonneg_of_nonpos_of_nonpos hlo'.le h) hhi'.le
    linarith
  · intro w hw
    have Lw := mul_nonneg hw.1 (show 0 ≤ hi q-mid q by linarith [bm.2, bh.1])
    nlinarith [bl.2, bm.1]

end KiteDynamics
