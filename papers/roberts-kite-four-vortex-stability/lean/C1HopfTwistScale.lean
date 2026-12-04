import C1HopfRegularIntegrals
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace KiteDynamics

open Real Set
open scoped Topology ContDiff

/-- The derivative becomes regular at zero radial energy after multiplying by
(h/M). The Fréchet derivative here is applied to the rescaled tangent. -/
noncomputable def c1_hopf_scaled_twist (W : ℝ × ℝ → ℝ) (omega c : ℝ) (p : ℝ × ℝ) : ℝ :=
  let d := -omega - 2*c*p.2*p.1^2
  (-d) * W p / 4 + fderiv ℝ W p (p.1*d/2, 1-p.2*d)

/-- A positive constant value of the regular amplitude on the zero-energy
axis gives a uniform positive scaled twist for bounded rescaled momentum. -/
theorem c1_hopf_scaled_twist_pos {W : ℝ × ℝ → ℝ} {A omega : ℝ}
    (hW : ∀ v : ℝ, ContDiffAt ℝ (1 : ℕ∞ω) W (0,v))
    (hA : 0 < A) (homega : 0 < omega) (haxis : ∀ v : ℝ, W (0,v) = A)
    (c K : ℝ) :
    ∃ ε > 0, ∀ s v : ℝ, |s| < ε → v ∈ Icc (-K) K →
      DifferentiableAt ℝ W (s,v) ∧ 0 < c1_hopf_scaled_twist W omega c (s,v) := by
  let T := c1_hopf_scaled_twist W omega c
  have atAxis (v : ℝ) : T (0,v) = omega*A/4 := by
    have hslice := hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) v
    have hdiff := ((hW v).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt (fun y : ℝ => W (0,y))
        (fderiv ℝ W (0,v) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) v :=
      hdiff.comp v hslice
    have hzero := hcomp.hasDerivAt.unique (by
      simpa only [haxis] using (hasDerivAt_const v A))
    have hv (z : ℝ) : fderiv ℝ W (0,v) (0,z) = 0 := by
      change (fderiv ℝ W (0,v) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) z = 0
      have heq : (fderiv ℝ W (0,v) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) z =
          z * (fderiv ℝ W (0,v) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) 1 := by
        calc
          _ = (fderiv ℝ W (0,v) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) (z • (1 : ℝ)) := by simp
          _ = _ := by rw [map_smul, smul_eq_mul]
      rw [heq, hzero, mul_zero]
    simp [T, c1_hopf_scaled_twist, haxis, hv]
  have cont (v : ℝ) : ContinuousAt T (0,v) := by
    let d : ℝ × ℝ → ℝ := fun p => -omega - 2*c*p.2*p.1^2
    let t : ℝ × ℝ → ℝ × ℝ := fun p => (p.1*d p/2, 1-p.2*d p)
    have hd : Continuous d := by unfold d; fun_prop
    have ht : Continuous t := by unfold t d; fun_prop
    have hw := (hW v).continuousAt
    have hfd := (hW v).continuousAt_fderiv (by norm_num)
    exact ((hd.continuousAt.neg.mul hw).div_const 4).add (hfd.clm_apply ht.continuousAt)
  let O : Set (ℝ × ℝ) := interior {p | DifferentiableAt ℝ W p ∧ 0 < T p}
  have hmem : ({0} : Set ℝ) ×ˢ Icc (-K) K ⊆ O := by
    intro p hp
    have h0 : p.1 = 0 := hp.1
    have hp' : p = (0,p.2) := Prod.ext h0 rfl
    rw [hp']
    apply mem_interior_iff_mem_nhds.mpr
    have hpos : 0 < T (0,p.2) := by
      rw [atAxis]
      exact div_pos (mul_pos homega hA) (by norm_num)
    have he : ∀ᶠ q in 𝓝 ((0,p.2) : ℝ × ℝ), 0 < T q :=
      (cont p.2).eventually (Ioi_mem_nhds hpos)
    have hd := (hW p.2).eventually (by norm_num)
    filter_upwards [he, hd] with q hq hdq
    exact ⟨hdq.differentiableAt (by norm_num), hq⟩
  obtain ⟨U,V, ho, _, hu, hv, hsub⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_Icc (isOpen_interior (s := {p | DifferentiableAt ℝ W p ∧ 0 < T p})) hmem
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 0 (hu (by simp))
  refine ⟨ε, hε, fun s v hs hv' => ?_⟩
  exact interior_subset (hsub ⟨hball (by simpa [Real.dist_eq] using hs), hv hv'⟩)

/-- Positive radial energy at fixed total energy e. -/
def c1_hopf_radial_energy (e omega c j : ℝ) : ℝ := e - omega*j - c*j^2

/-- Scaled angle on the negative-momentum annulus; the pole contributes −π. -/
noncomputable def c1_hopf_scaled_angle (W : ℝ × ℝ → ℝ) (C e omega c j : ℝ) : ℝ :=
  let h := c1_hopf_radial_energy e omega c j
  C * exp (-(log h)/4) * W (sqrt h, j/h) - π

/-- For positive radial energy the ordinary derivative equals the scaled
twist times the strictly positive factor M/h. -/
theorem c1_hopf_scaled_angle_hasDerivAt {W : ℝ × ℝ → ℝ} {C e omega c j : ℝ}
    (hh : 0 < c1_hopf_radial_energy e omega c j)
    (hW : DifferentiableAt ℝ W
      (sqrt (c1_hopf_radial_energy e omega c j), j/c1_hopf_radial_energy e omega c j)) :
    HasDerivAt (c1_hopf_scaled_angle W C e omega c)
      (let h := c1_hopf_radial_energy e omega c j
       C * exp (-(log h)/4) / h * c1_hopf_scaled_twist W omega c (sqrt h, j/h)) j := by
  let H := c1_hopf_radial_energy e omega c
  let h := H j
  let s := sqrt h
  let v := j/h
  let d := -omega-2*c*j
  let M := C * exp (-(log h)/4)
  have hd : HasDerivAt H d j := by
    have hj := hasDerivAt_id' j
    have h₀ := ((hasDerivAt_const j e).sub (hj.const_mul omega)).sub ((hj.pow 2).const_mul c)
    have h₁ : 0 - (omega*1) - c*(2*j^1*1) = d := by unfold d; ring
    exact h₀.congr_deriv (by simpa only [Nat.cast_ofNat, Nat.reduceSub] using h₁)
  have hh' : h ≠ 0 := hh.ne'
  have hp : 0 < s := sqrt_pos.2 hh
  have hs : s^2 = h := sq_sqrt hh.le
  have hv : v*h = j := div_mul_cancel₀ _ hh'
  have hS : HasDerivAt (fun t => sqrt (H t)) (d/(2*s)) j := hd.sqrt hh'
  have hV : HasDerivAt (fun t => t/H t) ((1-v*d)/h) j := by
    have h0 := (hasDerivAt_id' j).div hd hh'
    refine h0.congr_deriv ?_
    change (1*h-j*d)/h^2 = (1-v*d)/h
    field_simp [hh', v]
    rw [← hv]
    ring
  have hP : HasDerivAt (fun t => (sqrt (H t), t/H t)) (d/(2*s), (1-v*d)/h) j :=
    HasDerivAt.prodMk hS hV
  have hQ := HasFDerivAt.comp_hasDerivAt j hW.hasFDerivAt hP
  have hM : HasDerivAt (fun t => C * exp (-(log (H t))/4)) (M*(-d/(4*h))) j := by
    have hb := ((((hd.log hh').neg).div_const 4).exp).const_mul C
    refine hb.congr_deriv ?_
    change C * (exp (-(log h)/4) * (-(d/h)/4)) = M*(-d/(4*h))
    unfold M
    ring
  have hres := (hM.mul hQ).sub_const π
  change HasDerivAt (c1_hopf_scaled_angle W C e omega c) _ j at hres
  dsimp only
  refine hres.congr_deriv ?_
  have hd' : -omega-2*c*v*s^2 = d := by rw [hs, mul_assoc, mul_assoc, hv]; unfold d; ring
  have hD : (s*d/2, 1-v*d) = h • (d/(2*s), (1-v*d)/h) := by
    apply Prod.ext
    · change s*d/2 = h*(d/(2*s))
      field_simp [hp.ne']
      linear_combination d * hs
    · change 1-v*d = h*((1-v*d)/h)
      field_simp [hh']
  change M*(-d/(4*h))*W (s,v) + M * (fderiv ℝ W (s,v)) (d/(2*s),(1-v*d)/h) =
    M/h * c1_hopf_scaled_twist W omega c (s,v)
  rw [c1_hopf_scaled_twist, hd', hD, map_smul, smul_eq_mul]
  field_simp [hh']


/-- The regular amplitude in the variables σ=√h and ν=j/h. The functions
F, G, and L are respectively the period, radius, and regular pole weights. -/
noncomputable def c1_hopf_rescaled_amplitude (F G L : ℝ × ℝ → ℝ)
    (a b omega c : ℝ) (p : ℝ × ℝ) : ℝ :=
  let q := (b/sqrt a*p.2*p.1, sqrt a/2*p.2^2*p.1)
  (omega+2*c*p.2*p.1^2)*F q + (b*p.1/sqrt a)*G q + (p.2*p.1*sqrt a)*L q

/-- The exact regularized angular expression has positive fixed-energy twist
when h is small and positive and j/h stays bounded. The conclusion is about
the angular expression for the integrable truncation. -/
theorem c1_hopf_regularized_angle_twist
    {F G L : ℝ × ℝ → ℝ}
    (hF : ContDiffAt ℝ (1 : ℕ∞ω) F (0,0))
    (hG : ContDiffAt ℝ (1 : ℕ∞ω) G (0,0))
    (hL : ContDiffAt ℝ (1 : ℕ∞ω) L (0,0))
    (hF0 : 0 < F (0,0)) {omega C : ℝ} (homega : 0 < omega) (hC : 0 < C)
    (a b c K : ℝ) :
    ∃ ε > 0, ∀ e j : ℝ,
      let h := c1_hopf_radial_energy e omega c j
      0 < h → sqrt h < ε → j/h ∈ Icc (-K) K →
      0 < deriv (c1_hopf_scaled_angle (c1_hopf_rescaled_amplitude F G L a b omega c)
        C e omega c) j := by
  let W := c1_hopf_rescaled_amplitude F G L a b omega c
  have hAxis (v : ℝ) : W (0,v) = omega * F (0,0) := by
    simp [W, c1_hopf_rescaled_amplitude]
  have hW (v : ℝ) : ContDiffAt ℝ (1 : ℕ∞ω) W (0,v) := by
    let Q : ℝ × ℝ → ℝ × ℝ := fun p =>
      (b/sqrt a*p.2*p.1, sqrt a/2*p.2^2*p.1)
    have eq : Q (0,v) = (0,0) := by simp [Q]
    have hQ : ContDiffAt ℝ (1 : ℕ∞ω) Q (0,v) := by
      unfold Q
      fun_prop
    have hFQ := (show ContDiffAt ℝ (1 : ℕ∞ω) F (Q (0,v)) by rw [eq]; exact hF).comp (0,v) hQ
    have hGQ := (show ContDiffAt ℝ (1 : ℕ∞ω) G (Q (0,v)) by rw [eq]; exact hG).comp (0,v) hQ
    have hLQ := (show ContDiffAt ℝ (1 : ℕ∞ω) L (Q (0,v)) by rw [eq]; exact hL).comp (0,v) hQ
    let A : ℝ × ℝ → ℝ := fun p => omega+2*c*p.2*p.1^2
    let B : ℝ × ℝ → ℝ := fun p => b*p.1/sqrt a
    let D : ℝ × ℝ → ℝ := fun p => p.2*p.1*sqrt a
    have hA : ContDiffAt ℝ (1 : ℕ∞ω) A (0,v) := by unfold A; fun_prop
    have hB : ContDiffAt ℝ (1 : ℕ∞ω) B (0,v) := by
      exact (by unfold B; fun_prop)
    have hD : ContDiffAt ℝ (1 : ℕ∞ω) D (0,v) := by unfold D; fun_prop
    exact ((hA.mul hFQ).add (hB.mul hGQ)).add (hD.mul hLQ)
  obtain ⟨ε, hε, hp⟩ := c1_hopf_scaled_twist_pos hW (mul_pos homega hF0) homega hAxis c K
  refine ⟨ε, hε, ?_⟩
  intro e j
  dsimp only
  intro hh hs hj
  let h := c1_hopf_radial_energy e omega c j
  have hs' : |sqrt h| < ε := by simpa [abs_of_nonneg (sqrt_nonneg h)] using hs
  obtain ⟨hWV, hT⟩ := hp (sqrt h) (j/h) hs' hj
  rw [(c1_hopf_scaled_angle_hasDerivAt (C := C) hh hWV).deriv]
  exact mul_pos (div_pos (mul_pos hC (exp_pos _)) hh) hT


/-- Instantiate the positive twist with the actual turning roots and all three
weighted integrals. This is the integrable expression, not a persistence
statement for the full Hamiltonian. -/
theorem c1_hopf_turning_integral_angle_twist {omega C : ℝ} (homega : 0 < omega)
    (hC : 0 < C) (a b c K : ℝ) :
    ∃ lo mid hi : ℝ × ℝ → ℝ,
      lo (0,0) = -1 ∧ mid (0,0) = 0 ∧ hi (0,0) = 1 ∧
      (∀ᶠ q in 𝓝 ((0,0) : ℝ × ℝ),
        c1_hopf_turning_cubic q.1 q.2 (lo q) = 0 ∧
        c1_hopf_turning_cubic q.1 q.2 (mid q) = 0 ∧
        c1_hopf_turning_cubic q.1 q.2 (hi q) = 0) ∧
      ∃ ε > 0, ∀ e j : ℝ,
        let J := fun k q => c1_hopf_regular_integral k (lo q, mid q, hi q)
        let W := c1_hopf_rescaled_amplitude (J .period) (J .radius) (J .poleRemainder)
          a b omega c
        let h := c1_hopf_radial_energy e omega c j
        0 < h → sqrt h < ε → j/h ∈ Icc (-K) K →
        0 < deriv (c1_hopf_scaled_angle W C e omega c) j := by
  obtain ⟨lo,mid,hi,hlo,hm,hhi,hr,hreg,hF0⟩ := c1_hopf_regular_integrals_at_zero
  have hF0' : 0 < c1_hopf_regular_integral .period (lo (0,0),mid (0,0),hi (0,0)) := by
    simpa only [hlo,hm,hhi] using hF0
  exact ⟨lo,mid,hi,hlo,hm,hhi,hr,
    c1_hopf_regularized_angle_twist (hreg .period) (hreg .radius) (hreg .poleRemainder)
      hF0' homega hC a b c K⟩

end KiteDynamics
