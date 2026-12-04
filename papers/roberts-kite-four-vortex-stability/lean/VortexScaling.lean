module

public import C1Trajectory

@[expose] public section

namespace KiteDynamics

open Finset Set Filter
open scoped Topology

noncomputable section

theorem distanceSq_smul {n : ℕ} (a : ℝ) (z : Configuration n) (i j : Fin n) :
    distanceSq (a • z) i j = a^2 * distanceSq z i j := by
  simp only [distanceSq, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem velocity_smul {n : ℕ} {a : ℝ} (ha : a ≠ 0) (γ : Fin n → ℝ)
    (z : Configuration n) : velocity γ (a • z) = a⁻¹ • velocity γ z := by
  have hx (i j : Fin n) : pairX (a • z) i j = a⁻¹ * pairX z i j := by
    simp only [pairX, distanceSq_smul, Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
    by_cases h : distanceSq z i j = 0
    · simp [h]
    · field_simp
  have hy (i j : Fin n) : pairY (a • z) i j = a⁻¹ * pairY z i j := by
    simp only [pairY, distanceSq_smul, Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
    by_cases h : distanceSq z i j = 0
    · simp [h]
    · field_simp
  funext i
  ext <;> simp only [velocity, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, hx, hy, mul_sum] <;> apply sum_congr rfl <;> intros <;> ring

theorem circulationCenter_smul {n : ℕ} (a : ℝ) (γ : Fin n → ℝ)
    (z : Configuration n) : circulationCenter γ (a • z) = a • circulationCenter γ z := by
  ext <;> simp only [circulationCenter, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, ← mul_div_assoc, mul_sum] <;> congr 1 <;>
    apply sum_congr rfl <;> intros <;> ring

theorem centeredImpulse_smul {n : ℕ} (a : ℝ) (γ : Fin n → ℝ) (z : Configuration n) :
    centeredAngularImpulse γ (a • z) = a^2 * centeredAngularImpulse γ z := by
  simp only [centeredAngularImpulse, circulationCenter_smul, angularImpulse, Pi.smul_apply,
    Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intros
  ring

/-- Scaling by a nonzero factor and rescaling time quadratically preserves
solutions of the collision-free nonlinear equations. -/
theorem solvesAt_smul_time {n : ℕ} {γ : Fin n → ℝ} {z : ℝ → Configuration n}
    {a s : ℝ} (ha : a ≠ 0) (h : SolvesAt γ z (s/a^2)) :
    SolvesAt γ (fun u => a • z (u/a^2)) s := by
  refine ⟨?_, fun i => ⟨?_,?_⟩⟩
  · intro i j hij
    apply h.1
    have h' := congrArg (fun p : ℝ × ℝ => a⁻¹ • p) hij
    simpa [← smul_assoc, smul_eq_mul, inv_mul_cancel₀ ha] using h'
  · have ht := (hasDerivAt_id s).div_const (a^2)
    have hd := (((h.2 i).1.comp s ht).const_mul a)
    rw [velocity_smul ha]
    simp only [Pi.smul_apply, Prod.smul_fst, smul_eq_mul]
    convert hd using 1
    · simp
    · field_simp
  · have ht := (hasDerivAt_id s).div_const (a^2)
    have hd := (((h.2 i).2.comp s ht).const_mul a)
    rw [velocity_smul ha]
    simp only [Pi.smul_apply, Prod.smul_snd, smul_eq_mul]
    convert hd using 1
    · simp
    · field_simp

theorem centeredImpulse_continuous {n : ℕ} (γ : Fin n → ℝ) :
    Continuous (centeredAngularImpulse γ : Configuration n → ℝ) := by
  unfold centeredAngularImpulse angularImpulse circulationCenter
  fun_prop

/-- Proximity to a configuration after a common rotation and translation. -/
def NearRigidOrbit {n : ℕ} (ε : ℝ) (q z : Configuration n) : Prop :=
  ∃ (d : ℝ × ℝ) (θ : ℝ),
    ‖shiftConfiguration d (fun i => rotateAbout (0,0) θ (z i)) - q‖ < ε

theorem nearRigidOrbit_smul {n : ℕ} {a ε : ℝ} {q z : Configuration n}
    (ha : a ≠ 0) (h : NearRigidOrbit ε q z) :
    NearRigidOrbit (|a| * ε + ‖(a-1) • q‖) q (a • z) := by
  rcases h with ⟨d,θ,hd⟩
  refine ⟨a • d, θ, ?_⟩
  have he : shiftConfiguration (a • d) (fun i => rotateAbout (0,0) θ ((a • z) i)) - q =
      a • (shiftConfiguration d (fun i => rotateAbout (0,0) θ (z i)) - q) + (a-1) • q := by
    funext i
    ext <;> simp [shiftConfiguration,rotateAbout,rotateVector] <;> ring
  rw [he]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact add_lt_add_left (mul_lt_mul_of_pos_left hd (abs_pos.mpr ha)) _

/-- Orbital stability along every finite collision-free solution segment whose
initial condition is allowed by `admissible`. This definition is an estimate on
existing segments, not a claim of global existence. -/
def VortexOrbitStableWithin {n : ℕ} (γ : Fin n → ℝ) (q : Configuration n)
    (admissible : Configuration n → Prop) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ (z : ℝ → Configuration n) (T : ℝ),
    0 ≤ T → ‖z 0 - q‖ < δ → admissible (z 0) →
    (∀ t ∈ Icc 0 T, SolvesAt γ z t) → NearRigidOrbit ε q (z T)

/-- Off the zero-impulse level, orbital stability restricted to the reference
impulse suffices for orbital stability against unrestricted initial data.
This uses the exact vortex scaling symmetry, not just its linearization. -/
theorem vortex_orbitStable_of_fixedImpulse {n : ℕ} {γ : Fin n → ℝ}
    {q : Configuration n} (hI : centeredAngularImpulse γ q ≠ 0)
    (hfix : VortexOrbitStableWithin γ q
      (fun p => centeredAngularImpulse γ p = centeredAngularImpulse γ q)) :
    VortexOrbitStableWithin γ q (fun _ => True) := by
  intro ε hε
  let I := centeredAngularImpulse γ
  let b := fun p : Configuration n => I q / I p
  let a := fun p : Configuration n => Real.sqrt (b p)
  have hb : ContinuousAt b q :=
    continuousAt_const.div (centeredImpulse_continuous γ).continuousAt hI
  have hbq : b q = 1 := div_self hI
  have hac : ContinuousAt a q := Real.continuous_sqrt.continuousAt.comp hb
  have haq : a q = 1 := by simp [a,hbq]
  have hnear : ∀ᶠ p in 𝓝 q, 0 < b p :=
    hb.eventually (lt_mem_nhds (show (0:ℝ) < b q by rw [hbq]; norm_num))
  have hnorm : ContinuousAt (fun p => a p • p) q := hac.smul continuousAt_id
  have hi : ContinuousAt (fun p => (a p)⁻¹) q :=
    hac.inv₀ (by rw [haq]; norm_num)
  have hs : ContinuousAt (fun p => ‖((a p)⁻¹ - 1) • q‖) q :=
    ((hi.sub continuousAt_const).smul continuousAt_const).norm
  obtain ⟨d, hd, hz⟩ := hfix (ε/4) (by positivity)
  have h1 : ∀ᶠ p in 𝓝 q, ‖a p • p - q‖ < d := by
    have hc := (hnorm.sub (continuousAt_const (y := q))).norm
    exact hc.eventually (gt_mem_nhds (by simpa [haq] using hd))
  have h2 : ∀ᶠ p in 𝓝 q, |(a p)⁻¹| < 2 := by
    exact hi.abs.eventually (gt_mem_nhds (by simp [haq]))
  have h3 : ∀ᶠ p in 𝓝 q, ‖((a p)⁻¹ - 1) • q‖ < ε/2 := by
    exact hs.eventually (gt_mem_nhds (by simpa [haq] using half_pos hε))
  have hgood : ∀ᶠ p in 𝓝 q, 0 < b p ∧ ‖a p • p - q‖ < d ∧
      |(a p)⁻¹| < 2 ∧ ‖((a p)⁻¹ - 1) • q‖ < ε/2 := by
    filter_upwards [hnear,h1,h2,h3] with p hbp hp1 hp2 hp3
    exact ⟨hbp,hp1,hp2,hp3⟩
  obtain ⟨δ,hδ,hδb⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨δ,hδ,?_⟩
  intro z T hT hstart _ hsol
  let A := a (z 0)
  obtain ⟨hbpos,hz0,hbound,hsmall⟩ := hδb (show dist (z 0) q < δ by
    rwa [dist_eq_norm])
  have hA : 0 < A := Real.sqrt_pos.2 hbpos
  have hA2 : A^2 = b (z 0) := Real.sq_sqrt hbpos.le
  have hA2pos : 0 < A^2 := sq_pos_of_pos hA
  let w := fun u => A • z (u/A^2)
  have hw0 : w 0 = A • z 0 := by simp [w]
  have hwI : I (w 0) = I q := by
    change centeredAngularImpulse γ (w 0) = centeredAngularImpulse γ q
    rw [hw0, centeredImpulse_smul, hA2]
    have hne : I (z 0) ≠ 0 := by intro e; simp [b,e] at hbpos
    exact div_mul_cancel₀ _ hne
  have hwsol : ∀ u ∈ Icc 0 (A^2*T), SolvesAt γ w u := by
    intro u hu
    apply solvesAt_smul_time hA.ne'
    apply hsol
    refine ⟨div_nonneg hu.1 hA2pos.le, (div_le_iff₀ hA2pos).2 ?_⟩
    simpa [mul_comm] using hu.2
  have hW := hz w (A^2*T) (mul_nonneg hA2pos.le hT) (by rwa [hw0]) hwI hwsol
  have hWT : w (A^2*T) = A • z T := by
    unfold w
    rw [mul_comm (A^2) T, mul_div_cancel_right₀ _ hA2pos.ne']
  rw [hWT] at hW
  have hback := nearRigidOrbit_smul (inv_ne_zero hA.ne') hW
  rw [smul_smul, inv_mul_cancel₀ hA.ne', one_smul] at hback
  rcases hback with ⟨d',θ,hback⟩
  refine ⟨d',θ,hback.trans ?_⟩
  dsimp [A]
  have hh : |(a (z 0))⁻¹| * (ε/4) < 2 * (ε/4) :=
    mul_lt_mul_of_pos_right hbound (by positivity)
  linarith

end
end KiteDynamics
