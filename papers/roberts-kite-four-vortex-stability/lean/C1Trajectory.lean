module

public import VortexTransport
public import C1GaugeMatrix
public import Mathlib.Analysis.Calculus.MeanValue

@[expose] public section

namespace KiteDynamics

open Finset Set

noncomputable section

def totalCirculation {n : ℕ} (γ : Fin n → ℝ) : ℝ := ∑ i, γ i

def circulationCenter {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) : ℝ × ℝ :=
  ((∑ i, γ i*(z i).1)/totalCirculation γ, (∑ i, γ i*(z i).2)/totalCirculation γ)

def centeredAngularImpulse {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) : ℝ :=
  angularImpulse γ (circulationCenter γ z) z

theorem circulationCenter_shift {n : ℕ} {γ : Fin n → ℝ} (hg : totalCirculation γ ≠ 0)
    (d : ℝ × ℝ) (z : Configuration n) :
    circulationCenter γ (shiftConfiguration d z) =
      ((circulationCenter γ z).1+d.1,(circulationCenter γ z).2+d.2) := by
  ext <;> simp only [circulationCenter,shiftConfiguration,mul_add,sum_add_distrib,← sum_mul]
  all_goals
    change (_ + totalCirculation γ * _) / totalCirculation γ = _
    field_simp [hg]

theorem centeredAngularImpulse_shift {n : ℕ} {γ : Fin n → ℝ} (hg : totalCirculation γ ≠ 0)
    (d : ℝ × ℝ) (z : Configuration n) :
    centeredAngularImpulse γ (shiftConfiguration d z) = centeredAngularImpulse γ z := by
  unfold centeredAngularImpulse
  rw [circulationCenter_shift hg]
  unfold angularImpulse
  apply sum_congr rfl
  intro i _
  simp only [shiftConfiguration]
  ring

theorem circulationCenter_rotateZero {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) (θ : ℝ) :
    circulationCenter γ (fun i => rotateAbout (0,0) θ (z i)) =
      rotateVector θ (circulationCenter γ z) := by
  ext <;> simp only [circulationCenter,rotateAbout,rotateVector,zero_add,sub_zero,
    mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,div_eq_mul_inv]
  · simp_rw [mul_left_comm (γ _)]
    rw [← mul_sum,← mul_sum]
    ring
  · simp_rw [mul_left_comm (γ _)]
    rw [← mul_sum,← mul_sum]
    ring

theorem centeredAngularImpulse_rotateZero {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n)
    (θ : ℝ) :
    centeredAngularImpulse γ (fun i => rotateAbout (0,0) θ (z i)) =
      centeredAngularImpulse γ z := by
  unfold centeredAngularImpulse
  rw [circulationCenter_rotateZero]
  unfold angularImpulse
  apply sum_congr rfl
  intro i _
  simp only [rotateAbout,rotateVector,zero_add,sub_zero]
  linear_combination (γ i*(((z i).1-(circulationCenter γ z).1)^2+
    ((z i).2-(circulationCenter γ z).2)^2))*Real.sin_sq_add_cos_sq θ

theorem centeredAngularImpulse_baseFrame {γ : Fin 4 → ℝ} (hg : totalCirculation γ ≠ 0)
    (z : Configuration 4) (hz : CollisionFree z) :
    centeredAngularImpulse γ (baseFrame z) = centeredAngularImpulse γ z := by
  obtain ⟨d,θ,hθ⟩ := baseFrame_eq_fixed_rigid z hz
  rw [hθ,centeredAngularImpulse_rotateZero,centeredAngularImpulse_shift hg]

/-- The true centered impulse is conserved even if its value is zero. -/
theorem centeredAngularImpulse_conserved_at {n : ℕ} {γ : Fin n → ℝ}
    {z : ℝ → Configuration n} {t : ℝ} (hs : SolvesAt γ z t) :
    HasDerivAt (fun s => centeredAngularImpulse γ (z s)) 0 t := by
  have hcx : HasDerivAt (fun s => (circulationCenter γ (z s)).1) 0 t := by
    simpa [circulationCenter] using (linearImpulse_conserved_at hs).1.div_const (totalCirculation γ)
  have hcy : HasDerivAt (fun s => (circulationCenter γ (z s)).2) 0 t := by
    simpa [circulationCenter] using (linearImpulse_conserved_at hs).2.div_const (totalCirculation γ)
  have hcoord (i : Fin n) := ((((hs.2 i).1.sub hcx).pow 2).add
    (((hs.2 i).2.sub hcy).pow 2)).const_mul (γ i)
  have hsum := HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun i _ => hcoord i
  change HasDerivAt (fun s => ∑ i, γ i *
    (((z s i).1-(circulationCenter γ (z s)).1)^2+
     ((z s i).2-(circulationCenter γ (z s)).2)^2)) 0 t
  convert hsum using 1
  symm
  calc
    _ = 2 * ∑ i, γ i *
        (((z t i).1-(circulationCenter γ (z t)).1)*(velocity γ (z t) i).1 +
         ((z t i).2-(circulationCenter γ (z t)).2)*(velocity γ (z t) i).2) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      simp only [Pi.sub_apply,sub_zero,Nat.reduceSub,pow_one,Nat.cast_ofNat]
      ring
    _ = 0 := by rw [angularImpulse_flux,mul_zero]

theorem centeredAngularImpulse_constantOn {n : ℕ} {γ : Fin n → ℝ} {z : ℝ → Configuration n}
    {a b : ℝ} (hsol : ∀ t ∈ Icc a b, SolvesAt γ z t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    centeredAngularImpulse γ (z s) = centeredAngularImpulse γ (z t) := by
  let F (t : ℝ) := centeredAngularImpulse γ (z t)
  have hD (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt F 0 (Icc a b) u :=
    (centeredAngularImpulse_conserved_at (hsol u hu)).hasDerivWithinAt
  by_cases hab : a < b
  · have hU : UniqueDiffOn ℝ (Icc a b) := uniqueDiffOn_Icc hab
    have hconst : ∀ u ∈ Icc a b, F u = F a := constant_of_derivWithin_zero
      (fun u hu => (hD u hu).differentiableWithinAt)
      (fun u hu => (hD u ⟨hu.1,hu.2.le⟩).derivWithin (hU u ⟨hu.1,hu.2.le⟩))
    exact (hconst s hs).trans (hconst t ht).symm
  · have he : s = t := by linarith [hs.1,hs.2,ht.1,ht.2]
    rw [he]

theorem totalCirculation_four (m : ℝ) : totalCirculation (fourCirculations m) = m+3 := by
  norm_num [totalCirculation,fourCirculations,Fin.sum_univ_succ]
  ring

theorem centeredAngularImpulse_chart (m q x X y Y : ℝ) (hm : m+3 ≠ 0) :
    centeredAngularImpulse (fourCirculations m) (gaugeChart q x X y Y) =
    2*q^2 + gaugeImpulseShape ((m+2)/(m+3)) (-m/(m+3)) (3*m/(m+3)) x X y Y := by
  have hcenter : circulationCenter (fourCirculations m) (gaugeChart q x X y Y) =
      gaugeCentroid m x X y Y := by
    unfold circulationCenter
    rw [totalCirculation_four]
    ext <;> norm_num [gaugeChart,fourCirculations,Fin.sum_univ_succ,gaugeCentroid]
  unfold centeredAngularImpulse
  rw [hcenter]
  exact gauge_centered_angularImpulse m q x X y Y hm

def c1ShapeDisplacement (k l : ℝ) (z : Configuration 4) : Fin 4 → ℝ :=
  ![(baseFrame z 2).1,(baseFrame z 3).1,(baseFrame z 2).2+k,(baseFrame z 3).2-l]

theorem c1_width_on_actual_impulse {m k l : ℝ} (hm : m+3 ≠ 0)
    {z : Configuration 4} (hz : CollisionFree z)
    (hI : centeredAngularImpulse (fourCirculations m) z =
      centeredAngularImpulse (fourCirculations m) (kite k l)) :
    let q := halfBaseNorm (halfBaseX z) (halfBaseY z)
    q = c1FixedWidth m k l (baseFrame z 2).1 (baseFrame z 3).1
      (baseFrame z 2).2 (baseFrame z 3).2 := by
  let q := halfBaseNorm (halfBaseX z) (halfBaseY z)
  obtain ⟨hq,hchart⟩ := baseFrame_chart z hz
  change 0 < q at hq
  have hγ : totalCirculation (fourCirculations m) ≠ 0 := by rwa [totalCirculation_four]
  have h := (centeredAngularImpulse_baseFrame hγ z hz).trans hI
  rw [hchart] at h
  change centeredAngularImpulse (fourCirculations m)
    (gaugeChart q (baseFrame z 2).1 (baseFrame z 3).1 (baseFrame z 2).2 (baseFrame z 3).2) =
    centeredAngularImpulse (fourCirculations m) (gaugeChart 1 0 0 (-k) l) at h
  rw [centeredAngularImpulse_chart _ _ _ _ _ _ hm,
      centeredAngularImpulse_chart _ _ _ _ _ _ hm] at h
  unfold c1FixedWidth gaugeFixedWidth
  rw [show 1-(gaugeImpulseShape ((m+2)/(m+3)) (-m/(m+3)) (3*m/(m+3))
      (baseFrame z 2).1 (baseFrame z 3).1 (baseFrame z 2).2 (baseFrame z 3).2 -
      gaugeImpulseShape ((m+2)/(m+3)) (-m/(m+3)) (3*m/(m+3)) 0 0 (-k) l)/2 = q^2
    by linarith only [h]]
  exact (Real.sqrt_sq hq.le).symm

/-- Exact nonlinear C1 reduction of an arbitrary actual solution on the
reference impulse level. No symmetry of the perturbation or positivity
of the conserved impulse is required. -/
theorem c1_solution_satisfies_section_at {m k l t : ℝ} (hm : m+3 ≠ 0)
    {z : ℝ → Configuration 4} (hs : SolvesAt (fourCirculations m) z t)
    (hI : centeredAngularImpulse (fourCirculations m) (z t) =
      centeredAngularImpulse (fourCirculations m) (kite k l)) (i : Fin 4) :
    HasDerivAt (fun s => c1ShapeDisplacement k l (z s) i)
      (c1SectionField m k l (c1ShapeDisplacement k l (z t)) i) t := by
  have hw := c1_width_on_actual_impulse hm hs.1 hI
  have h2 := base_frame_velocity_any_solution hs 2
  have h3 := base_frame_velocity_any_solution hs 3
  dsimp only at hw h2 h3
  rw [hw] at h2 h3
  fin_cases i
  · simpa [c1ShapeDisplacement,c1SectionField] using h2.1
  · simpa [c1ShapeDisplacement,c1SectionField] using h3.1
  · simpa [c1ShapeDisplacement,c1SectionField] using h2.2.add_const k
  · simpa [c1ShapeDisplacement,c1SectionField] using h3.2.sub_const l

/-- If the initial perturbation has the reference impulse, its shape follows
the exact nonlinear section field all along its collision-free trajectory. -/
theorem c1_solution_satisfies_section_on {m k l a b : ℝ} (hm : m+3 ≠ 0)
    {z : ℝ → Configuration 4} (hsol : ∀ t ∈ Icc a b, SolvesAt (fourCirculations m) z t)
    (hab : a ≤ b)
    (hI : centeredAngularImpulse (fourCirculations m) (z a) =
      centeredAngularImpulse (fourCirculations m) (kite k l))
    {t : ℝ} (ht : t ∈ Icc a b) (i : Fin 4) :
    HasDerivAt (fun s => c1ShapeDisplacement k l (z s) i)
      (c1SectionField m k l (c1ShapeDisplacement k l (z t)) i) t := by
  apply c1_solution_satisfies_section_at hm (hsol t ht) _ i
  exact (centeredAngularImpulse_constantOn hsol ht ⟨le_rfl,hab⟩).trans hI

theorem baseFrame_gaugeChart {q x X y Y : ℝ} (hq : 0 < q) :
    baseFrame (gaugeChart q x X y Y) = gaugeChart q x X y Y := by
  let z := gaugeChart q x X y Y
  have hx : halfBaseX z = q := by simp [z,halfBaseX,gaugeChart]
  have hy : halfBaseY z = 0 := by simp [z,halfBaseY,gaugeChart]
  have hmX (i : Fin 4) : rawMidpointX z i = (z i).1 := by simp [z,rawMidpointX,gaugeChart]
  have hmY (i : Fin 4) : rawMidpointY z i = (z i).2 := by simp [z,rawMidpointY,gaugeChart]
  have hn : halfBaseNorm (halfBaseX z) (halfBaseY z) = q := by
    simp [hx,hy,halfBaseNorm,Real.sqrt_sq hq.le]
  funext i
  change baseFrame z i = z i
  ext <;> simp only [baseFrame,hn] <;> simp [hx,hy,hmX,hmY,div_self hq.ne']

/-- A rotating physical kite is a genuine equilibrium of the section field. -/
theorem c1_rotating_kite_section_equilibrium {m k l ω : ℝ} {c : ℝ × ℝ}
    (hm : m+3 ≠ 0) (hz : CollisionFree (kite k l))
    (hrot : RotatesAt (fourCirculations m) (kite k l) c ω) :
    c1SectionField m k l 0 = 0 := by
  let z := rigidRotation (kite k l) c ω
  have hs : SolvesAt (fourCirculations m) z 0 := rigidRotation_solves hz hrot 0
  have hI : centeredAngularImpulse (fourCirculations m) (z 0) =
      centeredAngularImpulse (fourCirculations m) (kite k l) := by
    change centeredAngularImpulse (fourCirculations m) (rigidRotation (kite k l) c ω 0) = _
    rw [rigidRotation_initial]
  have hfr (s : ℝ) : baseFrame (z s) = kite k l := by
    funext j
    change baseFrame (fun i => rotateAbout c (ω*s) (kite k l i)) j = _
    rw [baseFrame_rotate]
    change baseFrame (gaugeChart 1 0 0 (-k) l) j = gaugeChart 1 0 0 (-k) l j
    rw [baseFrame_gaugeChart (by norm_num : (0 : ℝ) < 1)]
  have hp (s : ℝ) : c1ShapeDisplacement k l (z s) = 0 := by
    unfold c1ShapeDisplacement
    rw [hfr]
    funext j
    fin_cases j <;> simp [kite]
  funext i
  have hd := c1_solution_satisfies_section_at hm hs hI i
  rw [show (fun s => c1ShapeDisplacement k l (z s) i) = fun _ : ℝ => 0 by
      funext s; rw [hp]; rfl, hp] at hd
  exact hd.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))

end
end KiteDynamics
