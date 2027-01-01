import Mathlib
import IsotropicCost

/-!
# Implicit Differentiation & First-Order Perturbation Calculus (`HasDerivAt`)

Lean 4.36.0 + Mathlib module formalizing:
1. Exact derivatives (`HasDerivAt`) of `coherenceOfFidelity d`,
   `exactIsoCost d` (on the entangled region `d * F > 1`), and
   `exactCoherenceCost d`.
2. Strict monotonicity of `exactIsoCost d` on `F ≥ 1 / d`.
3. Directional derivative of finite unequal-fidelity product costs.
4. Implicit-function differentiation for linear normalization and moment-matching
   constraints (tangent space to the probability simplex `Δ_{m-1}` and first-order
   perturbation equations for open-box certificate repairs).
-/

namespace IsotropicZeroErrorSchmidt.ImplicitDeriv

open Filter Topology BigOperators IsotropicZeroErrorSchmidt.Mathlib

theorem hasDerivAt_coherenceOfFidelity (d : ℕ) (F : ℝ) :
    HasDerivAt (coherenceOfFidelity d) ((d : ℝ) / ((d : ℝ) - 1)) F := by
  unfold coherenceOfFidelity
  have h1 : HasDerivAt (fun x : ℝ => (d : ℝ) * x - 1) (d : ℝ) F := by
    simpa using ((hasDerivAt_id F).const_mul (d : ℝ)).sub_const 1
  exact h1.div_const ((d : ℝ) - 1)

theorem hasDerivAt_exactIsoCost_of_gt (d : ℕ) (hd : 0 < d) (F : ℝ)
    (hF : 1 < (d : ℝ) * F) :
    HasDerivAt (exactIsoCost d) (1 / (F * Real.log 2)) F := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hF_pos : 0 < F := by nlinarith
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlin : HasDerivAt (fun x : ℝ => (d : ℝ) * x) (d : ℝ) F := by
    simpa using (hasDerivAt_id F).const_mul (d : ℝ)
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((d : ℝ) * x)) ((d : ℝ) / ((d : ℝ) * F)) F :=
    hlin.log (by linarith)
  have hlogb :
      HasDerivAt (fun x : ℝ => Real.logb 2 ((d : ℝ) * x))
        (((d : ℝ) / ((d : ℝ) * F)) / Real.log 2) F := by
    simpa only [Real.logb] using hlog.div_const (Real.log 2)
  have hderiv_eq : ((d : ℝ) / ((d : ℝ) * F)) / Real.log 2 = 1 / (F * Real.log 2) := by
    field_simp [hd_pos.ne', hF_pos.ne', hlog2_ne]
  rw [hderiv_eq] at hlogb
  have hev : (fun x : ℝ => exactIsoCost d x) =ᶠ[𝓝 F]
      (fun x : ℝ => Real.logb 2 ((d : ℝ) * x)) := by
    have hopen : IsOpen {x : ℝ | 1 < (d : ℝ) * x} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_id)
    filter_upwards [hopen.mem_nhds hF] with x hx
    unfold exactIsoCost
    rw [max_eq_right (le_of_lt hx)]
  exact hlogb.congr_of_eventuallyEq hev

theorem hasDerivAt_exactCoherenceCost (d : ℕ) (r : ℝ)
    (hr : 0 < 1 + ((d : ℝ) - 1) * r) :
    HasDerivAt (exactCoherenceCost d)
      (((d : ℝ) - 1) / ((1 + ((d : ℝ) - 1) * r) * Real.log 2)) r := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlin : HasDerivAt (fun x : ℝ => 1 + ((d : ℝ) - 1) * x) ((d : ℝ) - 1) r := by
    simpa using ((hasDerivAt_id r).const_mul ((d : ℝ) - 1)).const_add 1
  have hlog :
      HasDerivAt (fun x : ℝ => Real.log (1 + ((d : ℝ) - 1) * x))
        (((d : ℝ) - 1) / (1 + ((d : ℝ) - 1) * r)) r :=
    hlin.log hr.ne'
  have hlogb :
      HasDerivAt (exactCoherenceCost d)
        ((((d : ℝ) - 1) / (1 + ((d : ℝ) - 1) * r)) / Real.log 2) r := by
    convert hlog.div_const (Real.log 2) using 1
    funext x
    simp [exactCoherenceCost, Real.logb]
  have hderiv_eq :
      (((d : ℝ) - 1) / (1 + ((d : ℝ) - 1) * r)) / Real.log 2 =
        ((d : ℝ) - 1) / ((1 + ((d : ℝ) - 1) * r) * Real.log 2) := by
    field_simp [hr.ne', hlog2_ne]
  rwa [hderiv_eq] at hlogb

theorem exactIsoCost_strictMonoOn (d : ℕ) (hd : 0 < d) :
    StrictMonoOn (exactIsoCost d) {F : ℝ | 1 / (d : ℝ) ≤ F} := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  intro F₁ hF₁ F₂ hF₂ hlt
  have h1 : 1 ≤ (d : ℝ) * F₁ := (div_le_iff₀' hd_pos).mp hF₁
  have h2 : 1 ≤ (d : ℝ) * F₂ := (div_le_iff₀' hd_pos).mp hF₂
  unfold exactIsoCost
  rw [max_eq_right h1, max_eq_right h2]
  exact Real.logb_lt_logb (by norm_num) (by linarith) (mul_lt_mul_of_pos_left hlt hd_pos)

theorem hasDerivAt_sum_logb {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (f' : ι → ℝ) (t : ℝ)
    (hpos : ∀ i ∈ s, 0 < f i t)
    (hderiv : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, Real.logb 2 (f i x))
      (∑ i ∈ s, (f' i / f i t) / Real.log 2) t := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using hasDerivAt_const t (0 : ℝ)
  | cons a s ha ih =>
    have ha_pos : 0 < f a t := hpos a (Finset.mem_cons_self a s)
    have ha_der : HasDerivAt (f a) (f' a) t := hderiv a (Finset.mem_cons_self a s)
    have ha_logb :
        HasDerivAt (fun x => Real.logb 2 (f a x)) ((f' a / f a t) / Real.log 2) t := by
      simpa only [Real.logb] using (ha_der.log ha_pos.ne').div_const (Real.log 2)
    have hs_der :=
      ih (fun i hi => hpos i (Finset.mem_cons_of_mem hi))
        (fun i hi => hderiv i (Finset.mem_cons_of_mem hi))
    convert ha_logb.add hs_der using 1
    · ext x
      simp [Finset.sum_cons]
    · rw [Finset.sum_cons]

theorem hasDerivAt_fidelity_of_implicit_linear (g : ℝ → ℝ) (a b c t₀ : ℝ)
    (hb : b ≠ 0) (hlin : ∀ t : ℝ, a * t + b * g t = c) :
    HasDerivAt g (-a / b) t₀ := by
  have hg : g = fun t : ℝ => (c - a * t) / b := by
    funext t
    have ht := hlin t
    field_simp [hb]
    linarith
  rw [hg]
  have hnum : HasDerivAt (fun t : ℝ => c - a * t) (-a) t₀ := by
    convert (hasDerivAt_const t₀ c).sub ((hasDerivAt_id t₀).const_mul a) using 1
    · funext t; simp
    · ring
  exact hnum.div_const b

theorem hasDerivAt_linear_constraint_sum {m : ℕ}
    (w : Fin m → ℝ → ℝ) (w' : Fin m → ℝ) (t₀ : ℝ)
    (hderiv : ∀ j : Fin m, HasDerivAt (w j) (w' j) t₀)
    (hsum : ∀ t : ℝ, ∑ j : Fin m, w j t = 1) :
    ∑ j : Fin m, w' j = 0 := by
  have hadd : ∀ s : Finset (Fin m),
      HasDerivAt (fun t => ∑ j ∈ s, w j t) (∑ j ∈ s, w' j) t₀ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
    | cons a s ha ih =>
      convert (hderiv a).add ih using 1
      · ext t
        simp [ha]
      · rw [Finset.sum_cons]
  have h1 : HasDerivAt (fun t => ∑ j : Fin m, w j t) (∑ j : Fin m, w' j) t₀ :=
    hadd Finset.univ
  have h2 : HasDerivAt (fun t => ∑ j : Fin m, w j t) 0 t₀ := by
    have hfun : (fun t => ∑ j : Fin m, w j t) = fun _ => (1 : ℝ) := funext hsum
    rw [hfun]
    exact hasDerivAt_const t₀ (1 : ℝ)
  exact h1.unique h2

theorem hasDerivAt_moment_constraint_sum {m : ℕ}
    (w : Fin m → ℝ → ℝ) (w' : Fin m → ℝ) (φ : Fin m → ℝ) (c t₀ : ℝ)
    (hderiv : ∀ j : Fin m, HasDerivAt (w j) (w' j) t₀)
    (hsum : ∀ t : ℝ, ∑ j : Fin m, w j t * φ j = c) :
    ∑ j : Fin m, w' j * φ j = 0 := by
  have hadd : ∀ s : Finset (Fin m),
      HasDerivAt (fun t => ∑ j ∈ s, w j t * φ j) (∑ j ∈ s, w' j * φ j) t₀ := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simpa using hasDerivAt_const t₀ (0 : ℝ)
    | cons a s ha ih =>
      convert ((hderiv a).mul_const (φ a)).add ih using 1
      · ext t
        simp [ha]
      · rw [Finset.sum_cons]
  have h1 : HasDerivAt (fun t => ∑ j : Fin m, w j t * φ j) (∑ j : Fin m, w' j * φ j) t₀ :=
    hadd Finset.univ
  have h2 : HasDerivAt (fun t => ∑ j : Fin m, w j t * φ j) 0 t₀ := by
    have hfun : (fun t => ∑ j : Fin m, w j t * φ j) = fun _ => c := funext hsum
    rw [hfun]
    exact hasDerivAt_const t₀ c
  exact h1.unique h2

end IsotropicZeroErrorSchmidt.ImplicitDeriv
