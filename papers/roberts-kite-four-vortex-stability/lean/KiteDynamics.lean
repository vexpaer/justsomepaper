module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

/-!
The collision-free real point-vortex vector field and its momentum identities.
Time is normalized to absorb the factor 1/(2π).
-/

@[expose] public section

namespace KiteDynamics

noncomputable section

open Finset
open scoped BigOperators

abbrev Configuration (n : ℕ) := Fin n → ℝ × ℝ

def distanceSq {n : ℕ} (z : Configuration n) (i j : Fin n) : ℝ :=
  ((z i).1 - (z j).1)^2 + ((z i).2 - (z j).2)^2

def CollisionFree {n : ℕ} (z : Configuration n) : Prop :=
  Function.Injective z

def pairX {n : ℕ} (z : Configuration n) (i j : Fin n) : ℝ :=
  -((z i).2 - (z j).2) / distanceSq z i j

def pairY {n : ℕ} (z : Configuration n) (i j : Fin n) : ℝ :=
  ((z i).1 - (z j).1) / distanceSq z i j

def velocity {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) (i : Fin n) : ℝ × ℝ :=
  (∑ j, γ j * pairX z i j, ∑ j, γ j * pairY z i j)

def angularImpulse {n : ℕ} (γ : Fin n → ℝ) (c : ℝ × ℝ)
    (z : Configuration n) : ℝ :=
  ∑ i, γ i * (((z i).1-c.1)^2 + ((z i).2-c.2)^2)

def RotatesAt {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n)
    (c : ℝ × ℝ) (ω : ℝ) : Prop :=
  ∀ i, velocity γ z i = (-ω * ((z i).2 - c.2), ω * ((z i).1 - c.1))

def fourCirculations (m : ℝ) : Fin 4 → ℝ :=
  fun i => if i = 3 then m else 1

def kite (k l : ℝ) : Configuration 4 :=
  ![(-1, 0), (1, 0), (0, -k), (0, l)]

/-- Coordinatewise derivative of a trajectory of the actual planar vortex ODE. -/
def SolvesAt {n : ℕ} (γ : Fin n → ℝ) (z : ℝ → Configuration n) (t : ℝ) : Prop :=
  CollisionFree (z t) ∧ ∀ i,
    HasDerivAt (fun s => (z s i).1) (velocity γ (z t) i).1 t ∧
    HasDerivAt (fun s => (z s i).2) (velocity γ (z t) i).2 t

theorem distanceSq_comm {n : ℕ} (z : Configuration n) (i j : Fin n) :
    distanceSq z i j = distanceSq z j i := by
  unfold distanceSq
  ring

private theorem distanceSq_ne_zero {n : ℕ} {z : Configuration n}
    (hz : CollisionFree z) {i j : Fin n} (h : i ≠ j) : distanceSq z i j ≠ 0 := by
  intro hzero
  apply h (hz (Prod.ext _ _))
  · unfold distanceSq at hzero
    nlinarith only [hzero, sq_nonneg ((z i).1 - (z j).1), sq_nonneg ((z i).2 - (z j).2)]
  · unfold distanceSq at hzero
    nlinarith only [hzero, sq_nonneg ((z i).1 - (z j).1), sq_nonneg ((z i).2 - (z j).2)]

private theorem pairX_antisymmetric {n : ℕ} (z : Configuration n) (i j : Fin n) :
    pairX z i j = -pairX z j i := by
  unfold pairX
  rw [distanceSq_comm z j i, ← neg_div]
  congr 1
  ring

private theorem pairY_antisymmetric {n : ℕ} (z : Configuration n) (i j : Fin n) :
    pairY z i j = -pairY z j i := by
  unfold pairY
  rw [distanceSq_comm z j i, ← neg_div]
  congr 1
  ring

private theorem skew_sum {n : ℕ} (f : Fin n → Fin n → ℝ)
    (h : ∀ i j, f i j = -f j i) : ∑ i, ∑ j, f i j = 0 := by
  have heq : ∑ i, ∑ j, f i j = -(∑ i, ∑ j, f i j) := calc
    _ = ∑ i, ∑ j, -f j i := by simp only [← h]
    _ = -(∑ i, ∑ j, f j i) := by simp only [sum_neg_distrib]
    _ = _ := by rw [Finset.sum_comm]
  linarith

private theorem weighted_skew_sum {n : ℕ} (γ : Fin n → ℝ) (f : Fin n → Fin n → ℝ)
    (h : ∀ i j, f i j = -f j i) :
    ∑ i, γ i * (∑ j, γ j * f i j) = 0 := by
  simp only [mul_sum]
  apply skew_sum
  intro i j
  rw [h i j]
  ring

theorem linearImpulseX_flux {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) :
    ∑ i, γ i * (velocity γ z i).1 = 0 :=
  weighted_skew_sum γ (pairX z) (pairX_antisymmetric z)

theorem linearImpulseY_flux {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) :
    ∑ i, γ i * (velocity γ z i).2 = 0 :=
  weighted_skew_sum γ (pairY z) (pairY_antisymmetric z)

theorem linearImpulse_conserved_at {n : ℕ} {γ : Fin n → ℝ}
    {z : ℝ → Configuration n} {t : ℝ} (h : SolvesAt γ z t) :
    HasDerivAt (fun s => ∑ i, γ i * (z s i).1) 0 t ∧
    HasDerivAt (fun s => ∑ i, γ i * (z s i).2) 0 t := by
  constructor
  · rw [← linearImpulseX_flux γ (z t)]
    exact HasDerivAt.fun_sum fun i _ => (h.2 i).1.const_mul (γ i)
  · rw [← linearImpulseY_flux γ (z t)]
    exact HasDerivAt.fun_sum fun i _ => (h.2 i).2.const_mul (γ i)

theorem angularImpulse_flux {n : ℕ} (γ : Fin n → ℝ) (c : ℝ × ℝ)
    (z : Configuration n) :
    ∑ i, γ i * (((z i).1-c.1) * (velocity γ z i).1
              + ((z i).2-c.2) * (velocity γ z i).2) = 0 := by
  simp only [velocity, mul_sum, ← sum_add_distrib]
  apply skew_sum
  intro i j
  unfold pairX pairY
  rw [distanceSq_comm z j i]
  ring

theorem angularImpulse_conserved_at {n : ℕ} {γ : Fin n → ℝ}
    {z : ℝ → Configuration n} {t : ℝ} (h : SolvesAt γ z t) (c : ℝ × ℝ) :
    HasDerivAt (fun s => angularImpulse γ c (z s)) 0 t := by
  have hd := HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun i _ =>
    ((((h.2 i).1.sub_const c.1).pow 2).add
      (((h.2 i).2.sub_const c.2).pow 2)).const_mul (γ i)
  change HasDerivAt (fun s => ∑ i, γ i * (((z s i).1-c.1)^2 + ((z s i).2-c.2)^2)) 0 t
  convert hd using 1
  rw [← mul_zero (2 : ℝ), ← angularImpulse_flux γ c (z t), mul_sum]
  apply sum_congr rfl
  intro i _
  ring

private theorem paired_virial {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n)
    (hz : CollisionFree z) (c : ℝ × ℝ) (i j : Fin n) :
    let a i j := γ i * γ j * (((z i).1-c.1)*pairY z i j - ((z i).2-c.2)*pairX z i j)
    a i j + a j i = if i = j then 0 else γ i * γ j := by
  dsimp
  by_cases h : i = j
  · subst j
    simp [pairX, pairY]
  · simp only [ite_eq_right h, pairX, pairY]
    rw [distanceSq_comm z j i]
    field_simp [distanceSq_ne_zero hz h]
    unfold distanceSq
    ring

theorem vortex_virial {n : ℕ} (γ : Fin n → ℝ) {z : Configuration n}
    (hz : CollisionFree z) {c : ℝ × ℝ} {ω : ℝ} (h : RotatesAt γ z c ω) :
    2 * ω * angularImpulse γ c z =
      ∑ i, ∑ j, if i = j then 0 else γ i * γ j := by
  let a i j := γ i * γ j * (((z i).1-c.1)*pairY z i j - ((z i).2-c.2)*pairX z i j)
  have ha : (∑ i, ∑ j, a i j) = ω * angularImpulse γ c z := by
    unfold angularImpulse
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have hy := congrArg Prod.snd (h i)
    have hx := congrArg Prod.fst (h i)
    change (∑ j, γ j * pairY z i j) = ω * ((z i).1-c.1) at hy
    change (∑ j, γ j * pairX z i j) = -ω * ((z i).2-c.2) at hx
    calc
      _ = γ i * (((z i).1-c.1)*(∑ j, γ j * pairY z i j) -
                 ((z i).2-c.2)*(∑ j, γ j * pairX z i j)) := by
        simp only [a, mul_sub, mul_sum, ← sum_sub_distrib]
        apply sum_congr rfl
        intro j _
        ring
      _ = _ := by rw [hy, hx]; ring
  calc
    _ = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a i j) := by rw [ha]; ring
    _ = (∑ i, ∑ j, a i j) + (∑ i, ∑ j, a j i) := by
      congr 1
      exact Finset.sum_comm
    _ = _ := by
      simp only [← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => paired_virial γ z hz c i j

theorem four_vortex_virial (m : ℝ) {z : Configuration 4}
    (hz : CollisionFree z) {c : ℝ × ℝ} {ω : ℝ}
    (h : RotatesAt (fourCirculations m) z c ω) :
    ω * angularImpulse (fourCirculations m) c z = 3*(1+m) := by
  have hv := vortex_virial (fourCirculations m) hz h
  simp [Fin.sum_univ_succ, fourCirculations] at hv
  linarith

theorem no_stationary_at_zero_total_circulation {z : Configuration 4}
    (hz : CollisionFree z) (c : ℝ × ℝ) :
    ¬ RotatesAt (fourCirculations (-3)) z c 0 := by
  intro h
  have hvirial := four_vortex_virial (-3) hz h
  linarith

def hamiltonian {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) : ℝ :=
  - (1/4) * ∑ i, ∑ j, γ i * γ j * Real.log (distanceSq z i j)

private def energyPair {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n)
    (v : Configuration n) (i j : Fin n) : ℝ :=
  γ i * γ j * (pairY z i j * (v i).1 - pairX z i j * (v i).2)

private theorem energyPair_sum {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) :
    ∑ i, ∑ j, energyPair γ z (velocity γ z) i j = 0 := by
  apply sum_eq_zero
  intro i _
  calc
    _ = γ i * ((velocity γ z i).1 * (∑ j, γ j * pairY z i j) -
               (velocity γ z i).2 * (∑ j, γ j * pairX z i j)) := by
      simp only [mul_sub, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro j _
      unfold energyPair
      ring
    _ = 0 := by
      change γ i * ((velocity γ z i).1 * (velocity γ z i).2 -
                    (velocity γ z i).2 * (velocity γ z i).1) = 0
      ring

private theorem pairEnergy_deriv {n : ℕ} {γ : Fin n → ℝ}
    {z : ℝ → Configuration n} {t : ℝ} (h : SolvesAt γ z t) (i j : Fin n) :
    HasDerivAt (fun s => γ i * γ j * Real.log (distanceSq (z s) i j))
      (2 * (energyPair γ (z t) (velocity γ (z t)) i j +
            energyPair γ (z t) (velocity γ (z t)) j i)) t := by
  by_cases hij : i = j
  · subst j
    simp only [distanceSq, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, Real.log_zero,
      mul_zero, zero_mul, energyPair, pairX, pairY, neg_zero, zero_div]
    exact hasDerivAt_const t (0 : ℝ)
  · have dx := (h.2 i).1.sub (h.2 j).1
    have dy := (h.2 i).2.sub (h.2 j).2
    have hd := (dx.pow 2).add (dy.pow 2)
    have hlog := (hd.log (distanceSq_ne_zero h.1 hij)).const_mul (γ i * γ j)
    convert hlog using 1
    · rfl
    · unfold energyPair pairY pairX
      rw [distanceSq_comm (z t) j i]
      unfold distanceSq
      norm_num
      ring

theorem hamiltonian_conserved_at {n : ℕ} {γ : Fin n → ℝ}
    {z : ℝ → Configuration n} {t : ℝ} (h : SolvesAt γ z t) :
    HasDerivAt (fun s => hamiltonian γ (z s)) 0 t := by
  have hd := (HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun i _ =>
    HasDerivAt.fun_sum (u := (univ : Finset (Fin n))) fun j _ =>
      pairEnergy_deriv h i j).const_mul (-(1/4 : ℝ))
  unfold hamiltonian
  convert hd using 1
  have hflip : (∑ i, ∑ j, energyPair γ (z t) (velocity γ (z t)) j i) = 0 := by
    rw [Finset.sum_comm, energyPair_sum]
  simp only [← mul_sum, sum_add_distrib, energyPair_sum, hflip, add_zero, mul_zero]

def kiteCurve (k l : ℝ) : ℝ :=
  (l^2-3)*(k^3*l+k^2*l^2) + (5*l^3+l)*k + 3*l^4-3*l^2-2

def kiteOmega (m k l : ℝ) : ℝ :=
  1/2 + 1/(1+k^2) + m/(1+l^2)

theorem kite_balance (m k l c ω : ℝ) :
    RotatesAt (fourCirculations m) (kite k l) (0,c) ω ↔
      ω = kiteOmega m k l ∧
      ω*c = m*l/(1+l^2) - k/(1+k^2) ∧
      -2*k/(1+k^2) - m/(k+l) = ω*(-k-c) ∧
      2*l/(1+l^2) + 1/(k+l) = ω*(l-c) := by
  have balance_formula : ∀ i : Fin 4, velocity (fourCirculations m) (kite k l) i =
      ![(m*l/(1+l^2)-k/(1+k^2), -kiteOmega m k l),
        (m*l/(1+l^2)-k/(1+k^2), kiteOmega m k l),
        (2*k/(1+k^2) + m*(k+l)/(k+l)^2, 0),
        (-2*l/(1+l^2) - (k+l)/(k+l)^2, 0)] i := by
    intro i
    fin_cases i <;> ext <;>
      simp [velocity, Fin.sum_univ_succ, fourCirculations, pairX, pairY,
        distanceSq, kite, kiteOmega] <;>
      ring
  have cancel (x : ℝ) : x/x^2 = 1/x := by
    by_cases h : x = 0
    · simp [h]
    · field_simp
  have cancelMul : m*(k+l)/(k+l)^2 = m/(k+l) := calc
    _ = m*((k+l)/(k+l)^2) := by simp only [div_eq_mul_inv]; ring
    _ = _ := by rw [cancel]; ring
  constructor
  · intro h
    have hy := congrArg Prod.snd (h 1)
    have hx := congrArg Prod.fst (h 1)
    have h3 := congrArg Prod.fst (h 2)
    have h4 := congrArg Prod.fst (h 3)
    rw [balance_formula] at hy hx h3 h4
    simp [kite] at hy hx h3 h4
    refine ⟨by linarith, by linarith, ?_, ?_⟩
    · rw [cancelMul] at h3
      simp only [div_eq_mul_inv] at h3 ⊢
      linarith
    · rw [cancel] at h4
      simp only [div_eq_mul_inv] at h4 ⊢
      linarith
  · rintro ⟨hω, hc, h3, h4⟩ i
    rw [balance_formula]
    fin_cases i <;> ext <;> simp [kite] <;> try linarith
    · rw [cancelMul]
      simp only [div_eq_mul_inv] at h3 ⊢
      linarith
    · rw [cancel]
      simp only [div_eq_mul_inv] at h4 ⊢
      linarith

theorem rotating_kite_on_curve (m k l c ω : ℝ) (hsep : k+l ≠ 0)
    (h : RotatesAt (fourCirculations m) (kite k l) (0,c) ω) :
    kiteCurve k l = 0 := by
  obtain ⟨hω, hc, _, h4⟩ := (kite_balance m k l c ω).mp h
  have h1 : 1+k^2 ≠ 0 := by positivity
  have h2 : 1+l^2 ≠ 0 := by positivity
  have hterm : 2*l/(1+l^2) + 1/(k+l) =
      kiteOmega m k l*l - (m*l/(1+l^2) - k/(1+k^2)) := by
    rw [← hc, ← hω]
    linarith
  unfold kiteOmega at hterm
  field_simp [h1, h2, hsep] at hterm
  unfold kiteCurve
  linarith only [hterm]

end

end KiteDynamics
