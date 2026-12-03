module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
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

def rotateVector (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ*p.1 - Real.sin θ*p.2, Real.sin θ*p.1 + Real.cos θ*p.2)

def rotateAbout (c : ℝ × ℝ) (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let r := rotateVector θ (p.1-c.1, p.2-c.2)
  (c.1+r.1, c.2+r.2)

theorem distanceSq_rotate {n : ℕ} (z : Configuration n) (c : ℝ × ℝ) (θ : ℝ)
    (i j : Fin n) :
    distanceSq (fun k => rotateAbout c θ (z k)) i j = distanceSq z i j := by
  simp only [distanceSq, rotateAbout, rotateVector]
  linear_combination (((z i).1-(z j).1)^2+((z i).2-(z j).2)^2)*Real.sin_sq_add_cos_sq θ

theorem velocity_rotate {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n)
    (c : ℝ × ℝ) (θ : ℝ) (i : Fin n) :
    velocity γ (fun k => rotateAbout c θ (z k)) i = rotateVector θ (velocity γ z i) := by
  ext
  · simp only [velocity, rotateVector, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro j _
    unfold pairX pairY
    rw [distanceSq_rotate]
    simp only [rotateAbout, rotateVector]
    ring
  · simp only [velocity, rotateVector, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold pairX pairY
    rw [distanceSq_rotate]
    simp only [rotateAbout, rotateVector]
    ring

def rigidRotation {n : ℕ} (z : Configuration n) (c : ℝ × ℝ) (ω : ℝ)
    (t : ℝ) : Configuration n := fun i => rotateAbout c (ω*t) (z i)

theorem rigidRotation_initial {n : ℕ} (z : Configuration n) (c : ℝ × ℝ) (ω : ℝ) :
    rigidRotation z c ω 0 = z := by
  funext i
  ext <;> simp [rigidRotation, rotateAbout, rotateVector]

theorem rigidRotation_solves {n : ℕ} {γ : Fin n → ℝ} {z : Configuration n}
    (hz : CollisionFree z) {c : ℝ × ℝ} {ω : ℝ} (h : RotatesAt γ z c ω) (t : ℝ) :
    SolvesAt γ (rigidRotation z c ω) t := by
  constructor
  · intro i j hij
    by_contra hne
    have hd := distanceSq_rotate z c (ω*t) i j
    have hzero : distanceSq (rigidRotation z c ω t) i j = 0 := by
      simp [distanceSq, hij]
    exact distanceSq_ne_zero hz hne (hd ▸ hzero)
  · intro i
    have ht : HasDerivAt (fun s : ℝ => ω*s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hc := (Real.hasDerivAt_cos (ω*t)).comp t ht
    have hs := (Real.hasDerivAt_sin (ω*t)).comp t ht
    have hx := (((hc.mul_const ((z i).1-c.1)).sub (hs.mul_const ((z i).2-c.2)))).const_add c.1
    have hy := (((hs.mul_const ((z i).1-c.1)).add (hc.mul_const ((z i).2-c.2)))).const_add c.2
    have hv := velocity_rotate γ z c (ω*t) i
    rw [h i] at hv
    change (HasDerivAt (fun s => (rigidRotation z c ω s i).1) _ t) ∧
      HasDerivAt (fun s => (rigidRotation z c ω s i).2) _ t
    unfold rigidRotation
    rw [hv]
    constructor
    · convert hx using 1
      · rfl
      · unfold rotateVector
        ring
    · convert hy using 1
      · rfl
      · unfold rotateVector
        ring

def translateVector (a p : ℝ × ℝ) : ℝ × ℝ := (a.1+p.1, a.2+p.2)

theorem distanceSq_translate {n : ℕ} (z : Configuration n) (a : ℝ × ℝ) (i j : Fin n) :
    distanceSq (fun k => translateVector a (z k)) i j = distanceSq z i j := by
  unfold distanceSq translateVector
  dsimp
  ring

theorem velocity_translate {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n)
    (a : ℝ × ℝ) (i : Fin n) :
    velocity γ (fun k => translateVector a (z k)) i = velocity γ z i := by
  ext <;> simp only [velocity, pairX, pairY, distanceSq_translate] <;>
    simp only [translateVector, add_sub_add_left_eq_sub]

def TranslatesAt {n : ℕ} (γ : Fin n → ℝ) (z : Configuration n) (v : ℝ × ℝ) : Prop :=
  ∀ i, velocity γ z i = v

def rigidTranslation {n : ℕ} (z : Configuration n) (v : ℝ × ℝ) (t : ℝ) : Configuration n :=
  fun i => translateVector (t*v.1, t*v.2) (z i)

theorem rigidTranslation_solves {n : ℕ} {γ : Fin n → ℝ} {z : Configuration n}
    (hz : CollisionFree z) {v : ℝ × ℝ} (h : TranslatesAt γ z v) (t : ℝ) :
    SolvesAt γ (rigidTranslation z v) t := by
  constructor
  · intro i j hij
    apply hz
    apply Prod.ext
    · simpa [rigidTranslation, translateVector] using congrArg Prod.fst hij
    · simpa [rigidTranslation, translateVector] using congrArg Prod.snd hij
  · intro i
    unfold rigidTranslation
    rw [velocity_translate, h i]
    constructor
    · convert ((hasDerivAt_id t).mul_const v.1).add_const (z i).1 using 1 <;> simp [translateVector]
    · convert ((hasDerivAt_id t).mul_const v.2).add_const (z i).2 using 1 <;> simp [translateVector]

theorem nonzero_translation_implies_zero_total {n : ℕ} {γ : Fin n → ℝ} {z : Configuration n}
    {v : ℝ × ℝ} (hv : v ≠ (0,0)) (h : TranslatesAt γ z v) : ∑ i, γ i = 0 := by
  have hx := linearImpulseX_flux γ z
  have hy := linearImpulseY_flux γ z
  change ∀ i, velocity γ z i = v at h
  simp only [h, ← sum_mul] at hx hy
  by_contra hsum
  apply hv
  exact Prod.ext (mul_eq_zero.mp hx |>.resolve_left hsum) (mul_eq_zero.mp hy |>.resolve_left hsum)

theorem kite_collisionFree {k l : ℝ} (hsep : k+l ≠ 0) : CollisionFree (kite k l) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> try rfl
  all_goals
    have hx := congrArg Prod.fst hij
    have hy := congrArg Prod.snd hij
    norm_num [kite] at hx
  all_goals norm_num [kite] at hy
  all_goals exact False.elim (hsep (by linarith))

theorem squareSolves (t : ℝ) :
    SolvesAt (fourCirculations 1) (rigidRotation (kite 1 1) (0,0) (3/2)) t := by
  apply rigidRotation_solves (kite_collisionFree (by norm_num))
  apply (kite_balance 1 1 1 0 (3/2)).mpr
  norm_num [kiteOmega]

theorem centeredEquilateralSolves (m t : ℝ) :
    SolvesAt (fourCirculations m)
      (rigidRotation (kite (-Real.sqrt 3) (Real.sqrt 3 / 3))
        (0, Real.sqrt 3 / 3) (3/4 * (m+1))) t := by
  let a : ℝ := Real.sqrt 3
  have ha : a^2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : 0 < a := Real.sqrt_pos.2 (by norm_num)
  have hk : 1+(-a)^2 = 4 := by nlinarith
  have hl : 1+(a/3)^2 = 4/3 := by nlinarith
  have hsep : -a+a/3 ≠ 0 := by linarith
  have hi : (1/(-a+a/3) : ℝ) = -a/2 := by
    field_simp
    nlinarith
  have hm : m/(-a+a/3) = -m*a/2 := calc
    _ = m * (1/(-a+a/3)) := by ring
    _ = _ := by rw [hi]; ring
  apply rigidRotation_solves (kite_collisionFree hsep)
  apply (kite_balance m (-a) (a/3) (a/3) (3/4*(m+1))).mpr
  rw [hm, hi]
  simp only [kiteOmega, hk, hl]
  exact ⟨by ring, by ring, by ring, by ring⟩

def kiteCirculation (k l : ℝ) : ℝ :=
  -k*(k+l)*(k^2-3)*(l^2+1)/(2*(1+k^2)*(k^2+2*k*l-1))

def kiteRotationCenterY (m k l : ℝ) : ℝ :=
  (m*l/(1+l^2)-k/(1+k^2))/kiteOmega m k l

theorem rotatingKiteCurveRotatesAt {k l : ℝ} (hF : kiteCurve k l = 0)
    (hsep : k+l ≠ 0) (hp : k^2+2*k*l-1 ≠ 0)
    (hw : kiteOmega (kiteCirculation k l) k l ≠ 0) :
    RotatesAt (fourCirculations (kiteCirculation k l)) (kite k l)
      (0, kiteRotationCenterY (kiteCirculation k l) k l)
      (kiteOmega (kiteCirculation k l) k l) := by
  let m := kiteCirculation k l
  let ω := kiteOmega m k l
  let b := m*l/(1+l^2)-k/(1+k^2)
  let c := kiteRotationCenterY m k l
  change RotatesAt (fourCirculations m) (kite k l) (0,c) ω
  have h1 : 1+k^2 ≠ 0 := by positivity
  have h2 : 1+l^2 ≠ 0 := by positivity
  have hc : ω*c = b := by
    change ω*(b/ω) = b
    have hω : ω ≠ 0 := hw
    field_simp [hω]
  have h3 : -2*k/(1+k^2) - m/(k+l) = -ω*k-b := by
    dsimp [ω,b,m,kiteCirculation,kiteOmega]
    field_simp [hsep,hp,h1,h2]
    ring_nf
    have hp' : -1 + k*l*2 + k^2 ≠ 0 := by
      intro h
      apply hp
      linarith
    field_simp [hp']
    ring
  have h4 : 2*l/(1+l^2)+1/(k+l) = ω*l-b := by
    dsimp [ω,b,kiteOmega]
    field_simp [hsep,h1,h2]
    unfold kiteCurve at hF
    linear_combination -hF
  exact (kite_balance m k l c ω).mpr ⟨rfl, hc, by linarith, by linarith⟩

theorem rotatingKiteCurveSolves {k l : ℝ} (hF : kiteCurve k l = 0)
    (hsep : k+l ≠ 0) (hp : k^2+2*k*l-1 ≠ 0)
    (hw : kiteOmega (kiteCirculation k l) k l ≠ 0) (t : ℝ) :
    SolvesAt (fourCirculations (kiteCirculation k l))
      (rigidRotation (kite k l) (0, kiteRotationCenterY (kiteCirculation k l) k l)
        (kiteOmega (kiteCirculation k l) k l)) t := by
  apply rigidRotation_solves (kite_collisionFree hsep)
  exact rotatingKiteCurveRotatesAt hF hsep hp hw

end

end KiteDynamics
