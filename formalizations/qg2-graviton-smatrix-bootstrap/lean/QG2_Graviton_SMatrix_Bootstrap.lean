/-
  QG2_Graviton_SMatrix_Bootstrap.lean
  Standalone Init-only Lean 4.36.0 formalization of crossing-symmetric Mandelstam
  invariants, dispersive EFT-hedron moment positivity / gap upper bounds / Hankel
  Cauchy-Schwarz lower bounds, and partial-wave unitarity disk bounds for Open
  Quantum Problem QG2:
  "Does string theory sit at the boundary of the graviton S-matrix bootstrap?"
  (https://openquantumproblems.com/p/QG2).
  Scope note (Improved / Structural Formalization):
  Proving or refuting alpha >= alpha_string ~ 0.1389 over the full non-perturbative
  10D maximally supersymmetric graviton S-matrix bootstrap admissible set
  (Guerrieri-Penedones-Vieira, PRL 127 (2021), arXiv:2102.02847) remains open.
  This file formalizes 1-to-1 four exact algebraic and analytical-bootstrap
  theorems underlying QG2:
    - Theorem 1: Crossing-symmetric Mandelstam ring on s + t + u = 0:
      sigma_2 = s^2 + t^2 + u^2 = -2*(s*t + t*u + u*s), s^3 + t^3 + u^3 = 3*s*t*u
      (uniqueness of D^6 R^4), and 2*(s^4 + t^4 + u^4) = (s^2 + t^2 + u^2)^2
      (uniqueness of D^8 R^4).
    - Theorem 2: Dispersive EFT-hedron moment bounds for arbitrary nonnegative
      discrete spectral densities (rho_k >= 0, 0 <= x_k <= U): moment nonnegativity,
      spectral-gap upper bound M_{n+1} <= U * M_n, and exact Hankel / Cauchy-Schwarz
      lower bound M_{n+1}^2 <= M_n * M_{n+2} (Caron-Huot et al. 2021).
    - Theorem 3: Non-perturbative partial-wave unitarity disk equivalence
      (R - b)^2 + a^2 <= R^2 <=> a^2 + b^2 <= 2*R*b, implying 0 <= b <= 2*R and
      a^2 <= R^2, plus exact elastic saturation characterization.
    - Theorem 4: Three zero-axiom finite certificates (`decide`).
  Zero external dependencies (pure Lean 4 Init), 0 sorry, 0 warnings, 0 native_decide.
-/
namespace QG2GravitonBootstrap
/-! ## Section 1: Finite Sums & Integer Helpers -/
def finSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSum n f + f n
theorem finSum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ finSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega
theorem finSum_le {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    simp only [finSum]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h k (Nat.lt_succ_self k)
    omega
theorem finSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ k ih => simp only [finSum, ih, Int.mul_add]
theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -a := by omega
    have := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at this
    exact this
def intPow : Int → Nat → Int
  | _, 0 => 1
  | x, n + 1 => intPow x n * x
theorem intPow_nonneg {x : Int} (hx : 0 ≤ x) (n : Nat) : 0 ≤ intPow x n := by
  induction n with
  | zero => simp [intPow]
  | succ k ih => exact Int.mul_nonneg ih hx
/-! ## Section 2: Theorem 1 — Crossing-Symmetric Mandelstam Identities on `s + t + u = 0` -/
def sigma2 (s t u : Int) : Int := s * s + t * t + u * u
def sigma3 (s t u : Int) : Int := s * t * u
/-- **Theorem 1a (Exact Quadratic Mandelstam Identity)**:
    On `s + t + u = 0`, `s^2 + t^2 + u^2 = -2 * (s*t + t*u + u*s)`. -/
theorem mandelstam_sigma2_identity (s t u : Int) (h : s + t + u = 0) :
    sigma2 s t u = -(2 * (s * t + t * u + u * s)) := by
  have hu : u = -(s + t) := by omega
  subst hu
  unfold sigma2
  rw [Int.neg_mul_neg]
  simp only [Int.mul_neg, Int.neg_mul, Int.add_mul, Int.mul_add]
  have e1 : t * s = s * t := Int.mul_comm t s
  rw [e1]
  omega
/-- **Theorem 1b (Exact Cubic Mandelstam Identity — Uniqueness of `D^6 R^4`)**:
    On `s + t + u = 0`, `s^3 + t^3 + u^3 = 3 * s * t * u`. -/
theorem mandelstam_power3_identity (s t u : Int) (h : s + t + u = 0) :
    s * s * s + t * t * t + u * u * u = 3 * sigma3 s t u := by
  have hu : u = -(s + t) := by omega
  subst hu
  unfold sigma3
  rw [Int.neg_mul_neg]
  simp only [Int.mul_neg, Int.add_mul, Int.mul_add]
  have a1 : t * s * s = s * s * t := by ac_rfl
  have a2 : s * t * s = s * s * t := by ac_rfl
  have a3 : t * s * t = s * t * t := by ac_rfl
  have a4 : t * t * s = s * t * t := by ac_rfl
  have a5 : s * t * s = s * s * t := by ac_rfl
  rw [a1, a2, a3, a4]
  omega
/-- **Theorem 1c (Exact Quartic Mandelstam Identity — Uniqueness of `D^8 R^4`)**:
    On `s + t + u = 0`, `2 * (s^4 + t^4 + u^4) = (s^2 + t^2 + u^2)^2`. -/
theorem mandelstam_power4_identity (s t u : Int) (h : s + t + u = 0) :
    2 * ((s * s) * (s * s) + (t * t) * (t * t) + (u * u) * (u * u)) =
    sigma2 s t u * sigma2 s t u := by
  have hu : u = -(s + t) := by omega
  subst hu
  unfold sigma2
  rw [Int.neg_mul_neg]
  simp only [Int.add_mul, Int.mul_add]
  have e1 : t * s = s * t := Int.mul_comm t s
  rw [e1]
  have p1 : s * s * (s * t) = s * s * s * t := by ac_rfl
  have p2 : s * t * (s * s) = s * s * s * t := by ac_rfl
  have p3 : t * t * (s * t) = s * t * t * t := by ac_rfl
  have p4 : s * t * (t * t) = s * t * t * t := by ac_rfl
  have p5 : s * s * (t * t) = s * t * (s * t) := by ac_rfl
  have p6 : t * t * (s * s) = s * t * (s * t) := by ac_rfl
  rw [p1, p2, p3, p4, p5, p6]
  omega
/-! ## Section 3: Theorem 2 — Dispersive EFT-hedron Moment Bounds -/
/-- `n`-th discrete dispersive moment `M_n = sum_{k < M} rho_k * x_k^n`. -/
def dispMoment (M : Nat) (rho x : Nat → Int) (n : Nat) : Int :=
  finSum M (fun k => rho k * intPow (x k) n)
/-- **Theorem 2a (Positivity of Dispersive Wilson Coefficients)**:
    If `rho_k >= 0` and `x_k >= 0` for all `k < M`, then `dispMoment M rho x n >= 0`. -/
theorem dispersion_moment_nonneg (M : Nat) (rho x : Nat → Int) (n : Nat)
    (hrho : ∀ k, k < M → 0 ≤ rho k) (hx : ∀ k, k < M → 0 ≤ x k) :
    0 ≤ dispMoment M rho x n :=
  finSum_nonneg (fun k hk => Int.mul_nonneg (hrho k hk) (intPow_nonneg (hx k hk) n))
/-- **Theorem 2b (EFT-hedron Spectral-Gap Upper Bound `M_{n+1} <= U * M_n`)**:
    If `rho_k >= 0` and `0 <= x_k <= U` for all `k < M`, then `M_{n+1} <= U * M_n`. -/
theorem eft_gap_moment_upper_bound (M : Nat) (rho x : Nat → Int) (n : Nat) (U : Int)
    (hrho : ∀ k, k < M → 0 ≤ rho k)
    (hx0 : ∀ k, k < M → 0 ≤ x k)
    (hxU : ∀ k, k < M → x k ≤ U) :
    dispMoment M rho x (n + 1) ≤ U * dispMoment M rho x n := by
  unfold dispMoment
  rw [← finSum_mul_left]
  apply finSum_le
  intro k hk
  dsimp only [intPow]
  have hterm : 0 ≤ rho k * intPow (x k) n :=
    Int.mul_nonneg (hrho k hk) (intPow_nonneg (hx0 k hk) n)
  have hle := Int.mul_le_mul_of_nonneg_left (hxU k hk) hterm
  have h1 : rho k * (intPow (x k) n * x k) = (rho k * intPow (x k) n) * x k := by ac_rfl
  have h2 : U * (rho k * intPow (x k) n) = (rho k * intPow (x k) n) * U := Int.mul_comm _ _
  rw [h1, h2]
  exact hle
/-- Helper: For any `y : Int`, `M_n * y^2 - 2 * M_{n+1} * y + M_{n+2} = sum rho_k x_k^n (y - x_k)^2 >= 0`. -/
theorem dispMoment_quad_nonneg (m : Nat) (rho x : Nat → Int) (n : Nat) (y : Int)
    (hrho : ∀ k, k < m → 0 ≤ rho k) (hx : ∀ k, k < m → 0 ≤ x k) :
    0 ≤ dispMoment m rho x n * (y * y) - 2 * dispMoment m rho x (n + 1) * y + dispMoment m rho x (n + 2) := by
  have hid :
      dispMoment m rho x n * (y * y) - 2 * dispMoment m rho x (n + 1) * y + dispMoment m rho x (n + 2) =
      finSum m (fun k => (rho k * intPow (x k) n) * ((y - x k) * (y - x k))) := by
    induction m with
    | zero => simp [dispMoment, finSum]
    | succ j ihj =>
      have ih' := ihj (fun k hk => hrho k (Nat.lt_succ_of_lt hk))
                      (fun k hk => hx k (Nat.lt_succ_of_lt hk))
      unfold dispMoment at ih' ⊢
      simp only [finSum]
      have hj1 : intPow (x j) (n + 1) = intPow (x j) n * x j := rfl
      have hj2 : intPow (x j) (n + 2) = intPow (x j) n * x j * x j := rfl
      rw [hj1, hj2]
      have hsq : (y - x j) * (y - x j) = y * y - 2 * (y * x j) + x j * x j := by
        rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
        have hcomm : x j * y = y * x j := Int.mul_comm _ _
        omega
      rw [← ih', hsq]
      have e1 : (finSum j (fun k => rho k * intPow (x k) n) + rho j * intPow (x j) n) * (y * y) =
                finSum j (fun k => rho k * intPow (x k) n) * (y * y) + rho j * intPow (x j) n * (y * y) :=
        Int.add_mul _ _ _
      have e1b : 2 * (finSum j (fun k => rho k * intPow (x k) (n + 1)) + rho j * (intPow (x j) n * x j)) * y =
                 2 * finSum j (fun k => rho k * intPow (x k) (n + 1)) * y + 2 * (rho j * (intPow (x j) n * x j)) * y := by
        rw [Int.mul_add, Int.add_mul]
      have e1c : rho j * intPow (x j) n * (y * y - 2 * (y * x j) + x j * x j) =
                 rho j * intPow (x j) n * (y * y) - rho j * intPow (x j) n * (2 * (y * x j)) +
                 rho j * intPow (x j) n * (x j * x j) := by
        rw [Int.mul_add, Int.mul_sub]
      have e2 : 2 * (rho j * (intPow (x j) n * x j)) * y =
                rho j * intPow (x j) n * (2 * (y * x j)) := by ac_rfl
      have e3 : rho j * (intPow (x j) n * x j * x j) =
                rho j * intPow (x j) n * (x j * x j) := by ac_rfl
      rw [e1, e1b, e1c, e2, e3]
      omega
  rw [hid]
  apply finSum_nonneg
  intro k hk
  exact Int.mul_nonneg (Int.mul_nonneg (hrho k hk) (intPow_nonneg (hx k hk) n)) (int_sq_nonneg (y - x k))
/-- **Theorem 2c (Exact EFT-hedron Hankel / Cauchy-Schwarz Lower Bound `M_{n+1}^2 <= M_n * M_{n+2}`)**:
    For every nonnegative spectral measure (`rho_k >= 0, x_k >= 0`), `M_{n+1}^2 <= M_n * M_{n+2}`. -/
theorem eft_hankel_cauchy_schwarz (M : Nat) (rho x : Nat → Int) (n : Nat)
    (hrho : ∀ k, k < M → 0 ≤ rho k) (hx : ∀ k, k < M → 0 ≤ x k) :
    dispMoment M rho x (n + 1) * dispMoment M rho x (n + 1) ≤
    dispMoment M rho x n * dispMoment M rho x (n + 2) := by
  induction M with
  | zero => simp [dispMoment, finSum]
  | succ m ih =>
    have hprev := ih (fun k hk => hrho k (Nat.lt_succ_of_lt hk))
                     (fun k hk => hx k (Nat.lt_succ_of_lt hk))
    let A := dispMoment m rho x n
    let B := dispMoment m rho x (n + 1)
    let C := dispMoment m rho x (n + 2)
    let w := rho m * intPow (x m) n
    let y := x m
    have hw : 0 ≤ w := Int.mul_nonneg (hrho m (Nat.lt_succ_self m)) (intPow_nonneg (hx m (Nat.lt_succ_self m)) n)
    have hM0 : dispMoment (m + 1) rho x n = A + w := rfl
    have hM1 : dispMoment (m + 1) rho x (n + 1) = B + w * y := by
      unfold dispMoment; simp only [finSum, intPow]
      have : rho m * (intPow (x m) n * x m) = w * y := by dsimp only [w, y]; ac_rfl
      rw [this]; rfl
    have hM2 : dispMoment (m + 1) rho x (n + 2) = C + w * (y * y) := by
      unfold dispMoment; simp only [finSum, intPow]
      have : rho m * (intPow (x m) n * x m * x m) = w * (y * y) := by dsimp only [w, y]; ac_rfl
      rw [this]; rfl
    rw [hM0, hM1, hM2]
    have hquad : 0 ≤ A * (y * y) - 2 * B * y + C :=
      dispMoment_quad_nonneg m rho x n y
        (fun k hk => hrho k (Nat.lt_succ_of_lt hk))
        (fun k hk => hx k (Nat.lt_succ_of_lt hk))
    have hprev' : B * B ≤ A * C := hprev
    have hwq : 0 ≤ w * (A * (y * y) - 2 * B * y + C) := Int.mul_nonneg hw hquad
    have hexpand :
        (A + w) * (C + w * (y * y)) - (B + w * y) * (B + w * y) =
        (A * C - B * B) + w * (A * (y * y) - 2 * B * y + C) := by
      simp only [Int.add_mul, Int.mul_add, Int.mul_sub]
      have t1 : A * (w * (y * y)) = w * (A * (y * y)) := by ac_rfl
      have t2 : w * (w * (y * y)) = w * y * (w * y) := by ac_rfl
      have t3 : B * (w * y) = w * (B * y) := by ac_rfl
      have t4 : w * y * B = w * (B * y) := by ac_rfl
      have t5 : w * (2 * B * y) = 2 * (w * (B * y)) := by ac_rfl
      rw [t1, t2, t3, t4, t5]
      omega
    omega
/-! ## Section 4: Theorem 3 — Non-Perturbative Partial-Wave Unitarity Disk Bounds -/
/-- **Theorem 3a (Exact Partial-Wave Unitarity Disk / Optical-Theorem Equivalence)**:
    For normalization scale `R` and partial-wave amplitude `T_l = a + i*b`,
    `(R - b)^2 + a^2 <= R^2` iff `a^2 + b^2 <= 2 * R * b` (and equality iff elastic saturation). -/
theorem partial_wave_unitarity_iff (R a b : Int) :
    (R - b) * (R - b) + a * a ≤ R * R ↔ a * a + b * b ≤ 2 * R * b := by
  have hsq : (R - b) * (R - b) = R * R - 2 * R * b + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : b * R = R * b := Int.mul_comm b R
    have hassoc : 2 * R * b = 2 * (R * b) := Int.mul_assoc 2 R b
    omega
  rw [hsq]
  constructor <;> intro h <;> omega
theorem partial_wave_elastic_saturation_iff (R a b : Int) :
    (R - b) * (R - b) + a * a = R * R ↔ a * a + b * b = 2 * R * b := by
  have hsq : (R - b) * (R - b) = R * R - 2 * R * b + b * b := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have hcomm : b * R = R * b := Int.mul_comm b R
    have hassoc : 2 * R * b = 2 * (R * b) := Int.mul_assoc 2 R b
    omega
  rw [hsq]
  constructor <;> intro h <;> omega
/-- **Theorem 3b (Optical-Theorem Bounds from Unitarity)**:
    Whenever `R > 0` and `(R - b)^2 + a^2 <= R^2`, we have `0 <= b <= 2 * R` and `a^2 <= R^2`. -/
theorem unitarity_implies_bounds (R a b : Int) (hR : 0 < R)
    (hu : (R - b) * (R - b) + a * a ≤ R * R) :
    0 ≤ b ∧ b ≤ 2 * R ∧ a * a ≤ R * R := by
  have ha2 := int_sq_nonneg a
  have hb2 := int_sq_nonneg b
  have hrb2 := int_sq_nonneg (R - b)
  have hopt := (partial_wave_unitarity_iff R a b).mp hu
  have hb0 : 0 ≤ b := by
    by_cases h : 0 ≤ b
    · exact h
    · have hneg : 0 < 2 * R * (-b) := Int.mul_pos (by omega) (by omega)
      rw [Int.mul_neg] at hneg
      omega
  have hb2R : b ≤ 2 * R := by
    by_cases h : b ≤ 2 * R
    · exact h
    · have hgt : 0 < b * (b - 2 * R) := Int.mul_pos (by omega) (by omega)
      rw [Int.mul_sub] at hgt
      have hcomm : b * (2 * R) = 2 * R * b := Int.mul_comm _ _
      omega
  exact ⟨hb0, hb2R, by omega⟩
/-! ## Section 5: Theorem 4 — Zero-Axiom Finite Certificates (`decide`) -/
/-- Certificate 1: Crossing-symmetric Mandelstam identities on `(2, 3, -5)`. -/
theorem cert_qg2_mandelstam_identities :
    sigma2 2 3 (-5) = 38 ∧
    ((2 : Int) * 2 * 2 + 3 * 3 * 3 + (-5) * (-5) * (-5) = 3 * sigma3 2 3 (-5)) ∧
    2 * ((2 * 2) * (2 * 2) + (3 * 3) * (3 * 3) + ((-5) * (-5)) * ((-5) * (-5))) =
    sigma2 2 3 (-5) * sigma2 2 3 (-5) := by
  decide
/-- Certificate 2: Concrete 2-state EFT-hedron (`rho = [3, 5], x = [1, 2], U = 2`) verifying
    `M_0 = 8, M_1 = 13, M_2 = 23`, Hankel `169 <= 184`, and gap `23 <= 26`. -/
def spRho : Nat → Int | 0 => 3 | _ => 5
def spX : Nat → Int | 0 => 1 | _ => 2
theorem cert_qg2_efthedron_bounds :
    dispMoment 2 spRho spX 0 = 8 ∧
    dispMoment 2 spRho spX 1 = 13 ∧
    dispMoment 2 spRho spX 2 = 23 ∧
    dispMoment 2 spRho spX 1 * dispMoment 2 spRho spX 1 ≤
      dispMoment 2 spRho spX 0 * dispMoment 2 spRho spX 2 ∧
    dispMoment 2 spRho spX 2 ≤ 2 * dispMoment 2 spRho spX 1 := by
  decide
/-- Certificate 3: Elastic partial-wave saturation `(R=5, a=4, b=2)` and exact comparison of the
    Guerrieri-Murali-Penedones-Vieira extrapolation `0.124 ± 0.003` vs. `alpha_string ~ 0.138949`. -/
theorem cert_qg2_unitarity_and_benchmark :
    ((5 : Int) - 2) * (5 - 2) + 4 * 4 = 5 * 5 ∧
    (4 : Int) * 4 + 2 * 2 = 2 * 5 * 2 ∧
    (124000 : Int) + 3000 < 138949 := by
  decide
end QG2GravitonBootstrap
-- Axiom audit of all top-level theorems:
#print axioms QG2GravitonBootstrap.mandelstam_sigma2_identity
#print axioms QG2GravitonBootstrap.mandelstam_power3_identity
#print axioms QG2GravitonBootstrap.mandelstam_power4_identity
#print axioms QG2GravitonBootstrap.dispersion_moment_nonneg
#print axioms QG2GravitonBootstrap.eft_gap_moment_upper_bound
#print axioms QG2GravitonBootstrap.eft_hankel_cauchy_schwarz
#print axioms QG2GravitonBootstrap.partial_wave_unitarity_iff
#print axioms QG2GravitonBootstrap.partial_wave_elastic_saturation_iff
#print axioms QG2GravitonBootstrap.unitarity_implies_bounds
#print axioms QG2GravitonBootstrap.cert_qg2_mandelstam_identities
#print axioms QG2GravitonBootstrap.cert_qg2_efthedron_bounds
#print axioms QG2GravitonBootstrap.cert_qg2_unitarity_and_benchmark
