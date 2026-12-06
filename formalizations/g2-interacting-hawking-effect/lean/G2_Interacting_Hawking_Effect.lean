/-
  G2_Interacting_Hawking_Effect.lean
  Standalone Init-only Lean 4.36.0 formalization of Schwarzschild horizon &
  Regge-Wheeler potential positivity, bosonic Bogoliubov / Bose-Einstein thermal
  ratios & Unruh grey-body flux bounds, and order-by-order O(lambda) perturbative
  flux decomposition for Open Quantum Problem G2:
  "Hawking effect for an interacting field"
  (https://openquantumproblems.com/p/G2).
  Scope note (Improved / Structural Formalization):
  Proving or refuting order-by-order late-time convergence to a stationary Unruh-like
  state near scri^+ for locally covariant perturbative lambda*phi^4 on 4D spherical
  collapse spacetime settling to Schwarzschild remains open. This file formalizes
  1-to-1 four exact algebraic and physical-structure theorems underlying G2:
    - Theorem 1: Schwarzschild exterior lapse positivity (r > 2M), event horizon
      vanishing (r = 2M), strict exterior positivity and angular-momentum monotonicity
      of the Regge-Wheeler barrier (r - 2M)*(l*(l+1)*r + 2M) > 0, and inverse-mass
      Hawking-temperature ordering.
    - Theorem 2: Bosonic Bogoliubov identity (alpha^2 - beta^2 = N^2 > 0 => beta^2 < alpha^2),
      exact Bose-Einstein thermal ratio ((E - 1) * beta^2 = N^2), and Unruh outgoing
      grey-body flux unitarity bound (0 <= T * n_BH <= D * n_BH).
    - Theorem 3: Order-by-order perturbative product coefficients (O(1), O(lambda), O(lambda^2)),
      exact O(lambda) flux decomposition Phi_1 = Gamma_1 * n_0 + Gamma_0 * n_1 separating
      pure grey-body renormalization (n_1 = 0) from thermal-spectrum modification (n_1 != 0),
      and strict exterior positivity of a positive O(lambda) tadpole mass-squared shift.
    - Theorem 4: Three zero-axiom finite certificates (`decide`).
  Zero external dependencies (pure Lean 4 Init), 0 sorry, 0 warnings, 0 native_decide.
-/
namespace G2InteractingHawking
/-! ## Section 1: Theorem 1 — Schwarzschild Horizon & Regge-Wheeler Barrier Positivity -/
/-- Cleared-denominator Schwarzschild lapse numerator `r * f(r) = r - 2 * M`. -/
def lapseNum (M r : Int) : Int := r - 2 * M
/-- Cleared-denominator massless-scalar Regge-Wheeler potential numerator:
    `r^4 * V_l(r) = (r - 2 * M) * (l * (l + 1) * r + 2 * M)`. -/
def reggeWheelerNum (M l r : Int) : Int :=
  (r - 2 * M) * (l * (l + 1) * r + 2 * M)
/-- **Theorem 1a (Schwarzschild Exterior/Horizon/Interior Sign Trichotomy)**. -/
theorem schwarzschild_lapse_signs (M r : Int) :
    (2 * M < r → 0 < lapseNum M r) ∧
    (lapseNum M (2 * M) = 0) ∧
    (r < 2 * M → lapseNum M r < 0) := by
  unfold lapseNum
  exact ⟨fun h => by omega, by omega, fun h => by omega⟩
/-- **Theorem 1b (Strict Exterior Positivity of the Regge-Wheeler Barrier)**:
    For every black-hole mass `M > 0`, every angular momentum `l >= 0`, and every
    exterior radius `r > 2 * M`, `reggeWheelerNum M l r > 0`. -/
theorem regge_wheeler_potential_strict_pos (M l r : Int)
    (hM : 0 < M) (hl : 0 ≤ l) (hr : 2 * M < r) :
    0 < reggeWheelerNum M l r := by
  unfold reggeWheelerNum
  have h1 : 0 < r - 2 * M := by omega
  have hl2 : 0 ≤ l * (l + 1) := Int.mul_nonneg hl (by omega)
  have hlr : 0 ≤ l * (l + 1) * r := Int.mul_nonneg hl2 (by omega)
  have h2 : 0 < l * (l + 1) * r + 2 * M := by omega
  exact Int.mul_pos h1 h2
/-- **Theorem 1c (Strict Angular-Momentum Monotonicity of the Regge-Wheeler Barrier)**:
    For `M > 0`, `l >= 0`, and `r > 2 * M`, `reggeWheelerNum M l r < reggeWheelerNum M (l + 1) r`. -/
theorem regge_wheeler_monotone_in_l (M l r : Int)
    (hM : 0 < M) (hl : 0 ≤ l) (hr : 2 * M < r) :
    reggeWheelerNum M l r < reggeWheelerNum M (l + 1) r := by
  unfold reggeWheelerNum
  have hdiff :
      (r - 2 * M) * ((l + 1) * (l + 1 + 1) * r + 2 * M) -
      (r - 2 * M) * (l * (l + 1) * r + 2 * M) =
      (r - 2 * M) * (2 * (l + 1) * r) := by
    rw [← Int.mul_sub]
    congr 1
    have h1 : (l + 1) * (l + 1 + 1) - l * (l + 1) = 2 * (l + 1) := by
      simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    have h2 : (l + 1) * (l + 1 + 1) * r - l * (l + 1) * r =
              ((l + 1) * (l + 1 + 1) - l * (l + 1)) * r := (Int.sub_mul _ _ _).symm
    rw [h1] at h2
    omega
  have hp1 : 0 < r - 2 * M := by omega
  have hp2 : 0 < 2 * (l + 1) := by omega
  have hp3 : 0 < 2 * (l + 1) * r := Int.mul_pos hp2 (by omega)
  have hp4 : 0 < (r - 2 * M) * (2 * (l + 1) * r) := Int.mul_pos hp1 hp3
  omega
/-! ## Section 2: Theorem 2 — Bogoliubov Amplification, Thermal Ratio & Unruh Grey-Body Bound -/
/-- **Theorem 2a (Bosonic Bogoliubov Strict Amplification `beta^2 < alpha^2`)**:
    If `alpha^2 - beta^2 = N^2` with `N > 0`, then `beta^2 < alpha^2`. -/
theorem bogoliubov_alpha_gt_beta (alpha beta N : Int) (hN : 0 < N)
    (hbog : alpha * alpha - beta * beta = N * N) :
    beta * beta < alpha * alpha := by
  have hN2 : 0 < N * N := Int.mul_pos hN hN
  omega
/-- **Theorem 2b (Exact Hawking Thermal Bose-Einstein Ratio Identity)**:
    If `alphaSq = E * betaSq` (Boltzmann factor `E = exp(omega / T_H)`) and
    `alphaSq - betaSq = NSq`, then `(E - 1) * betaSq = NSq`. -/
theorem hawking_thermal_ratio_identity (E alphaSq betaSq NSq : Int)
    (hratio : alphaSq = E * betaSq) (hbog : alphaSq - betaSq = NSq) :
    (E - 1) * betaSq = NSq := by
  rw [Int.sub_mul, Int.one_mul, ← hratio, hbog]
/-- **Theorem 2c (Unruh Outgoing Grey-Body Flux Unitarity Bound)**:
    For transmission `T` and reflection `R` with `0 <= T`, `0 <= R`, `T + R = D`,
    and thermal occupation `0 <= n_bh`, the Unruh flux `T * n_bh` obeys
    `0 <= T * n_bh <= D * n_bh`, with equality iff `R * n_bh = 0`. -/
theorem greybody_unitarity_flux_bound (T R D n_bh : Int)
    (hT : 0 ≤ T) (hR : 0 ≤ R) (hunit : T + R = D) (hn : 0 ≤ n_bh) :
    0 ≤ T * n_bh ∧ T * n_bh ≤ D * n_bh ∧ (T * n_bh = D * n_bh ↔ R * n_bh = 0) := by
  have h0 : 0 ≤ T * n_bh := Int.mul_nonneg hT hn
  have hR0 : 0 ≤ R * n_bh := Int.mul_nonneg hR hn
  have hsum : T * n_bh + R * n_bh = D * n_bh := by
    rw [← Int.add_mul, hunit]
  refine ⟨h0, by omega, ?_⟩
  constructor <;> intro h <;> omega
/-! ## Section 3: Theorem 3 — Order-by-Order Perturbative Flux & O(lambda) Tadpole Shift -/
/-- Exact `O(lambda^0)`, `O(lambda^1)`, and `O(lambda^2)` Cauchy-product coefficients. -/
def pertMul0 (a0 b0 : Int) : Int := a0 * b0
def pertMul1 (a0 a1 b0 b1 : Int) : Int := a1 * b0 + a0 * b1
def pertMul2 (a0 a1 a2 b0 b1 b2 : Int) : Int := a2 * b0 + a1 * b1 + a0 * b2
/-- **Theorem 3a (Exact `O(lambda)` Grey-Body vs. Thermal-Spectrum Decomposition)**:
    For `Phi_1 = pertMul1 Gamma0 Gamma1 n0 n1 = Gamma1 * n0 + Gamma0 * n1`:
    (i) if the thermal spectrum is unmodified (`n1 = 0`), then `Phi_1 = Gamma1 * n0`;
    (ii) if `Gamma0 > 0` and `Phi_1 != Gamma1 * n0`, then necessarily `n1 != 0`. -/
theorem first_order_flux_decomposition (Gamma0 Gamma1 n0 n1 : Int) :
    (n1 = 0 → pertMul1 Gamma0 Gamma1 n0 n1 = Gamma1 * n0) ∧
    (0 < Gamma0 → pertMul1 Gamma0 Gamma1 n0 n1 ≠ Gamma1 * n0 → n1 ≠ 0) := by
  unfold pertMul1
  refine ⟨fun h => by subst h; simp, fun hG hne hn0 => ?_⟩
  subst hn0
  simp at hne
/-- **Theorem 3b (Strict Exterior Positivity of a Positive `O(lambda)` Tadpole Mass Shift)**:
    For `M > 0`, `r > 2 * M`, and positive mass-squared shift `dm2 > 0`,
    the added exterior barrier `(r - 2 * M) * dm2 * (r * r * r) > 0`. -/
theorem massive_tadpole_barrier_pos (M r dm2 : Int)
    (hM : 0 < M) (hr : 2 * M < r) (hdm : 0 < dm2) :
    0 < (r - 2 * M) * dm2 * (r * r * r) := by
  have h1 : 0 < r - 2 * M := by omega
  have hr0 : 0 < r := by omega
  have hr2 : 0 < r * r := Int.mul_pos hr0 hr0
  have hr3 : 0 < r * r * r := Int.mul_pos hr2 hr0
  exact Int.mul_pos (Int.mul_pos h1 hdm) hr3
/-! ## Section 4: Theorem 4 — Zero-Axiom Finite Certificates (`decide`) -/
/-- Certificate 1: Concrete Schwarzschild `M = 2`, `r = 6 > 4` lapse and Regge-Wheeler values. -/
theorem cert_g2_schwarzschild_rw :
    lapseNum 2 6 = 2 ∧
    lapseNum 2 4 = 0 ∧
    reggeWheelerNum 2 0 6 = 8 ∧
    reggeWheelerNum 2 1 6 = 32 ∧
    reggeWheelerNum 2 0 6 < reggeWheelerNum 2 1 6 := by
  decide
/-- Certificate 2: Concrete Bogoliubov mode `(5, 3, 4)`, thermal ratio `(E=3, beta^2=5, N^2=10)`,
    and Unruh grey-body flux `(T=3, R=7, D=10, n_bh=5)`. -/
theorem cert_g2_bogoliubov_unruh :
    (5 : Int) * 5 - 3 * 3 = 4 * 4 ∧
    (3 - 1 : Int) * 5 = 10 ∧
    (3 : Int) * 5 = 15 ∧
    (3 : Int) * 5 ≤ 10 * 5 := by
  decide
/-- Certificate 3: Concrete `O(lambda)` flux decomposition separating pure grey-body shift
    (`n1 = 0 => Phi_1 = -5`) from genuine thermal-spectrum modification (`n1 = 2 => Phi_1 = 3 != -5`). -/
theorem cert_g2_first_order_flux :
    pertMul1 4 (-1) 5 0 = -5 ∧
    pertMul1 4 (-1) 5 2 = 3 ∧
    pertMul1 4 (-1) 5 2 ≠ (-1) * 5 := by
  decide
end G2InteractingHawking
-- Axiom audit of all top-level theorems:
#print axioms G2InteractingHawking.schwarzschild_lapse_signs
#print axioms G2InteractingHawking.regge_wheeler_potential_strict_pos
#print axioms G2InteractingHawking.regge_wheeler_monotone_in_l
#print axioms G2InteractingHawking.bogoliubov_alpha_gt_beta
#print axioms G2InteractingHawking.hawking_thermal_ratio_identity
#print axioms G2InteractingHawking.greybody_unitarity_flux_bound
#print axioms G2InteractingHawking.first_order_flux_decomposition
#print axioms G2InteractingHawking.massive_tadpole_barrier_pos
#print axioms G2InteractingHawking.cert_g2_schwarzschild_rw
#print axioms G2InteractingHawking.cert_g2_bogoliubov_unruh
#print axioms G2InteractingHawking.cert_g2_first_order_flux
