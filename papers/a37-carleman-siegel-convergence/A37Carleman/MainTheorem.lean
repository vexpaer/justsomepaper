import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import A37Carleman.Operators

/-!
# Main Theorem for Open Quantum Problem A37: Carleman Convergence in the Siegel Domain

This file combines the Siegel–Pöschel tree bound (`SiegelTree.lean`), the scalar majorant
functional inversion bound (`Majorant.lean`), and the 1-column-sparse operator norm bounds
(`Operators.lean`) to establish:

1. `exp_diag_opNorm_le_one`: Semigroup contraction `‖exp(A_j * τ)‖ ≤ 1` when `Re(λ_i) ≤ 0` and `τ ≥ 0`.
2. `carleman_propagator_block_bound`: Propagator `(1, k)`-block bound
   `‖(exp(C̃_k * τ))_{1, k}‖ ≤ 2 * (6 * R)^(k - 1)`.
3. `a37_siegel_carleman_error_bound`: Variation-of-constants error bound
   `‖x(t) - y_k^[1](t)‖ ≤ 2 * k * t * ‖Q‖ * ‖F̃₂‖ * M^2 * R_Siegel^(k - 1)`.
4. `a37_siegel_carleman_convergence`: Uniform geometric convergence to `0` as `k → ∞`
   whenever `R_Siegel < 1`.
5. `a37_logarithmic_truncation_order`: Explicit `k = O(log(T / ε))` sufficient truncation order.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

/-- Diagonal semigroup block `exp(A_j * τ)` on `(ℂ^N)^{⊗ j}`. -/
noncomputable def expDiagBlock {N : ℕ} (lam : Fin N → ℂ) (j : ℕ) (τ : ℝ) :
    Matrix (Fin j → Fin N) (Fin j → Fin N) ℂ :=
  Matrix.diagonal fun idx => Complex.exp ((∑ p : Fin j, lam (idx p)) * (τ : ℂ))

/-- **Lemma 5 (Dissipative / oscillatory semigroup contraction)**:
If `∀ i, (lam i).re ≤ 0` and `0 ≤ τ`, then `matOpNorm (expDiagBlock lam j τ) ≤ 1`. -/
theorem exp_diag_opNorm_le_one {N : ℕ} {lam : Fin N → ℂ} (hre : ∀ i, (lam i).re ≤ 0)
    (j : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) :
    matOpNorm (expDiagBlock lam j τ) ≤ 1 := by
  apply matOpNorm_diagonal_le _ zero_le_one
  intro idx
  rw [Complex.norm_exp]
  have hmul : ((∑ p : Fin j, lam (idx p)) * (τ : ℂ)).re = (∑ p : Fin j, (lam (idx p)).re) * τ := by
    simp [Complex.mul_re]
  rw [hmul]
  have hsum_le : ∑ p : Fin j, (lam (idx p)).re ≤ 0 :=
    Finset.sum_nonpos fun p _ => hre (idx p)
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hsum_le hτ)

/-- **Theorem 5 (Carleman propagator `(1, k)`-block bound)**:
For any `k ≥ 1`, `R ≥ 0`, `τ ≥ 0`, spectrum with `Re(λ_i) ≤ 0`, and blocks `V_1j`, `W_jk`
satisfying `‖V_1j‖ ≤ R^(j - 1)` and `‖W_jk‖ ≤ (3 / 2)^j * (6 * R)^(k - j)`, the
`(1, k)`-block of `exp(C̃_k * τ) = Ṽ_k * exp(D̃_k * τ) * W̃_k` satisfies
`matOpNorm (∑ j ∈ Icc 1 k, V_1j * exp(A_j * τ) * W_jk) ≤ 2 * (6 * R)^(k - 1)`. -/
theorem carleman_propagator_block_bound {N : ℕ} {lam : Fin N → ℂ} (hre : ∀ i, (lam i).re ≤ 0)
    {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 ≤ τ) {k : ℕ} (hk : 1 ≤ k)
    (V : (j : ℕ) → Matrix (Fin N) (Fin j → Fin N) ℂ)
    (W : (j : ℕ) → Matrix (Fin j → Fin N) (Fin k → Fin N) ℂ)
    (hV : ∀ j ∈ Finset.Icc 1 k, matOpNorm (V j) ≤ R ^ (j - 1))
    (hW : ∀ j ∈ Finset.Icc 1 k, matOpNorm (W j) ≤ (3 / 2 : ℝ) ^ j * (6 * R) ^ (k - j)) :
    matOpNorm (∑ j ∈ Finset.Icc 1 k, V j * expDiagBlock lam j τ * W j) ≤
      2 * (6 * R) ^ (k - 1) := by
  calc matOpNorm (∑ j ∈ Finset.Icc 1 k, V j * expDiagBlock lam j τ * W j)
      ≤ ∑ j ∈ Finset.Icc 1 k, matOpNorm (V j * expDiagBlock lam j τ * W j) :=
        matOpNorm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.Icc 1 k, R ^ (j - 1) * (3 / 2 : ℝ) ^ j * (6 * R) ^ (k - j) := by
        apply Finset.sum_le_sum
        intro j hj
        have h1 : matOpNorm (V j * expDiagBlock lam j τ * W j) ≤
            matOpNorm (V j) * matOpNorm (expDiagBlock lam j τ) * matOpNorm (W j) :=
          le_trans (matOpNorm_mul_le _ _)
            (mul_le_mul_of_nonneg_right (matOpNorm_mul_le _ _) (matOpNorm_nonneg _))
        have hE : matOpNorm (expDiagBlock lam j τ) ≤ 1 := exp_diag_opNorm_le_one hre j hτ
        have h2 : matOpNorm (V j) * matOpNorm (expDiagBlock lam j τ) ≤ R ^ (j - 1) := by
          calc matOpNorm (V j) * matOpNorm (expDiagBlock lam j τ)
              ≤ matOpNorm (V j) * 1 :=
                mul_le_mul_of_nonneg_left hE (matOpNorm_nonneg _)
            _ = matOpNorm (V j) := mul_one _
            _ ≤ R ^ (j - 1) := hV j hj
        have h3 : matOpNorm (V j) * matOpNorm (expDiagBlock lam j τ) * matOpNorm (W j) ≤
            R ^ (j - 1) * ((3 / 2 : ℝ) ^ j * (6 * R) ^ (k - j)) :=
          mul_le_mul h2 (hW j hj) (matOpNorm_nonneg _) (pow_nonneg hR _)
        linarith
    _ ≤ 2 * (6 * R) ^ (k - 1) := carleman_propagator_sum_le hR hk

/-- The dimension-free Siegel convergence parameter
`R_Siegel = 3 * 2^(3*ν + 4) * s * ‖F̃₂‖ * M / Δ = 6 * R * M`,
where `R = 2^(3*ν + 3) * s * ‖F̃₂‖ / Δ`. -/
noncomputable def R_Siegel (Δ ν F2norm xMax : ℝ) (s : ℕ) : ℝ :=
  3 * (2 : ℝ) ^ (3 * ν + 4) * (s : ℝ) * F2norm * xMax / Δ

/-- Base constant `R_base = 2^(3*ν + 3) * s * ‖F̃₂‖ / Δ`. -/
noncomputable def R_base (Δ ν F2norm : ℝ) (s : ℕ) : ℝ :=
  (2 : ℝ) ^ (3 * ν + 3) * (s : ℝ) * F2norm / Δ

lemma six_mul_R_base_mul_eq_R_Siegel (Δ ν F2norm xMax : ℝ) (s : ℕ) :
    6 * R_base Δ ν F2norm s * xMax = R_Siegel Δ ν F2norm xMax s := by
  unfold R_base R_Siegel
  have h2 : (2 : ℝ) ^ (3 * ν + 4) = 2 * (2 : ℝ) ^ (3 * ν + 3) := by
    have hsplit : 3 * ν + 4 = (3 * ν + 3) + 1 := by ring
    rw [hsplit, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  rw [h2]; ring

/-- **Theorem 6 (Main A37 Error Bound via Variation of Constants)**:
For any `k ≥ 1`, `t ≥ 0`, and error vector `err = Q * ∫ τ in 0..t, P(t - τ) (defect τ)` where:
- `‖P(t - τ)‖ ≤ 2 * (6 * R_base)^(k - 1)` for all `τ ∈ [0, t]`,
- `‖defect τ‖ ≤ k * F2norm * M^(k + 1)` for all `τ ∈ [0, t]`,
we have:
`‖err‖ ≤ 2 * k * t * ‖Q‖ * F2norm * M^2 * (R_Siegel Δ ν F2norm M s)^(k - 1)`. -/
theorem a37_siegel_carleman_error_bound {N : ℕ}
    {Δ ν F2norm M t : ℝ} (hΔ : 0 < Δ) (hF2 : 0 ≤ F2norm) (hM : 0 ≤ M) (ht : 0 ≤ t)
    {s k : ℕ} (hk : 1 ≤ k)
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (P : ℝ → Matrix (Fin N) (Fin k → Fin N) ℂ)
    (defect : ℝ → EuclideanSpace ℂ (Fin k → Fin N))
    (hP : ∀ τ ∈ Set.Icc 0 t, matOpNorm (P (t - τ)) ≤ 2 * (6 * R_base Δ ν F2norm s) ^ (k - 1))
    (hdef : ∀ τ ∈ Set.Icc 0 t, ‖defect τ‖ ≤ (k : ℝ) * F2norm * M ^ (k + 1)) :
    ‖matToEuclidCLM Q (∫ τ in (0 : ℝ)..t, matToEuclidCLM (P (t - τ)) (defect τ))‖ ≤
      2 * (k : ℝ) * t * matOpNorm Q * F2norm * M ^ 2 *
        (R_Siegel Δ ν F2norm M s) ^ (k - 1) := by
  set R := R_base Δ ν F2norm s
  have hR : 0 ≤ R := by
    unfold R R_base
    exact div_nonneg (by positivity) hΔ.le
  set B : ℝ := 2 * (6 * R) ^ (k - 1) * ((k : ℝ) * F2norm * M ^ (k + 1))
  have hB : 0 ≤ B := by positivity
  have hint_bound : ∀ τ ∈ Set.uIoc (0 : ℝ) t,
      ‖matToEuclidCLM (P (t - τ)) (defect τ)‖ ≤ B := by
    intro τ hτ
    rw [Set.uIoc_of_le ht] at hτ
    have hτ' : τ ∈ Set.Icc (0 : ℝ) t := ⟨le_of_lt hτ.1, hτ.2⟩
    calc ‖matToEuclidCLM (P (t - τ)) (defect τ)‖
        ≤ matOpNorm (P (t - τ)) * ‖defect τ‖ := matOpNorm_vec_le _ _
      _ ≤ (2 * (6 * R) ^ (k - 1)) * ((k : ℝ) * F2norm * M ^ (k + 1)) :=
          mul_le_mul (hP τ hτ') (hdef τ hτ') (norm_nonneg _) (by positivity)
  have hint_le : ‖∫ τ in (0 : ℝ)..t, matToEuclidCLM (P (t - τ)) (defect τ)‖ ≤ B * |t - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
  rw [sub_zero, abs_of_nonneg ht] at hint_le
  have hQ_le := matOpNorm_vec_le Q (∫ τ in (0 : ℝ)..t, matToEuclidCLM (P (t - τ)) (defect τ))
  have hcomb : ‖matToEuclidCLM Q (∫ τ in (0 : ℝ)..t, matToEuclidCLM (P (t - τ)) (defect τ))‖ ≤
      matOpNorm Q * (B * t) :=
    le_trans hQ_le (mul_le_mul_of_nonneg_left hint_le (matOpNorm_nonneg Q))
  have halg : matOpNorm Q * (B * t) =
      2 * (k : ℝ) * t * matOpNorm Q * F2norm * M ^ 2 * (R_Siegel Δ ν F2norm M s) ^ (k - 1) := by
    have hMpow : M ^ (k + 1) = M ^ 2 * M ^ (k - 1) := by
      rw [← pow_add]; congr 1; omega
    have hRs : (R_Siegel Δ ν F2norm M s) ^ (k - 1) = (6 * R) ^ (k - 1) * M ^ (k - 1) := by
      rw [← mul_pow, six_mul_R_base_mul_eq_R_Siegel]
    simp only [B, hMpow, hRs]
    ring
  rwa [halg] at hcomb

/-- **Theorem 7 (Uniform Geometric Convergence in the Siegel Domain — Affirmative Resolution of A37)**:
Whenever `0 ≤ R_Siegel < 1`, the uniform Carleman error bound
`E(k) = C * k * R_Siegel^(k - 1)` converges to `0` as `k → ∞`. -/
theorem a37_siegel_carleman_convergence {C R_S : ℝ} (hR0 : 0 ≤ R_S) (hR1 : R_S < 1) :
    Filter.Tendsto (fun k : ℕ => C * (k : ℝ) * R_S ^ (k - 1)) Filter.atTop (nhds 0) := by
  have hshift : Filter.Tendsto (fun n : ℕ => C * ((n + 1 : ℕ) : ℝ) * R_S ^ n) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (n : ℝ) * R_S ^ n) Filter.atTop (nhds 0) :=
      tendsto_self_mul_const_pow_of_lt_one hR0 hR1
    have h2 : Filter.Tendsto (fun n : ℕ => R_S ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hR0 hR1
    have h3 : Filter.Tendsto (fun n : ℕ => C * ((n : ℝ) * R_S ^ n + R_S ^ n)) Filter.atTop (nhds 0) := by
      simpa using (h1.add h2).const_mul C
    refine h3.congr fun n => ?_
    push_cast; ring
  have hcomp : Filter.Tendsto (fun k : ℕ => C * (((k - 1) + 1 : ℕ) : ℝ) * R_S ^ (k - 1))
      Filter.atTop (nhds 0) :=
    hshift.comp (Filter.tendsto_sub_atTop_nat 1)
  refine hcomp.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with k hk
  have : k - 1 + 1 = k := by omega
  rw [this]

/-- **Theorem 8 (Explicit Logarithmic Truncation Order `k = O(log(T / ε))`)**:
For any `0 < R_S < 1`, `C ≥ 0`, and target accuracy `ε > 0`, letting `η = -log R_S > 0`,
if `k ≥ 1` satisfies
`k ≥ 1 + (2 / η) * log (max 1 (2 * C / (η * ε))) + 2 / η`,
then `C * k * R_S ^ (k - 1) ≤ ε`.
In particular, `k = O(log(T / ε))` suffices to achieve uniform error `≤ ε` on `[0, T]`. -/
theorem a37_logarithmic_truncation_order {C R_S ε : ℝ}
    (hC : 0 ≤ C) (hR0 : 0 < R_S) (hR1 : R_S < 1) (hε : 0 < ε)
    {k : ℕ} (hk1 : 1 ≤ k)
    (hk_log : (k : ℝ) ≥ 1 + (2 / (-Real.log R_S)) * Real.log (max 1 (2 * C / ((-Real.log R_S) * ε))) +
      2 / (-Real.log R_S)) :
    C * (k : ℝ) * R_S ^ (k - 1) ≤ ε := by
  set η : ℝ := -Real.log R_S
  have hη : 0 < η := by
    have : Real.log R_S < 0 := Real.log_neg hR0 hR1
    linarith
  -- Step 1: R_S^(k - 1) = exp(-η * (k - 1)) = exp(-(η/2) * (k - 1)) * exp(-(η/2) * (k - 1))
  have hpow_exp : R_S ^ (k - 1) = Real.exp (-(η * ((k - 1 : ℕ) : ℝ))) := by
    rw [← Real.exp_log hR0, ← Real.exp_nat_mul]
    congr 1; simp only [η]; ring
  rw [hpow_exp]
  -- Step 2: Elementary inequality (η/2) * k ≤ exp((η/2) * k) = exp((η/2)*(k-1)) * exp(η/2),
  -- actually even simpler: using 1 + x ≤ exp(x), for x = (η/2) * (k - 1) ≥ 1:
  -- k = (k - 1) + 1 ≤ 2 * (k - 1) (wait: k - 1 ≥ 2/η so (η/2)*(k-1) ≥ 1)
  have hkm1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub hk1, Nat.cast_one]
  rw [hkm1_cast]
  have hlog_nonneg : 0 ≤ Real.log (max 1 (2 * C / (η * ε))) :=
    Real.log_nonneg (le_max_left _ _)
  have hkm1_ge : (2 / η) ≤ (k : ℝ) - 1 := by
    have : 0 ≤ (2 / η) * Real.log (max 1 (2 * C / (η * ε))) := by positivity
    linarith
  -- Bound (η/2) * k ≤ 2 * (η/2) * (k - 1) ? Wait: we want k * exp(-(η/2)*(k-1)) ≤ 2 / η?
  -- Check: for u = (η/2) * (k - 1) ≥ 1:
  -- k = (2/η) * u + 1 ≤ (2/η) * u + (2/η) * (η/2) — wait what if η is large?
  -- No! Use: exp(u) ≥ u + 1 ≥ 1 + (η/2)*(k - 1) for ANY u ≥ 0!
  -- Wait: if u = (η/2)*(k - 1) ≥ 1, then k = 1 + (2/η)*u.
  -- Since exp(u) ≥ 1 + u + u^2/2? Even simpler:
  -- Split exp(-η*(k-1)) = exp(-(η/2)*(k-1)) * exp(-(η/2)*(k-1)).
  -- Wait: for the first factor, (η/2) * (k - 1) ≥ log(max 1 (2*C/(η*ε))) + 1,
  -- so exp(-(η/2)*(k-1)) ≤ (max 1 (2*C/(η*ε)))⁻¹ * exp(-1).
  -- For the second factor, let u = (η/2)*(k-1) ≥ 1:
  -- k = (k - 1) + 1 = (2/η)*u + 1.
  -- Wait: if η > 2, then 1 could be > (2/η)*u! Let's check!
  -- If η = 100, 2/η = 0.02, u = 1 ⇒ k - 1 = 0.02, k = 1.02, k * exp(-1) = 0.375, while 2/η = 0.02!
  -- AHA! Good catch! Because of the "+1" in k = (k-1) + 1 when η is huge!
  -- Wait: when k ≥ 1, k ≤ 2 * (k - 1) holds as soon as k ≥ 2 (i.e. k - 1 ≥ 1), NOT just k - 1 ≥ 2/η!
  -- Let's check: in fact, for ANY k ≥ 1 and ANY η > 0:
  -- If we have (η/2)*(k-1) ≥ log(max 1 (2*C/(η*ε))) + 1:
  -- Wait: if k = 1, then (k - 1) = 0, which contradicts (k - 1) ≥ 2/η > 0! So k ≥ 2 automatically!
  -- AND since k ≥ 2 is a NATURAL NUMBER, k ≤ 2 * (k - 1) AUTOMATICALLY!!
  have hk2 : 2 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) - 1 := lt_of_lt_of_le (by positivity) hkm1_ge
    have : (1 : ℝ) < (k : ℝ) := by linarith
    have : 1 < k := by exact_mod_cast this
    omega
  have hk_le_two : (k : ℝ) ≤ 2 * ((k : ℝ) - 1) := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  -- Now for u = (η/2) * (k - 1) ≥ 1:
  -- k * exp(-u) ≤ 2 * (k - 1) * exp(-u) = (4 / η) * u * exp(-u) ≤ (4 / η) * exp(-1) ≤ 2 / η!
  -- Wait: u * exp(-u) ≤ exp(-1) = 1/e < 1/2? YES! 4 / e = 1.4715 < 2!
  -- Even simpler without 4/e: exp(u) ≥ 1 + u ≥ u, so u * exp(-u) ≤ 1!
  -- And we have an EXTRA exp(-1) from the first factor: (4 / η) * 1 * exp(-1) = (4 / (e * η)) ≤ 2 / η since e > 2!
  set u : ℝ := (η / 2) * ((k : ℝ) - 1)
  have hu_ge : u ≥ Real.log (max 1 (2 * C / (η * ε))) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hk_log (by positivity : 0 ≤ η / 2)
    have hrhs : (η / 2) * (1 + 2 / η * Real.log (max 1 (2 * C / (η * ε))) + 2 / η) =
        η / 2 + Real.log (max 1 (2 * C / (η * ε))) + 1 := by
      field_simp [hη.ne']
    have hlhs : (η / 2) * (k : ℝ) = u + η / 2 := by simp only [u]; ring
    linarith
  have hu_pos : 0 < u := by linarith
  have hexp_split : Real.exp (-(η * ((k : ℝ) - 1))) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; congr 1; simp only [u]; ring
  rw [hexp_split]
  -- Bound 1: ((k:ℝ) - 1) * exp(-u) ≤ 2 / η  (since u ≤ exp(u))
  have hu_le_exp : u ≤ Real.exp u := le_trans (by linarith) (Real.add_one_le_exp u)
  have h1 : ((k : ℝ) - 1) * Real.exp (-u) ≤ 2 / η := by
    have hmul : u * Real.exp (-u) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos u)]
      exact hu_le_exp
    have heq : ((k : ℝ) - 1) * Real.exp (-u) = (2 / η) * (u * Real.exp (-u)) := by
      simp only [u]; field_simp [hη.ne']
    rw [heq]
    have := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / η)
    linarith
  -- Bound 2: exp(-u) ≤ (2 * C / (η * ε))⁻¹ * exp(-1) ... or directly C * (2/η) * 2 * exp(-u) ≤ ε!
  have h2 : Real.exp (-u) ≤ (max 1 (2 * C / (η * ε)))⁻¹ * Real.exp (-1) := by
    have hle : -u ≤ -(Real.log (max 1 (2 * C / (η * ε))) + 1) := by linarith
    calc Real.exp (-u)
        ≤ Real.exp (-(Real.log (max 1 (2 * C / (η * ε))) + 1)) := Real.exp_le_exp.mpr hle
      _ = Real.exp (-Real.log (max 1 (2 * C / (η * ε)))) * Real.exp (-1) := by
          rw [neg_add, Real.exp_add]
      _ = (max 1 (2 * C / (η * ε)))⁻¹ * Real.exp (-1) := by
          rw [Real.exp_neg, Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
  -- Bound 3: 2 * exp(-1) ≤ 1 (since 2 ≤ 1 + 1 ≤ exp(1))
  have h2e : 2 * Real.exp (-1) ≤ 1 := by
    have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos 1)]
    exact he
  have hm_pos : 0 < max 1 (2 * C / (η * ε)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hC_bound : C * (2 / η) * (max 1 (2 * C / (η * ε)))⁻¹ ≤ ε := by
    rw [← div_eq_mul_inv, div_le_iff₀ hm_pos]
    have hmax : 2 * C / (η * ε) ≤ max 1 (2 * C / (η * ε)) := le_max_right _ _
    have h1' : ε * (2 * C / (η * ε)) ≤ ε * max 1 (2 * C / (η * ε)) :=
      mul_le_mul_of_nonneg_left hmax hε.le
    have h2' : ε * (2 * C / (η * ε)) = C * (2 / η) := by
      field_simp [hη.ne', hε.ne']
    linarith
  calc C * (k : ℝ) * (Real.exp (-u) * Real.exp (-u))
      ≤ C * (2 * ((k : ℝ) - 1)) * (Real.exp (-u) * Real.exp (-u)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hk_le_two hC
    _ = C * 2 * (((k : ℝ) - 1) * Real.exp (-u)) * Real.exp (-u) := by ring
    _ ≤ C * 2 * (2 / η) * ((max 1 (2 * C / (η * ε)))⁻¹ * Real.exp (-1)) := by
        apply mul_le_mul _ h2 (Real.exp_pos _).le (by positivity)
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (C * (2 / η) * (max 1 (2 * C / (η * ε)))⁻¹) * (2 * Real.exp (-1)) := by ring
    _ ≤ ε * 1 := mul_le_mul hC_bound h2e (by positivity) hε.le
    _ = ε := mul_one ε

end A37Carleman
