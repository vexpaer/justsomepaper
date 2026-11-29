import A37Carleman.ConcreteInverse
import A37Carleman.ConcreteDefect

/-!
# Concrete factorized propagator estimate

The coefficient and inverse-block estimates are combined without assuming
individual block norm bounds. Identifying this factorized expression with the
actual matrix exponential requires the intertwining and inverse identities.
-/

namespace A37Carleman

open scoped BigOperators Classical Matrix

variable {N : ℕ}

/-- The first-to-last block of the proposed spectral factorization,
with the degree-one output identified with the original vector space. -/
noncomputable def factorizedPropagatorBlock
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (k : ℕ) (τ : ℝ) : Matrix (Fin N) (Fin k → Fin N) ℂ :=
  ∑ j ∈ Finset.Icc 1 k,
    psiCoefficient lam F j * expDiagBlock lam j τ *
      compositionBlock (inverseCoefficient (psiCoefficient lam F)) j k

theorem factorizedPropagatorBlock_norm_le
    {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    (hR : 0 < R_base Δ ν (matOpNorm F) s)
    {k : ℕ} (hk : 1 ≤ k) {τ : ℝ} (hτ : 0 ≤ τ) :
    matOpNorm (factorizedPropagatorBlock lam F k τ) ≤
      2 * (6 * R_base Δ ν (matOpNorm F) s) ^ (k - 1) := by
  unfold factorizedPropagatorBlock
  apply carleman_propagator_block_bound hre hR.le hτ hk
    (psiCoefficient lam F)
    (fun j => compositionBlock (inverseCoefficient (psiCoefficient lam F)) j k)
  · intro j hj
    exact psiCoefficient_norm_le hD hF j (Finset.mem_Icc.mp hj).1
  · intro j hj
    exact concreteInverseBlock_norm_le hD hF hR
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2

/-- The concrete factorized kernel and the actual top-degree forcing yield
the claimed quantitative integral estimate. Equality of this integral with
the finite-truncation error is a separate analytical identity. -/
theorem concrete_factorized_integral_bound
    {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    (hR : 0 < R_base Δ ν (matOpNorm F) s)
    {k : ℕ} (hk : 1 ≤ k) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (hx : ∀ τ ∈ Set.Icc 0 t, ‖x τ‖ ≤ M) :
    ‖matToEuclidCLM Q (∫ τ in (0 : ℝ)..t,
      matToEuclidCLM (factorizedPropagatorBlock lam F k (t - τ))
        (topDegreeDefect F (x τ) k))‖ ≤
      2 * (k : ℝ) * t * matOpNorm Q * matOpNorm F * M ^ 2 *
        (R_Siegel Δ ν (matOpNorm F) M s) ^ (k - 1) := by
  apply a37_siegel_carleman_error_bound hD.1 (matOpNorm_nonneg F) hM ht hk Q
    (factorizedPropagatorBlock lam F k) (fun τ => topDegreeDefect F (x τ) k)
  · intro τ hτ
    exact factorizedPropagatorBlock_norm_le hD hre hF hR hk
      (sub_nonneg.mpr hτ.2)
  · intro τ hτ
    calc
      ‖topDegreeDefect F (x τ) k‖ ≤ (k : ℝ) * matOpNorm F * ‖x τ‖ ^ (k + 1) :=
        topDegreeDefect_norm_le F (x τ) hk
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left
        · exact pow_le_pow_left₀ (norm_nonneg _) (hx τ hτ) _
        · exact mul_nonneg (Nat.cast_nonneg k) (matOpNorm_nonneg F)

end A37Carleman
