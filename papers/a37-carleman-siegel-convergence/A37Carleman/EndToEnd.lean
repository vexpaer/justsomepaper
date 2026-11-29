import A37Carleman.CompleteIntertwining
import A37Carleman.CompleteInverse
import A37Carleman.ConcreteErrorIntegral

/-!
# End-to-end concrete A37 error and convergence theorem

Only the actual differential equations, initial condition, dissipativity,
Diophantine spectrum and sparsity/amplitude bounds are inputs. The finite
matrix intertwining and inverse identities are derived, not postulated.
-/

namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

noncomputable def firstApproximation (n : ℕ)
    (y : TruncatedIndex N (n+1) → ℂ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun i => y (firstTensorIndex n i))

noncomputable def concreteErrorKernel
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (x : ℝ → EuclideanSpace ℂ (Fin N)) (t u : ℝ) :
    EuclideanSpace ℂ (Fin N) :=
  matToEuclidCLM (factorizedPropagatorBlock lam F (n+1) (t-u))
    (topDegreeDefect F (x u) (n+1))

theorem concreteErrorKernel_coord
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (x : ℝ → EuclideanSpace ℂ (Fin N)) (t u : ℝ) (i : Fin N) :
    concreteErrorKernel lam F n x t u i =
      (factorizedPropagatorBlock lam F (n+1) (t-u)).mulVec
        (fun w => topDegreeDefect F (x u) (n+1) w) i := by
  rfl

theorem concreteErrorKernel_continuousOn
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (x : ℝ → EuclideanSpace ℂ (Fin N)) (t : ℝ)
    (hx : ∀ a, ContinuousOn (fun u => x u a) (Set.Icc 0 t)) :
    ContinuousOn (concreteErrorKernel lam F n x t) (Set.Icc 0 t) := by
  classical
  have hcoord (i : Fin N) :
      ContinuousOn (fun u => concreteErrorKernel lam F n x t u i) (Set.Icc 0 t) := by
    simp_rw [concreteErrorKernel_coord, ← truncatedFactorizedMatrix_mulVec_last,
      ← truncatedDefect_eq_embedLast, truncatedFactorizedMatrix_mulVec]
    apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.mul
    · apply Continuous.continuousOn
      fun_prop
    · simp only [Matrix.mulVec, dotProduct]
      apply continuousOn_finsetSum
      intro q _
      apply ContinuousOn.mul continuousOn_const
      exact truncatedDefect_continuousOn F (fun u a => x u a) hx n q
  have hp : ContinuousOn (fun u => fun i : Fin N => concreteErrorKernel lam F n x t u i)
      (Set.Icc 0 t) := continuousOn_pi.mpr hcoord
  exact (PiLp.continuous_toLp 2 (fun _ : Fin N => ℂ)).comp_continuousOn hp

/-- The actual first-block error is the vector integral of the independently
bounded kernel. Both finite algebraic identities are now supplied by proofs. -/
theorem concrete_error_eq_integral
    {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (n : ℕ) (x : ℝ → EuclideanSpace ℂ (Fin N))
    (y : ℝ → TruncatedIndex N (n+1) → ℂ) {t : ℝ} (ht : 0 ≤ t)
    (hx : ∀ u ∈ Set.Icc 0 t, ∀ a, HasDerivAt (fun v => x v a)
      (lam a * x u a + ∑ q : Fin N × Fin N, F a q * (x u q.1 * x u q.2)) u)
    (hy : ∀ u ∈ Set.Icc 0 t, ∀ j,
      HasDerivAt (fun v => y v j) ((truncatedCarlemanMatrix lam F (n+1)).mulVec (y u) j) u)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) (n+1)) :
    x t - firstApproximation n (y t) =
      ∫ u in (0 : ℝ)..t, concreteErrorKernel lam F n x t u := by
  have hc := concreteErrorKernel_continuousOn lam F n x t
    (fun a => fun u hu => (hx u hu a).continuousAt.continuousWithinAt)
  have hint : IntervalIntegrable (concreteErrorKernel lam F n x t) MeasureTheory.volume 0 t :=
    hc.intervalIntegrable_of_Icc ht
  ext i
  let pr : EuclideanSpace ℂ (Fin N) →L[ℂ] ℂ :=
    PiLp.proj 2 (fun _ : Fin N => ℂ) i
  have hproj := pr.intervalIntegral_comp_comm hint
  change (∫ u in (0 : ℝ)..t, concreteErrorKernel lam F n x t u i) =
    (∫ u in (0 : ℝ)..t, concreteErrorKernel lam F n x t u) i at hproj
  rw [← hproj]
  change x t i - y t (firstTensorIndex n i) = _
  simp_rw [concreteErrorKernel_coord]
  exact concrete_first_error_integral lam F n
    (truncatedForward_intertwining hD F (n+1))
    (truncatedForwardInverse_identity lam F (n+1))
    x y ht hx hy hinit i

/-- The concrete quantitative A37 estimate, including the zero-nonlinearity
case. Q maps the eigen-coordinate error to the original coordinates. -/
theorem a37_end_to_end_error_bound
    {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s)
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    (n : ℕ) {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (y : ℝ → TruncatedIndex N (n+1) → ℂ)
    (hx : ∀ u ∈ Set.Icc 0 t, ∀ a, HasDerivAt (fun v => x v a)
      (lam a * x u a + ∑ q : Fin N × Fin N, F a q * (x u q.1 * x u q.2)) u)
    (hy : ∀ u ∈ Set.Icc 0 t, ∀ j,
      HasDerivAt (fun v => y v j) ((truncatedCarlemanMatrix lam F (n+1)).mulVec (y u) j) u)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) (n+1))
    (hbound : ∀ u ∈ Set.Icc 0 t, ‖x u‖ ≤ M) :
    ‖matToEuclidCLM Q (x t - firstApproximation n (y t))‖ ≤
      2 * ((n+1 : ℕ) : ℝ) * t * matOpNorm Q * matOpNorm F * M^2 *
        (R_Siegel Δ ν (matOpNorm F) M s)^n := by
  rw [concrete_error_eq_integral hD F n x y ht hx hy hinit]
  by_cases hz : matOpNorm F = 0
  · have hzero (u : ℝ) : topDegreeDefect F (x u) (n+1) = 0 := by
      have h := topDegreeDefect_norm_le F (x u) (j := n+1) (by omega)
      rw [hz, mul_zero, zero_mul] at h
      exact norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
    simp only [concreteErrorKernel, hzero, map_zero, intervalIntegral.integral_zero,
      norm_zero, hz, mul_zero, zero_mul, le_refl]
  · have hpos : 0 < matOpNorm F := lt_of_le_of_ne (matOpNorm_nonneg F) (Ne.symm hz)
    have hR : 0 < R_base Δ ν (matOpNorm F) s := by
      unfold R_base
      exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
        (Nat.cast_pos.mpr (by omega))) hpos) hD.1
    simpa only [concreteErrorKernel, Nat.add_sub_cancel] using
      (concrete_factorized_integral_bound hD hre hF hR (k := n+1) (by omega)
        hM ht Q x hbound)

/-- Uniform convergence on an entire compact time interval, stated
directly in terms of the actual solutions and their actual truncations. -/
theorem a37_end_to_end_uniform_convergence
    {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s)
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (y : (n : ℕ) → ℝ → TruncatedIndex N (n+1) → ℂ)
    (hx : ∀ u ∈ Set.Icc 0 T, ∀ a, HasDerivAt (fun v => x v a)
      (lam a * x u a + ∑ q : Fin N × Fin N, F a q * (x u q.1 * x u q.2)) u)
    (hy : ∀ n u, u ∈ Set.Icc 0 T → ∀ j,
      HasDerivAt (fun v => y n v j) ((truncatedCarlemanMatrix lam F (n+1)).mulVec (y n u) j) u)
    (hinit : ∀ n, y n 0 = truncatedTensorState (fun i => x 0 i) (n+1))
    (hbound : ∀ u ∈ Set.Icc 0 T, ‖x u‖ ≤ M)
    (hR : R_Siegel Δ ν (matOpNorm F) M s < 1) :
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ n ≥ K, ∀ t ∈ Set.Icc 0 T,
      ‖matToEuclidCLM Q (x t - firstApproximation n (y n t))‖ ≤ ε := by
  let R := R_Siegel Δ ν (matOpNorm F) M s
  let C := 2*T*matOpNorm Q*matOpNorm F*M^2
  have hR0 : 0 ≤ R := by
    unfold R R_Siegel
    exact div_nonneg (by have := matOpNorm_nonneg F; positivity) hD.1.le
  have hlim := a37_siegel_carleman_convergence (C := C) hR0 hR
  intro ε hε
  have hev : ∀ᶠ k : ℕ in Filter.atTop, C*(k : ℝ)*R^(k-1) < ε :=
    hlim.eventually (Iio_mem_nhds hε)
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.mp hev
  refine ⟨K, ?_⟩
  intro n hn t ht
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have herr := a37_end_to_end_error_bound hD hre hs hF n hM ht.1 Q x (y n)
    (fun u hu => hx u (hsub hu)) (fun u hu => hy n u (hsub hu))
    (hinit n) (fun u hu => hbound u (hsub hu))
  apply le_trans herr
  have hnn : 0 ≤ 2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm F*M^2*R^n := by
    have := matOpNorm_nonneg Q
    have := matOpNorm_nonneg F
    positivity
  calc
    _ = t*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm F*M^2*R^n) := by dsimp [R]; ring
    _ ≤ T*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm F*M^2*R^n) :=
      mul_le_mul_of_nonneg_right ht.2 hnn
    _ = C*((n+1 : ℕ) : ℝ)*R^((n+1)-1) := by rw [Nat.add_sub_cancel]; dsimp [C]; ring
    _ ≤ ε := (hK (n+1) (by omega)).le

/-- Explicit logarithmic truncation order for the actual finite ODE, uniform
in time. The scalar logarithmic estimate is applied to the concrete error. -/
theorem a37_end_to_end_logarithmic_order
    {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s)
    {F : Matrix (Fin N) (Fin N × Fin N) ℂ} (hF : IsColSparse s F)
    {M T ε : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T) (hε : 0 < ε)
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (n : ℕ) (y : ℝ → TruncatedIndex N (n+1) → ℂ)
    (hx : ∀ u ∈ Set.Icc 0 T, ∀ a, HasDerivAt (fun v => x v a)
      (lam a * x u a + ∑ q : Fin N × Fin N, F a q * (x u q.1 * x u q.2)) u)
    (hy : ∀ u ∈ Set.Icc 0 T, ∀ j,
      HasDerivAt (fun v => y v j) ((truncatedCarlemanMatrix lam F (n+1)).mulVec (y u) j) u)
    (hinit : y 0 = truncatedTensorState (fun i => x 0 i) (n+1))
    (hbound : ∀ u ∈ Set.Icc 0 T, ‖x u‖ ≤ M)
    (hR0 : 0 < R_Siegel Δ ν (matOpNorm F) M s)
    (hR1 : R_Siegel Δ ν (matOpNorm F) M s < 1)
    (horder : let R := R_Siegel Δ ν (matOpNorm F) M s
              let C := 2*T*matOpNorm Q*matOpNorm F*M^2
              ((n+1 : ℕ) : ℝ) ≥
                1 + (2 / (-Real.log R)) * Real.log (max 1 (2*C / ((-Real.log R)*ε))) +
                2 / (-Real.log R)) :
    ∀ t ∈ Set.Icc 0 T, ‖matToEuclidCLM Q (x t - firstApproximation n (y t))‖ ≤ ε := by
  let R := R_Siegel Δ ν (matOpNorm F) M s
  let C := 2*T*matOpNorm Q*matOpNorm F*M^2
  have hC : 0 ≤ C := by
    dsimp only [C]
    have := matOpNorm_nonneg Q
    have := matOpNorm_nonneg F
    positivity
  have hscalar := a37_logarithmic_truncation_order hC hR0 hR1 hε (k := n+1)
    (by omega) horder
  intro t ht
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
  have herr := a37_end_to_end_error_bound hD hre hs hF n hM ht.1 Q x y
    (fun u hu => hx u (hsub hu)) (fun u hu => hy u (hsub hu)) hinit
    (fun u hu => hbound u (hsub hu))
  refine le_trans herr ?_
  have hnn : 0 ≤ 2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm F*M^2*R^n := by
    have := matOpNorm_nonneg Q
    have := matOpNorm_nonneg F
    have : 0 ≤ R := hR0.le
    positivity
  calc
    _ = t*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm F*M^2*R^n) := by dsimp [R]; ring
    _ ≤ T*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm F*M^2*R^n) :=
      mul_le_mul_of_nonneg_right ht.2 hnn
    _ = C*((n+1 : ℕ) : ℝ)*R^((n+1)-1) := by rw [Nat.add_sub_cancel]; dsimp [C]; ring
    _ ≤ ε := hscalar

end A37Carleman
