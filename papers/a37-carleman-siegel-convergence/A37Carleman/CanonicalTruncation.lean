import A37Carleman.OriginalCoordinates

/-!
# Canonical finite Carleman solutions

The explicit finite spectral evolution produces a solution at every
truncation order. Thus the original-coordinate convergence theorem can
also be stated without quantifying over a supplied family of approximate
solutions.
-/
namespace A37Carleman
open scoped BigOperators Classical Matrix
variable {N : ℕ}

noncomputable def canonicalSpectralTruncation
    (lam : Fin N → ℂ) (G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (k : ℕ) (v : TruncatedIndex N k → ℂ) (t : ℝ) :
    TruncatedIndex N k → ℂ :=
  (truncatedForwardMatrix lam G k).mulVec (fun i =>
    Complex.exp (truncatedEigenvalue lam i * (t : ℂ)) *
      (truncatedInverseMatrix lam G k).mulVec v i)

theorem canonicalSpectralTruncation_zero
    (lam : Fin N → ℂ) (G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (k : ℕ) (v : TruncatedIndex N k → ℂ) :
    canonicalSpectralTruncation lam G k v 0 = v := by
  unfold canonicalSpectralTruncation
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  rw [Matrix.mulVec_mulVec, truncatedForwardInverse_identity, Matrix.one_mulVec]

theorem canonicalSpectralTruncation_hasDerivAt
    {lam : Fin N → ℂ} {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (G : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (k : ℕ) (v : TruncatedIndex N k → ℂ) (t : ℝ) (i : TruncatedIndex N k) :
    HasDerivAt (fun u => canonicalSpectralTruncation lam G k v u i)
      ((truncatedCarlemanMatrix lam G k).mulVec
        (canonicalSpectralTruncation lam G k v t) i) t := by
  let V := truncatedForwardMatrix lam G k
  let W := truncatedInverseMatrix lam G k
  let z := fun u : ℝ => fun j : TruncatedIndex N k =>
    Complex.exp (truncatedEigenvalue lam j * (u : ℂ)) * W.mulVec v j
  let d := fun j => truncatedEigenvalue lam j * z t j
  have hz (j : TruncatedIndex N k) : HasDerivAt (fun u => z u j) (d j) t := by
    have h := ((((hasDerivAt_id' t).ofReal_comp.const_mul
      (truncatedEigenvalue lam j)).cexp).mul_const (W.mulVec v j))
    convert h using 1 <;> (try dsimp [d,z]) <;> (first | rfl | ring)
  have h := matrix_mulVec_hasDerivAt V z d t hz i
  have hd : d = (truncatedSpectralMatrix lam k).mulVec (z t) := by
    funext j
    rw [truncatedSpectralMatrix, Matrix.mulVec_diagonal]
    rfl
  rw [hd, Matrix.mulVec_mulVec, ← truncatedForward_intertwining hD G k,
    ← Matrix.mulVec_mulVec] at h
  exact h

/-- The explicit truncation in the original tensor coordinates. -/
noncomputable def canonicalOriginalTruncation
    (Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ) (k : ℕ)
    (x0 : Fin N → ℂ) (t : ℝ) : TruncatedIndex N k → ℂ :=
  tensorCoordinateMap Q
    (canonicalSpectralTruncation lam (transformedQuadratic R Q F) k
      (truncatedTensorState (R.mulVec x0) k) t)

theorem canonicalOriginalTruncation_zero
    (Q R : Matrix (Fin N) (Fin N) ℂ) (hQR : Q*R = 1)
    (lam : Fin N → ℂ) (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    (k : ℕ) (x0 : Fin N → ℂ) :
    canonicalOriginalTruncation Q R lam F k x0 0 = truncatedTensorState x0 k := by
  unfold canonicalOriginalTruncation
  rw [canonicalSpectralTruncation_zero, tensorCoordinateMap_lift,
    Matrix.mulVec_mulVec, hQR, Matrix.one_mulVec]

theorem canonicalOriginalTruncation_hasDerivAt
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hQR : Q*R = 1) (hA : A*Q = Q*Matrix.diagonal lam)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν)
    (k : ℕ) (x0 : Fin N → ℂ) (t : ℝ) (i : TruncatedIndex N k) :
    HasDerivAt (fun u => canonicalOriginalTruncation Q R lam F k x0 u i)
      (generalTruncatedAction A F (canonicalOriginalTruncation Q R lam F k x0 t) i) t := by
  let G := transformedQuadratic R Q F
  let z := canonicalSpectralTruncation lam G k (truncatedTensorState (R.mulVec x0) k)
  have h := tensorCoordinateMap_hasDerivAt Q z
    ((truncatedCarlemanMatrix lam G k).mulVec (z t)) t
    (fun j => canonicalSpectralTruncation_hasDerivAt hD G k _ t j) i
  rw [← generalTruncatedAction_coordinateChange A Q lam F G hA
    (transformedQuadratic_spec Q R hQR F)] at h
  exact h

/-- The exact A37 convergence target for explicitly constructed finite
solutions, expressed as a limit of the supremum of the actual error. -/
theorem a37_canonical_sup_convergence
    (A Q R : Matrix (Fin N) (Fin N) ℂ) (lam : Fin N → ℂ)
    (hQR : Q*R = 1) (hRQ : R*Q = 1)
    (hA : A*Q = Q*Matrix.diagonal lam)
    (F : Matrix (Fin N) (Fin N × Fin N) ℂ)
    {Δ ν : ℝ} (hD : IsDiophantine lam Δ ν) (hre : ∀ a, (lam a).re ≤ 0)
    {s : ℕ} (hs : 1 ≤ s) (hF : IsColSparse s (transformedQuadratic R Q F))
    {M T : ℝ} (hM : 0 ≤ M) (hT : 0 ≤ T)
    (x : ℝ → EuclideanSpace ℂ (Fin N))
    (hx : ∀ u ∈ Set.Icc 0 T, ∀ a,
      HasDerivAt (fun v => x v a) (generalQuadraticRhs A F (fun b => x u b) a) u)
    (hbound : ∀ u ∈ Set.Icc 0 T, ‖spectralizedSolution R x u‖ ≤ M)
    (hsmall : R_Siegel Δ ν (matOpNorm (transformedQuadratic R Q F)) M s < 1) :
    Filter.Tendsto (fun n : ℕ =>
      sSup ((fun t => ‖x t - firstApproximation n
        (canonicalOriginalTruncation Q R lam F (n+1) (fun i => x 0 i) t)‖) ''
        Set.Icc 0 T)) Filter.atTop (nhds 0) := by
  let G := transformedQuadratic R Q F
  let ρ := R_Siegel Δ ν (matOpNorm G) M s
  let C := 2*T*matOpNorm Q*matOpNorm G*M^2
  let y := fun n : ℕ => canonicalOriginalTruncation Q R lam F (n+1) (fun i => x 0 i)
  have hρ : 0 ≤ ρ := by
    unfold ρ R_Siegel
    exact div_nonneg (by have := matOpNorm_nonneg G; positivity) hD.1.le
  have hb (n : ℕ) :
      sSup ((fun t => ‖x t - firstApproximation n (y n t)‖) '' Set.Icc 0 T) ≤
        C * ((n+1 : ℕ) : ℝ) * ρ^n := by
    have h := a37_original_sup_error_bound A Q R lam hQR hRQ hA F hD hre hs hF
      n hM hT x (y n) hx
      (fun u _ j => canonicalOriginalTruncation_hasDerivAt A Q R lam hQR hA F hD
        (n+1) (fun i => x 0 i) u j)
      (canonicalOriginalTruncation_zero Q R hQR lam F (n+1) (fun i => x 0 i)) hbound
    refine h.trans_eq ?_
    dsimp [C,ρ,G]
    ring
  have hn (n : ℕ) :
      0 ≤ sSup ((fun t => ‖x t - firstApproximation n (y n t)‖) '' Set.Icc 0 T) := by
    have hbdd : BddAbove ((fun t => ‖x t - firstApproximation n (y n t)‖) '' Set.Icc 0 T) := by
      refine ⟨C * ((n+1 : ℕ) : ℝ) * ρ^n, ?_⟩
      rintro z ⟨t, ht, rfl⟩
      have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun u hu => ⟨hu.1, hu.2.trans ht.2⟩
      have h := a37_original_error_bound A Q R lam hQR hRQ hA F hD hre hs hF
        n hM ht.1 x (y n) (fun u hu => hx u (hsub hu))
        (fun u _ j => canonicalOriginalTruncation_hasDerivAt A Q R lam hQR hA F hD
          (n+1) (fun i => x 0 i) u j)
        (canonicalOriginalTruncation_zero Q R hQR lam F (n+1) (fun i => x 0 i))
        (fun u hu => hbound u (hsub hu))
      refine le_trans h ?_
      have hp : 0 ≤ 2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm G*M^2*ρ^n := by
        have := matOpNorm_nonneg Q
        have := matOpNorm_nonneg G
        positivity
      calc
        _ = t*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm G*M^2*ρ^n) := by dsimp [G,ρ]; ring
        _ ≤ T*(2*((n+1 : ℕ) : ℝ)*matOpNorm Q*matOpNorm G*M^2*ρ^n) :=
          mul_le_mul_of_nonneg_right ht.2 hp
        _ = _ := by dsimp [C]; ring
    exact (norm_nonneg (x 0 - firstApproximation n (y n 0))).trans
      (le_csSup hbdd ⟨0, ⟨le_rfl,hT⟩, rfl⟩)
  have hlim := a37_siegel_carleman_convergence (C := C) hρ hsmall
  have hshift : Filter.Tendsto (fun n : ℕ => C*((n+1 : ℕ) : ℝ)*ρ^n)
      Filter.atTop (nhds 0) := by
    have h := hlim.comp (Filter.tendsto_add_atTop_nat 1)
    refine h.congr ?_
    intro n
    change C*((n+1 : ℕ) : ℝ)*ρ^((n+1)-1) = C*((n+1 : ℕ) : ℝ)*ρ^n
    rw [Nat.add_sub_cancel]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hshift hn hb

end A37Carleman
